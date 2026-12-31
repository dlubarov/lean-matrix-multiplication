import Binary425Exact.PlaneMaximum
import Binary425Exact.PlaneRegions

/-!
# Testing dimension increases on all plane pairs

Select a subset of the four corners by a bit mask. Its sum lies
outside the base space if some supplied functional is nonzero on it.
The bit positions of `seen` are the same 5,425 rectangles as in
`PlaneMasks`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096
noncomputable section
namespace PlanePairs425
open Module Projection425 Rectangles425

def sample (p : Code) (x : ℕ) := matrix (reduce (raw p) x)

theorem reduce_xor (l : List ℕ) (x y : ℕ) :
    reduce l (x ^^^ y) = reduce l x ^^^ reduce l y := by
  induction l generalizing x y with
  | nil => simp [reduce]
  | cons a l ih =>
    have e : (x ^^^ y) >>> 1 = (x >>> 1) ^^^ (y >>> 1) := by
      apply Nat.eq_of_testBit_eq
      intro i
      simp only [Nat.testBit_shiftRight,Nat.testBit_xor]
    have k (u v w : ℕ) : u ^^^ (v ^^^ w) = v ^^^ (u ^^^ w) := by
      rw [← Nat.xor_assoc,Nat.xor_comm u v,Nat.xor_assoc]
    simp only [reduce,Nat.testBit_xor,e,ih]
    cases x.testBit 0 <;> cases y.testBit 0 <;> simp
    · rw [k]
    · rw [Nat.xor_assoc]
    rw [Nat.xor_assoc a,k a _ (a ^^^ _),← Nat.xor_assoc a,Nat.xor_self,Nat.zero_xor]

theorem sample_xor (p : Code) (x y : ℕ) :
    sample p (x ^^^ y) = sample p x + sample p y := by
  rw [sample,reduce_xor,matrix_add]
  rfl

theorem sample_zero (p : Code) : sample p 0 = 0 := by
  have h := sample_xor p 0 0
  rw [ZModModule.add_self] at h
  exact h

theorem sample_mem {s : List Code} {p : Code} (h : Legal p) (m : p ∈ s) (x : ℕ) :
    sample p x ∈ spanOf s := by
  apply reduce_mem
  intro a b
  exact Submodule.subset_span ⟨_,⟨p,m,rfl⟩,mem_raw h b⟩

def columns (a : ℕ) : List ℕ :=
  let m := masks (indices a)
  [m.1,m.2.1,m.2.2.1,m.2.2.2]

theorem read_reduce (i : ℕ) (φ : Dual F Z) {l r : List ℕ}
    (e : l.map (TruthBits425.get i) = r.map (fun a => φ (matrix a))) (x : ℕ) :
    TruthBits425.get i (reduce l x) = φ (matrix (reduce r x)) := by
  induction l generalizing r x with
  | nil =>
    cases r with
    | nil => simp [reduce,TruthBits425.get_zero,matrix_zero]
    | cons => simp at e
  | cons a l ih =>
    cases r with
    | nil => simp at e
    | cons b r =>
      rw [List.map_cons,List.map_cons,List.cons.injEq] at e
      rw [reduce,reduce,TruthBits425.xor,matrix_add,map_add,ih e.2]
      split
      · rw [e.1]
      rw [TruthBits425.get_zero,matrix_zero,map_zero]

theorem column_read {p : Code} (h : Legal p) (a x : ℕ) :
    TruthBits425.get (location p) (reduce (columns a) x) = linear a (sample p x) := by
  apply read_reduce
  obtain ⟨u,v,w,z⟩ := read_corners h
  have t := read_masks h (indices a)
  simp only [read,values,Prod.mk.injEq] at t
  simp only [columns,raw,List.map_cons,List.map_nil,linear,u,v,w,z,t.1,t.2.1,t.2.2.1,t.2.2.2]

def seen (l : List ℕ) (x : ℕ) := unionBits (fun a => reduce (columns a) x) l

theorem unionBits_iff {α : Type} {f : α → ℕ} {i : ℕ} {a : List α} :
    (unionBits f a).testBit i = true ↔ ∃ e ∈ a, (f e).testBit i = true := by
  refine ⟨unionBits_mem,?_⟩
  induction a with
  | nil => simp
  | cons b a ih =>
    rintro ⟨e,m,k⟩
    rw [unionBits,Nat.testBit_or,Bool.or_eq_true]
    rcases List.mem_cons.mp m with rfl|m
    · exact .inl k
    exact .inr (ih ⟨e,m,k⟩)

theorem seen_iff {p : Code} (h : Legal p) (l : List ℕ) (x : ℕ) :
    (seen l x).testBit (location p) = true ↔ ∃ a ∈ l, linear a (sample p x) ≠ 0 := by
  rw [seen,unionBits_iff]
  apply exists_congr
  intro a
  rw [← column_read h]
  unfold TruthBits425.get
  cases (reduce (columns a) x).testBit (location p) <;> simp [TruthBits425.bit]

def combos : List ℕ → List ℕ
  | [] => [0]
  | a::l => combos l ++ (combos l).map fun x => a ^^^ x

def adjoin (S : Submodule F Z) (p : Code) : List ℕ → Submodule F Z
  | [] => S
  | a::l => adjoin S p l ⊔ Submodule.span F {sample p a}

theorem represented {S : Submodule F Z} {p : Code} {g : List ℕ} {z : Z}
    (h : z ∈ adjoin S p g) : ∃ x ∈ combos g, z + sample p x ∈ S := by
  induction g generalizing z with
  | nil => exact ⟨0,by simp [combos],by rw [sample_zero,add_zero]; exact h⟩
  | cons a l ih =>
    rw [adjoin] at h
    obtain ⟨u,m,v,n,rfl⟩ := Submodule.mem_sup.mp h
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp n
    obtain ⟨x,b,t⟩ := ih m
    rw [combos]
    rcases (show ∀ c : F, c = 0 ∨ c = 1 by decide) c with rfl|rfl
    · exact ⟨x,List.mem_append_left _ b,by rwa [zero_smul,add_zero]⟩
    refine ⟨a ^^^ x,List.mem_append_right _ (List.mem_map.mpr ⟨x,b,rfl⟩),?_⟩
    rwa [one_smul,sample_xor,add_assoc,← add_assoc (sample p a),ZModModule.add_self,zero_add]

def intersectBits {α : Type} (f : α → ℕ) : List α → ℕ
  | [] => 2^5425 - 1
  | a::l => f a &&& intersectBits f l

theorem intersect_mem {α : Type} {f : α → ℕ} {l : List α} {i : ℕ}
    (h : (intersectBits f l).testBit i = true) {a : α} (m : a ∈ l) : (f a).testBit i = true := by
  induction l with
  | nil => simp at m
  | cons b l ih =>
    rw [intersectBits,Nat.testBit_and,Bool.and_eq_true] at h
    rcases List.mem_cons.mp m with rfl|m
    · exact h.1
    exact ih h.2 m

def gain (l : List ℕ) : List ℕ → ℕ
  | [] => 2^5425-1
  | a::g => intersectBits (fun x => seen l (a ^^^ x)) (combos g) &&& gain l g

theorem gain_dim {p : Code} (h : Legal p) {s : List Code} {l : List ℕ}
    (u : ∀ a ∈ l, Vanishes s (linear a)) {g : List ℕ}
    (m : (gain l g).testBit (location p) = true) :
    finrank F (adjoin (spanOf s) p g) = rank s + g.length := by
  induction g with
  | nil => rfl
  | cons a g ih =>
    rw [gain,Nat.testBit_and,Bool.and_eq_true] at m
    have e : sample p a ∉ adjoin (spanOf s) p g := by
      intro c
      obtain ⟨x,z,b⟩ := represented c
      obtain ⟨t,k,r⟩ := (seen_iff h l (a ^^^ x)).mp (intersect_mem m.1 z)
      rw [sample_xor] at r
      exact r (LinearMap.mem_ker.mp (u t k b))
    rw [adjoin,Submodule.finrank_sup_span_singleton e,ih m.2,List.length_cons,Nat.add_assoc]

theorem gain_sound {p : Code} (h : Legal p) {s : List Code} {l : List ℕ}
    (u : ∀ a ∈ l, Vanishes s (linear a)) {g : List ℕ}
    (m : (gain l g).testBit (location p) = true) :
    rank s + g.length ≤ rank (p :: s) := by
  have sub : adjoin (spanOf s) p g ≤ spanOf (p :: s) := by
    clear m
    induction g with
    | nil =>
      apply Submodule.span_mono
      rintro z ⟨t,⟨q,b,rfl⟩,r⟩
      exact ⟨_,⟨q,List.mem_cons_of_mem _ b,rfl⟩,r⟩
    | cons a g ih =>
      rw [adjoin]
      exact sup_le ih (Submodule.span_le.mpr
        (Set.singleton_subset_iff.mpr (sample_mem h List.mem_cons_self a)))
  rw [← gain_dim h u m]
  exact Submodule.finrank_mono sub

end PlanePairs425
end
