import Binary425Exact.Truth

/-!
# Product lists for the final defect-space tests

Fix a left input and intersect the four truth tables of permissible
right inputs. Read the set bits in increasing order, skipping empty
halves. The product list omits zero inputs on both sides.
-/

set_option autoImplicit false
namespace Products425
open Truth425 Catalog425

def indices : ℕ → ℕ → List ℕ
  | 0, m => if m.testBit 0 then [0] else []
  | d+1, m =>
    if m = 0 then [] else
      indices d (m % 2^(2^d)) ++ (indices d (m >>> (2^d))).map (2^d + ·)

theorem mem_indices (d m b : ℕ) :
    b ∈ indices d m ↔ b < 2^d ∧ m.testBit b = true := by
  induction d generalizing m b with
  | zero =>
    rw [indices,pow_zero]
    by_cases h : b = 0
    · subst b; split <;> simp_all
    · have e : ¬ b < 1 := by omega
      split <;> simp [h,e]
  | succ d ih =>
    rw [indices,pow_succ]
    split
    · subst m; simp
    rw [List.mem_append,List.mem_map,ih,Nat.testBit_mod_two_pow]
    constructor
    · rintro (⟨lt,h⟩|⟨k,h,rfl⟩)
      · exact ⟨by omega,(Bool.and_eq_true_iff.mp h).2⟩
      · rw [ih,Nat.testBit_shiftRight] at h
        exact ⟨by omega,h.2⟩
    · rintro ⟨lt,h⟩
      by_cases e : b < 2^d
      · exact Or.inl ⟨e,by simp [e,h]⟩
      · refine Or.inr ⟨b - 2^d,?_,by omega⟩
        rw [ih,Nat.testBit_shiftRight,Nat.add_sub_of_le (by omega)]
        exact ⟨by omega,h⟩

theorem distinct_indices (d m : ℕ) : (indices d m).Nodup := by
  induction d generalizing m with
  | zero => rw [indices]; split <;> simp
  | succ d ih =>
    rw [indices]
    split
    · simp
    refine List.nodup_append.mpr ⟨ih _,(ih _).map (fun _ _ e => Nat.add_left_cancel e),?_⟩
    intro a h b k
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp k
    have := ((mem_indices _ _ _).mp h).1
    omega

def target (l : Quad) (x y : Bool) : Five :=
  if x then (if y then both l else plain l) else (if y then moved l else 0)

def row (z : Case) (a : ℕ) (i : Fin 4) :=
  agree (Truth425.image z.1 i)
    (target (scaled z.2) ((a % 16).testBit i.val) ((a / 16).testBit i.val))

def allowed (z : Case) (a : ℕ) :=
  row z a 0 &&& row z a 1 &&& row z a 2 &&& row z a 3

def inputs (z : Case) (a : ℕ) := (indices 10 (allowed z a)).filter (· != 0)

def collect (z : Case) (l : List ℕ) : List Pair :=
  l.flatMap fun a => (inputs z a).map fun b => (a,b)

def products (z : Case) := collect z ((List.range 256).filter (· != 0))

theorem mem_products (z : Case) (a b : ℕ) :
    (a,b) ∈ products z ↔
      (a < 256 ∧ a ≠ 0) ∧ (b < 1024 ∧ (allowed z a).testBit b = true) ∧ b ≠ 0 := by
  simp [products,collect,inputs,List.mem_flatMap,List.mem_map,mem_indices]

theorem collect_distinct (z : Case) (l : List ℕ) (h : l.Nodup) : (collect z l).Nodup := by
  induction l with
  | nil => simp [collect]
  | cons a l ih =>
    obtain ⟨n,d⟩ := List.nodup_cons.mp h
    rw [collect,List.flatMap_cons]
    have e : (inputs z a).Nodup := (distinct_indices _ _).filter _
    refine List.nodup_append.mpr ⟨e.map (fun _ _ h => congrArg Prod.snd h),ih d,?_⟩
    intro x m y k eq
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp m
    obtain ⟨c,mc,t⟩ := List.mem_flatMap.mp k
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp t
    cases eq
    exact n mc

theorem distinct (z : Case) : (products z).Nodup :=
  collect_distinct z _ (List.nodup_range.filter _)

end Products425
