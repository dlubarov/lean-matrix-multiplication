import Binary425Exact.PlaneCover

/-!
# Checking failures of the row and column tests

A rejection supplies a rectangle, one of its six lines, and two subset
sums of corners of other rectangles. If both generators of the line
are those sums, the rectangle cannot admit a private functional.
-/

set_option autoImplicit false
noncomputable section
namespace PlanePairs425
open Projection425 Rectangles425

def matrix (a : ℕ) : Z := Matrix.of fun i j => TruthBits425.get (5*i.val+j.val) a

theorem matrix_zero : matrix 0 = 0 := by
  ext
  exact TruthBits425.get_zero _

theorem matrix_add (a b : ℕ) : matrix (a ^^^ b) = matrix a + matrix b := by
  ext
  exact TruthBits425.xor _ _ _

def tensor (a b : ℕ) : ℕ :=
  (if a.testBit 0 then b else 0) |||
  (if a.testBit 1 then b <<< 5 else 0) |||
  (if a.testBit 2 then b <<< 10 else 0) |||
  (if a.testBit 3 then b <<< 15 else 0)

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 4000000 in
set_option maxHeartbeats 16000000 in
theorem tensor_eq {a b : ℕ} (x : a < 16) (y : b < 32) :
    matrix (tensor a b) = outer (vec 4 a) (vec 5 b) := by
  have check : ∀ a : Fin 16, ∀ b : Fin 32, ∀ i : Fin 4, ∀ j : Fin 5,
      TruthBits425.get (5*i.val+j.val) (tensor a b) =
        TruthBits425.get i.val a * TruthBits425.get j.val b := by decide +kernel
  ext i j
  exact check ⟨a,x⟩ ⟨b,y⟩ i j

def nw (p : Code) := tensor p.1.1 p.2.1
def ne (p : Code) := tensor p.1.1 p.2.2
def sw (p : Code) := tensor p.1.2 p.2.1
def se (p : Code) := tensor p.1.2 p.2.2

def raw (p : Code) := [nw p,ne p,sw p,se p]

theorem read_corners {p : Code} (h : Legal p) :
    matrix (nw p) = outer (decode p).x (decode p).u ∧
    matrix (ne p) = outer (decode p).x (decode p).v ∧
    matrix (sw p) = outer (decode p).y (decode p).u ∧
    matrix (se p) = outer (decode p).y (decode p).v :=
  ⟨tensor_eq (pool_lt h.1).1 (pool_lt h.2).1,tensor_eq (pool_lt h.1).1 (pool_lt h.2).2,
    tensor_eq (pool_lt h.1).2 (pool_lt h.2).1,tensor_eq (pool_lt h.1).2 (pool_lt h.2).2⟩

theorem mem_raw {p : Code} (h : Legal p) {a : ℕ} (m : a ∈ raw p) :
    matrix a ∈ corners (decode p) := by
  obtain ⟨x,y,u,v⟩ := read_corners h
  simp only [raw,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl <;> simp [corners,x,y,u,v]

def edges (p : Code) (k : ℕ) : ℕ × ℕ :=
  match k with
  | 0 => (nw p,ne p)
  | 1 => (sw p,se p)
  | 2 => (nw p ^^^ sw p,ne p ^^^ se p)
  | 3 => (nw p,sw p)
  | 4 => (ne p,se p)
  | _ => (nw p ^^^ ne p,sw p ^^^ se p)

theorem free_edges {p : Code} (h : Legal p) {S : Submodule F Z} (f : Free S (decode p)) (k : ℕ) :
    strip S (matrix (edges p k).1) (matrix (edges p k).2) := by
  obtain ⟨x,y,u,v⟩ := read_corners h
  obtain ⟨a,b,c,d,e,g⟩ := f
  unfold edges
  split <;> simp only [matrix_add,x,y,u,v] <;> assumption

def other (s : List Code) (p : Code) := (s.filter (· != p)).flatMap raw

def reduce : List ℕ → ℕ → ℕ
  | [],_ => 0
  | a::l,w => (if w.testBit 0 then a else 0) ^^^ reduce l (w >>> 1)

theorem reduce_mem {l : List ℕ} {S : Submodule F Z} (h : ∀ a ∈ l, matrix a ∈ S) (w : ℕ) :
    matrix (reduce l w) ∈ S := by
  induction l generalizing w with
  | nil => rw [reduce,matrix_zero]; exact S.zero_mem
  | cons a l ih =>
    rw [reduce,matrix_add]
    refine S.add_mem ?_ (ih (fun b m => h b (List.mem_cons_of_mem a m)) _)
    split
    · exact h _ List.mem_cons_self
    rw [matrix_zero]
    exact S.zero_mem

def lineCheck (width pos : ℕ) (s : List Code) (w : ℕ) : Bool :=
  let p := unpack (w % 1048576)
  let u := edges p ((w >>> 20) % 8)
  let l := other s p
  s.contains p && reduce l ((w >>> 23) % (2^width)) == u.1 && reduce l (w >>> pos) == u.2

theorem line_failure {width pos : ℕ} {s : List Code} {w : ℕ} (test : lineCheck width pos s w = true) : ¬ Possible s := by
  rintro ⟨t,h,m⟩
  let p := unpack (w % 1048576)
  let k := (w >>> 20) % 8
  have b : p ∈ s ∧ reduce (other s p) ((w >>> 23) % (2^width)) = (edges p k).1 ∧
      reduce (other s p) (w >>> pos) = (edges p k).2 := by
    simpa only [lineCheck,Bool.and_eq_true,beq_iff_eq,List.contains_iff_mem,and_assoc] using test
  obtain ⟨i,hi⟩ := m _ b.1
  have a : Legal p := hi ▸ h.1 i
  let U := Set.range (decode ∘ t) \ {decode p}
  have f : Free (space U) (decode p) :=
    (good_iff.mp h.2).2 _ ⟨i,congrArg decode hi⟩
  have o : ∀ z ∈ other s p, matrix z ∈ space U := by
    intro z hz
    obtain ⟨q,e,bq⟩ := List.mem_flatMap.mp hz
    obtain ⟨mem,diff⟩ := List.mem_filter.mp e
    obtain ⟨j,rfl⟩ := m q mem
    refine Submodule.subset_span ⟨_,⟨⟨j,rfl⟩,?_⟩,mem_raw (h.1 j) bq⟩
    intro same
    have eq : (decode ∘ t) j = (decode ∘ t) i :=
      (Set.mem_singleton_iff.mp same).trans (congrArg decode hi).symm
    exact (bne_iff_ne.mp diff) ((congrArg t (distinct h.2 eq)).trans hi)
  have x := free_edges a f k
  rw [← b.2.1,← b.2.2] at x
  exact x.elim (fun n => n (reduce_mem o _)) (fun n => n (reduce_mem o _))

def blocked := lineCheck 12 35

theorem failure {s : List Code} {w : ℕ} (test : blocked s w = true) : ¬ Possible s :=
  line_failure test

def reject (B : Bank) (a n w : ℕ) : Bool :=
  (List.range n).all fun i => blocked (entry B (a+i)) (field 48 w i)

theorem reject_sound {B : Bank} {a n w : ℕ} (h : reject B a n w = true) :
    ∀ i, a ≤ i → i < a+n → ¬ Possible (entry B i) := by
  intro i lo hi
  have f := List.all_eq_true.mp h (i-a) (List.mem_range.mpr (by omega))
  rw [Nat.add_sub_of_le lo] at f
  exact failure f

end PlanePairs425
end
