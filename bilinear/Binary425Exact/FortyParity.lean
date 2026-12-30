import Binary425Exact.FortyGrid

/-!
# Equations supported on the vertex pairs

An equation missing at most two of the sixteen triples misses none.
The fifteen nonzero possibilities are listed below. For each of the
three blocks we give a nonzero output functional, with a correction
by defect coordinates, obstructing the corresponding restriction.
-/

set_option autoImplicit false
namespace FortyParity425
open Module Projection425 ColumnProjection425 Forty425 FortyCode425 FortyGrid425
open FortyOutput425 FortyPlane425 FortyWeight425 TruthBits425

def triples : ℕ := 0x2e363a3c00
def zeros : Axis → ℕ := ![0xeff7fbfd55,0x3f3f3f3fff,0xfefefefeaa]

abbrev Test := Index × List Coord × List Slot

def table : List (ℕ × (Axis → Test)) := [
  (0x5149454355,![(0,[(0,1),(1,1)],[]),(0,[(0,0),(1,1)],[]),(9,[(0,0),(0,1)],[])]),
  (0x404085835a,![(12,[(0,3),(3,0)],[2,3]),(1,[(0,0),(0,3)],[]),(1,[(0,0),(0,3)],[])]),
  (0x1109c0c00f,![(10,[(0,1),(0,3),(1,0),(3,0)],[0,1]),(1,[(0,1),(0,3)],[]),(1,[(0,1),(0,3)],[])]),
  (0x4089408366,![(11,[(0,2),(2,0)],[1,3]),(1,[(0,0),(0,2)],[]),(1,[(0,0),(0,2)],[])]),
  (0x11c005c033,![(10,[(0,1),(0,2),(1,0),(2,0)],[0,2]),(1,[(0,1),(0,2)],[]),(1,[(0,1),(0,2)],[])]),
  (0x00c9c5003c,![(11,[(0,2),(0,3),(2,0),(3,0)],[1,2]),(3,[(0,2),(0,3)],[]),(3,[(0,2),(0,3)],[])]),
  (0x5180804369,![(10,[(0,1),(0,2),(0,3),(1,0),(2,0),(3,0)],[0,3]),(0,[(0,1),(1,1),(2,1),(3,1)],[]),(3,[(0,0),(0,1),(0,2),(0,3)],[])]),
  (0xc00905c0c3,![(10,[(0,1),(0,2),(0,3),(1,0),(2,0),(3,0)],[0,3]),(1,[(0,1),(0,2),(0,3)],[]),(1,[(0,1),(0,2),(0,3)],[])]),
  (0x9140408396,![(11,[(0,2),(0,3),(2,0),(3,0)],[1,2]),(1,[(0,0),(0,2),(0,3)],[]),(1,[(0,0),(0,2),(0,3)],[])]),
  (0x8049804399,![(10,[(0,1),(0,2),(1,0),(2,0)],[0,2]),(0,[(0,1),(1,1),(2,1)],[]),(3,[(0,0),(0,1),(0,2)],[])]),
  (0xd100c500cc,![(11,[(0,2),(2,0)],[1,3]),(3,[(0,2)],[]),(3,[(0,2)],[])]),
  (0x80804543a5,![(10,[(0,1),(0,3),(1,0),(3,0)],[0,1]),(0,[(0,1),(1,1),(3,1)],[]),(5,[(0,0),(0,1),(0,3)],[])]),
  (0xd1c90000f0,![(12,[(0,3),(3,0)],[2,3]),(5,[(0,3)],[]),(5,[(0,3)],[])]),
  (0xc0c0c0c0ff,![(0,[(0,1),(1,1)],[]),(1,[(0,1)],[]),(1,[(0,1)],[])]),
  (0x91898583aa,![(3,[(2,0)],[5,7,9,11]),(1,[(0,0)],[]),(1,[(0,0)],[])])]

def check : List Slot → ℕ → Bool
  | [],x => x == 0 || 2 < weight (x &&& triples) || table.any (fun t => t.1 == x)
  | j::js,x => check js x && check js (x ^^^ row j)

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 4096 in
theorem sparse : check (List.finRange 12) 0 = true := by decide +kernel

noncomputable section

theorem check_sound (φ : Dual F V) (l : List Slot) (a : ℕ) (h : check l a = true) :
    let x := a ^^^ encode φ l
    x ≠ 0 → weight (x &&& triples) ≤ 2 → ∃ t ∈ table, t.1 = x := by
  induction l generalizing a with
  | nil =>
    simp only [check,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq,List.any_eq_true] at h
    simp only [encode,Nat.xor_zero]
    intro n w
    exact h.resolve_left fun t => t.elim n (Nat.not_lt_of_le w)
  | cons j l ih =>
    rw [check,Bool.and_eq_true] at h
    simp only [encode]
    split
    · exact ih a h.1
    · rw [← Nat.xor_assoc]
      exact ih _ h.2

def corr : List Slot → Defect →ₗ[F] F
  | [] => 0
  | j::js => component j + corr js

def readBits (i : Index) : List Slot → F
  | [] => 0
  | j::js => get i.val (row j) + readBits i js

theorem read_corr (i : Index) (l : List Slot) : readBits i l = corr l (point i).2 := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    rw [readBits,row_eq,ih]
    rfl

def test (x : ℕ) (c : Test) :=
  (form c.2.1 (point c.1).1 == 1) && (List.finRange 40).all (fun i =>
    x.testBit i.val || form c.2.1 (point i).1 == readBits i c.2.2)

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 4096 in
theorem verified : table.all (fun t => (List.finRange 3).all fun a =>
    test (t.1 &&& zeros a) (t.2 a)) = true := by decide +kernel

theorem obstruct {n x : ℕ} {f : Fin n → Index} (h : avoids f x) (c : Test)
    (v : test x c = true) (sp : spans f) : False := by
  simp only [test,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,
    Bool.or_eq_true,List.mem_finRange,forall_const,read_corr] at v
  let A := (form c.2.1).comp (LinearMap.fst F Q Defect)
  let B := (corr c.2.2).comp (LinearMap.snd F Q Defect)
  have e : Submodule.span F (Set.range (point ∘ f)) ≤ (A-B).ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    exact LinearMap.mem_ker.mpr (sub_eq_zero.mpr
      ((v.2 (f j)).resolve_left (by rw [h j]; decide)))
  have t : form c.2.1 (point c.1).1 - corr c.2.2 0 = 0 :=
    LinearMap.mem_ker.mp (e (sp _))
  rw [map_zero,sub_zero,v.1] at t
  exact one_ne_zero t

theorem zero {n : ℕ} {f : Fin n → Index} (sp : spans f) (a : Axis) (φ : Dual F V)
    (few : weight (mask φ &&& triples) ≤ 2) (h : avoids f (mask φ &&& zeros a)) :
    φ = 0 := by
  have g := check_sound φ _ _ sparse
  simp only [Nat.zero_xor] at g
  by_cases e : mask φ = 0
  · exact FortyCode425.injective (e.trans mask_zero.symm)
  obtain ⟨t,m,k⟩ := g e few
  have u := List.all_eq_true.mp (List.all_eq_true.mp verified _ m) a (List.mem_finRange _)
  rw [k] at u
  exact (obstruct h _ u sp).elim

end
end FortyParity425
