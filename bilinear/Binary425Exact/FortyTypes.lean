import Binary425Exact.FortyCost
import Binary425Exact.FifthBudget

/-!
# Which projections can contribute rank-two left factors?

Classes 0, 1 and 2 correspond to a vanishing x, y or x+y. Each
class projects to distinct coordinate vectors in the defect code.
Class 3 consists of the sixteen points with three nonzero coordinates.
-/

set_option autoImplicit false
namespace FortyTypes425
open Module Projection425 Forty425 FortyCode425 FortyReduction425 FortyPerm425
open ColumnProjection425 FifthColumn425 FifthBudget425

def kind : Index → Fin 4 := ![
  1,1,1,1,1,1,1,1,0,2,3,3,3,3,2,0,0,3,2,3,3,3,2,0,0,3,3,2,3,3,2,0,0,3,3,3,2,3,2,0]

def slot : Index → Slot := ![
  0,8,1,9,2,10,3,11,4,4,0,1,2,3,0,8,5,0,5,1,2,3,1,9,6,0,1,6,2,3,2,10,7,0,1,2,7,3,3,11]

theorem unique : ∀ i j : Index, kind i ≠ 3 → kind i = kind j → slot i = slot j → i = j := by
  decide +kernel

noncomputable section
theorem coordinate (i : Index) (s : kind i ≠ 3) :
    label (point i).2 = Pi.basisFun F Slot (slot i) := by
  funext j
  rw [← row_eq,Pi.basisFun_apply]
  exact (show ∀ a : Index, kind a ≠ 3 → ∀ b : Slot,
    TruthBits425.get a.val (row b) = (Pi.single (slot a) 1 : V) b by decide +kernel) i s j

theorem nonzero (i : Index) : point i ≠ 0 := by
  have t : label (point i).2 (slot i) = 1 := by
    rw [← row_eq]
    exact (show ∀ a : Index, TruthBits425.get a.val (row (slot a)) = 1 by decide +kernel) i
  intro h
  rw [h] at t
  simp at t

theorem left {i : Index} {W : Space} {a : Z × D}
    (m : a ∈ lifts W) (e : point i = all4 takeFour a) :
    ∃ u v, a = blocks (FortyPerm425.x i) (FortyPerm425.y i) u v := by
  obtain ⟨t,s,u,v,rfl⟩ := m.2
  rw [project_blocks] at e
  obtain ⟨eq₁,eq₂⟩ := left_unique e (nonzero i)
  exact ⟨u,v,by rw [← eq₁,← eq₂]; rfl⟩

def block : Fin 4 → FifthBudget425.Map := ![p,q,r,0]

theorem vanishes {i : Index} {W : Space} {a : Z × D}
    (m : a ∈ lifts W) (e : point i = all4 takeFour a) : block (kind i) a.2 = 0 := by
  obtain ⟨u,v,rfl⟩ := left m e
  have s : ∀ i : Index, ∀ j : Fin 4,
      (kind i = 0 → x i j = 0) ∧ (kind i = 1 → y i j = 0) ∧
      (kind i = 2 → x i j + y i j = 0) := by decide +kernel
  ext j k
  rcases (show kind i = 0 ∨ kind i = 1 ∨ kind i = 2 ∨ kind i = 3 by omega) with h|h|h|h
  · change _ = 0
    rw [h]
    change x i j * _ = _
    rw [(s i j).1 h,zero_mul]
  · rw [h]
    change y i j * _ = 0
    rw [(s i j).2.1 h,zero_mul]
  · rw [h]
    change (x i j + y i j) * (u k + v k) = (0 : F)
    rw [(s i j).2.2 h,zero_mul]
  · rw [h]; rfl

end
end FortyTypes425
