import Binary425Exact.FinalSearch

/-!
# The forty nonzero four-column projections

The exceptional cubic system allows two free bits in the fifth column.
We use the order of the first four columns in the separate search. The
second component of each pair still uses the five-bit stride of Products.
-/

set_option autoImplicit false
namespace Forty425
open Catalog425 ProductTest425 Products425 FinalSearch425

abbrev Index := Fin 40

def rep : Index → Pair := ![
  (2,66), (3,96), (6,198), (7,224), (10,330), (11,352), (14,462), (15,480),
  (16,33), (17,32), (18,34), (22,38), (26,42), (30,46), (34,2), (48,3),
  (80,165), (82,162), (85,160), (86,166), (90,170), (94,174), (102,6), (112,7),
  (144,297), (146,290), (150,294), (153,288), (154,298), (158,302), (170,10), (176,11),
  (208,429), (210,418), (214,422), (218,426), (221,416), (222,430), (238,14), (240,15)]

def trim (b : ℕ) := b % 16 + 32 * (b / 32 % 16)

def coveredPair (p : Pair) : Bool :=
  trim p.2 == 0 || (List.finRange 40).any (fun i => rep i == (p.1,trim p.2))

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 4096 in
theorem covered : (products exceptional).all coveredPair = true := by decide +kernel

noncomputable section
open Projection425 ColumnProjection425 ProductSpan425

def point (i : Index) := blocks4 (lx (rep i).1) (ly (rep i).1)
  (fun j => ru (rep i).2 j.castSucc) (fun j => rv (rep i).2 j.castSucc)

theorem point_eq (i : Index) : point i = all4 takeFour (product (rep i)) := by
  ext r c
  all_goals
    change _ = project takeFour _ r c
    rw [project_apply]
    rfl

set_option maxHeartbeats 30000000 in
theorem bits : ∀ b : Fin 1024, ∀ j : Fin 4,
    ru b.val j.castSucc = ru (trim b.val) j.castSucc ∧
    rv b.val j.castSucc = rv (trim b.val) j.castSucc := by decide +kernel

theorem project_product (a b : ℕ) (h : b < 1024) :
    all4 takeFour (product (a,b)) = all4 takeFour (product (a,trim b)) := by
  ext i j
  all_goals
    change project takeFour _ i j = project takeFour _ i j
    rw [project_apply,project_apply]
    simp [product,blocks,outer,
      (bits ⟨b,h⟩ j).1,(bits ⟨b,h⟩ j).2]

theorem project_zero (a : ℕ) : all4 takeFour (product (a,0)) = 0 := by
  have u : ru 0 = 0 := funext (show ∀ i, ru 0 i = 0 by decide +kernel)
  have v : rv 0 = 0 := funext (show ∀ i, rv 0 i = 0 by decide +kernel)
  have e : product (a,0) = 0 := by
    ext <;> simp [product,blocks,outer,u,v]
  rw [e,map_zero]

theorem index_of {t : Z × D} (m : t ∈ available exceptional) (n : all4 takeFour t ≠ 0) :
    ∃ i, point i = all4 takeFour t := by
  obtain ⟨⟨a,b⟩,h,rfl⟩ := m
  have c := List.all_eq_true.mp covered (a,b) h
  have e := project_product a b ((mem_products _ _ _).mp h).2.1.1
  simp only [coveredPair,Bool.or_eq_true,beq_iff_eq,List.any_eq_true] at c
  rcases c with z | ⟨i,_,q⟩
  · rw [e,z,project_zero] at n
    exact (n rfl).elim
  exact ⟨i,by rw [point_eq,q,e]⟩

end
end Forty425
