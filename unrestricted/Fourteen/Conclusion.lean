module
public import Fourteen.Coverage
public import Fourteen.Homogeneous
public import Fourteen.OneCut
public import Fourteen.Sound
meta import Fourteen.Homogeneous
meta import Check14.Routes
@[expose] public section

namespace Fourteen.Matrix
open Search

set_option maxHeartbeats 2000000 in
/-- An independent certificate for the first products, on all 4096^2
ordered mask pairs. The table generation algorithm is untrusted. -/
theorem routes_checked : (tables 2).all (fun h =>
    let p := routes h.two.reps
    routed h.two.reps p && (dependentPairs h && (allPairs h p && thinAll h))) = true := by
  native_decide

theorem covers {h : Tables} (e : tables 2 = some h) : Covers h := by
  have r := routes_checked
  rw [e,Option.all_some] at r
  exact coverage_of_routes (p := routes h.two.reps) (Bool.and_eq_true_iff.mp r).1

/-- Apply the first-product coverage certificate to the circuit reduction. -/
theorem exact_of_prices (sound : ∀ h, tables 2 = some h → Prices h) (n : Nat) :
    achievable n ↔ 14 ≤ n :=
  exact_of_tables sound (fun _ => covers) n

/-- Reduce optimality to the two families of zero-slice bounds. -/
theorem exact_of_cuts (sound : ∀ h, tables 2 = some h → CutBounds h) (n : Nat) :
    achievable n ↔ 14 ≤ n := by
  apply exact_of_prices
  intro h e
  have r := routes_checked
  rw [e,Option.all_some] at r
  exact (sound h e).prices (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp r).2).1

/-- The costs of the single-extra-gate restrictions suffice. -/
theorem AllHard.bounds {h : Tables} (d : AllHard h) (e : tables 2 = some h) :
    CutBounds h := by
  have r := routes_checked
  rw [e,Option.all_some] at r
  simp only [Bool.and_eq_true_iff] at r
  obtain ⟨path,dep,pairs,thin⟩ := r
  have three := d.three e
  have two := parent_bounds e three d.full
  constructor
  · intro x y hx hy ne reject
    have nx : x ≠ 0 := by rintro rfl; exact ne (by decide)
    have single : Hard [x] 11 :=
      one_cut hx ne (fun _ ht nz diff ok => pair_follow path pairs d.full hx ht nx nz diff ok) thin
    by_cases a : y=0
    · apply single.pull identity_move
      intro z hz
      simp [a,mask_zero,hz x (by simp)]
    by_cases b : x=y
    · apply single.pull identity_move
      intro z hz
      simp [← b,hz x (by simp)]
    exact pair_follow path pairs two hx hy nx a b reject
  · intro x y z hx hy hz ne live full fail
    have nx : x ≠ 0 := by rintro rfl; exact ne (by decide)
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp
      (List.all_eq_true.mp dep x (List.mem_range.mpr hx))
    have ny : y ≠ 0 := by rintro rfl; exact live (eq_of_beq a)
    have diff : x ≠ y := by rintro rfl; exact live (eq_of_beq b)
    exact triple_bound e three hx hy hz (pair_follow path pairs d.full hx hy nx ny diff full) fail

/-- Multiplying a 3 by 2 matrix by a 2 by 3 matrix over the two-element
field with free affine operations, arbitrary fan-out and unrestricted
AND depth is possible with budget n exactly when n is at least 14. -/
theorem optimal (n : Nat) : achievable n ↔ 14 ≤ n :=
  exact_of_cuts (fun _ e => (all_hard e).bounds e) n

theorem no_thirteen : ¬achievable 13 := fun h => (by decide : ¬14 ≤ 13) ((optimal 13).mp h)

end Fourteen.Matrix
