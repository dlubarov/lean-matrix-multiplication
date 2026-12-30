import Binary425Exact.Generators
import Binary425Exact.NextProduct

/-!
# Expansion on every subspace and the generating triple

Independence of the twenty square products passes to every subspace
of the five-dimensional side. The dimension estimate then applies in
whichever order maximizes the first pair.
-/

namespace Expansion425
open Module Binary425.Growth

variable {K E : Type} [Field K] [AddCommGroup E] [Module K E] [FiniteDimensional K E]

def squares (V : Submodule K E) (a b c : E →ₗ[K] E) : Submodule K E :=
  V ⊔ (V.map a).map a ⊔ (V.map b).map b ⊔ (V.map c).map c

private theorem compare {U V X Y : Submodule K E} (uv : U ≤ V) (xy : X ≤ Y)
    (f : E →ₗ[K] E) :
    finrank K (Y ⊔ (V.map f).map f : Submodule K E) + finrank K X + finrank K U ≤
    finrank K (X ⊔ (U.map f).map f : Submodule K E) + finrank K Y + finrank K V := by
  rw [← Submodule.map_comp,← Submodule.map_comp]
  have lo := increment X U (f.comp f)
  have hi := increment Y V (f.comp f)
  have mono := Submodule.finrank_mono
    (le_inf (inf_le_left.trans uv)
      (inf_le_right.trans (Submodule.comap_mono (f:=f.comp f) xy)) :
      U ⊓ X.comap (f.comp f) ≤ V ⊓ Y.comap (f.comp f))
  omega

theorem restrict {U V : Submodule K E} {a b c : E →ₗ[K] E}
    (uv : U ≤ V) (sq : 4 * finrank K V ≤ finrank K (squares V a b c)) :
    4 * finrank K U ≤ finrank K (squares U a b c) := by
  have m (f : E →ₗ[K] E) : (U.map f).map f ≤ (V.map f).map f :=
    Submodule.map_mono (Submodule.map_mono uv)
  have e := compare uv uv a
  have f := compare uv (sup_le_sup uv (m a)) b
  have g := compare uv (sup_le_sup (sup_le_sup uv (m a)) (m b)) c
  unfold squares at *
  omega

private theorem ordered {U : Submodule K E} {a b c : E →ₗ[K] E}
    (ab : Commute a b) (ac : Commute a c)
    (hb : finrank K (U ⊔ U.map b : Submodule K E) ≤ finrank K (U ⊔ U.map a : Submodule K E))
    (hc : finrank K (U ⊔ U.map c : Submodule K E) ≤ finrank K (U ⊔ U.map a : Submodule K E))
    (sq : 4 * finrank K U ≤ finrank K (squares U a b c)) :
    29 * finrank K U ≤ 14 * finrank K (step U a b c) := by
  have m : U ≤ step U a b c := le_sup_left.trans (le_sup_left.trans le_sup_left)
  refine NextProduct425.expand ab ac m (le_sup_right.trans (le_sup_left.trans le_sup_left))
    (le_sup_right.trans le_sup_left) le_sup_right hb hc (sq.trans (Submodule.finrank_mono ?_))
  exact sup_le_sup (sup_le_sup (sup_le_sup m le_rfl) le_rfl) le_rfl

theorem expand {U : Submodule K E} {a b c : E →ₗ[K] E}
    (ab : Commute a b) (ac : Commute a c) (bc : Commute b c)
    (sq : 4 * finrank K U ≤ finrank K (squares U a b c)) :
    29 * finrank K U ≤ 14 * finrank K (step U a b c) := by
  let d (f : E →ₗ[K] E) := finrank K (U ⊔ U.map f : Submodule K E)
  have last (ha : d a ≤ d c) (hb : d b ≤ d c) :
      29 * finrank K U ≤ 14 * finrank K (step U a b c) := by
    rw [show step U a b c = step U c a b by unfold step; ac_rfl]
    exact ordered ac.symm bc.symm ha hb (by
      rw [show squares U c a b = squares U a b c by unfold squares; ac_rfl]
      exact sq)
  rcases le_total (d b) (d a) with h|h
  · rcases le_total (d c) (d a) with k|k
    · exact ordered ab ac h k sq
    · exact last k (h.trans k)
  · rcases le_total (d c) (d b) with k|k
    · rw [show step U a b c = step U b a c by unfold step; ac_rfl]
      exact ordered ab.symm bc h k (by
        rw [show squares U b a c = squares U a b c by unfold squares; ac_rfl]
        exact sq)
    · exact last (h.trans k) k

/-- Pick a generating triple while avoiding any prescribed finite set of parameters. -/
theorem generate {V : Submodule K E} {a b c : E →ₗ[K] E}
    (ab : Commute a b) (ac : Commute a c) (bc : Commute b c)
    (dv : finrank K V = 5) (dw : finrank K (step V a b c) = 12)
    (sq : 20 ≤ finrank K (squares V a b c))
    (s : Set K) (inf : s.Infinite) :
    ∃ r ∈ s, Generators425.triple V a b c r = step V a b c :=
  Generators425.generate dv dw
    (fun _ h => expand ab ac bc (restrict h (by rw [dv]; exact sq))) s inf

end Expansion425
