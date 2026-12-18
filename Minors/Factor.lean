module

public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.FieldSimp

/-! The orthogonality argument for split quadratic forms, valid in characteristic two. -/
@[expose] public section

namespace Minors
open Module Submodule
noncomputable section
variable {F V W : Type} [Field F] [AddCommGroup V] [Module F V]
  [AddCommGroup W] [Module F W]

lemma rankMap (f : V →ₗ[F] W) (A : Submodule F V) [FiniteDimensional F A] :
    finrank F (A.map f) + finrank F (A ⊓ LinearMap.ker f : Submodule F V) = finrank F A := by
  have h := (f.domRestrict A).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict,
    ← A.finrank_map_subtype_eq (Submodule.comap A.subtype (LinearMap.ker f)),
    Submodule.map_comap_subtype] at h
  exact h

variable {ι : Type} [Fintype ι]
abbrev Pair (F ι : Type) := (ι → F) × (ι → F)

def polar : Pair F ι →ₗ[F] Dual F (Pair F ι) where
  toFun x := {
    toFun := fun y => ∑ i, (x.1 i * y.2 i + x.2 i * y.1 i)
    map_add' := by
      intros
      simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intros; ring
    map_smul' := by
      intros
      simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, RingHom.id_apply,
        smul_eq_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl; intros; ring }
  map_add' := by
    intros; apply LinearMap.ext; intro z
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply,
      Prod.fst_add, Prod.snd_add, Pi.add_apply, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intros; ring
  map_smul' := by
    intros; apply LinearMap.ext; intro z
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply,
      Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, RingHom.id_apply,
      smul_eq_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl; intros; ring

lemma polar_inj : Function.Injective (polar (F:=F) (ι:=ι)) := by
  classical
  intro x y h
  apply Prod.ext <;> funext i
  · have e := DFunLike.congr_fun h (0, Pi.single i 1)
    simpa [polar, Pi.single_apply] using e
  · have e := DFunLike.congr_fun h (Pi.single i 1, 0)
    simpa [polar, Pi.single_apply] using e

lemma orth_bound (M : V →ₗ[F] Pair F ι) (A : Submodule F V)
    (h : ∀ x w, w ∈ A → polar (M w) (M x) = 0)
    (nz : ∃ x y, polar (M x) (M y) ≠ 0) :
    finrank F (A.map M) < Fintype.card ι := by
  have lt : A.map M < LinearMap.range M := by
    refine lt_of_le_not_ge (by rintro _ ⟨x,_,rfl⟩; exact LinearMap.mem_range_self M x) ?_
    intro he
    obtain ⟨x,y,hx⟩ := nz
    obtain ⟨w,hw,eq⟩ := he (LinearMap.mem_range_self M x)
    apply hx; rw [← eq]; exact h y w hw
  have le : (A.map M).map polar ≤ (LinearMap.range M).dualAnnihilator := by
    rintro _ ⟨_,⟨w,hw,rfl⟩,rfl⟩
    rw [Submodule.mem_dualAnnihilator]
    rintro _ ⟨x,rfl⟩
    exact h x w hw
  have b := Submodule.finrank_mono le
  rw [← LinearMap.range_domRestrict, LinearMap.finrank_range_of_inj
    (f := polar.domRestrict (A.map M)) (fun _ _ h => Subtype.ext (polar_inj h))] at b
  have c := Subspace.finrank_add_finrank_dualAnnihilator_eq (LinearMap.range M)
  have e := Submodule.finrank_lt_finrank_of_lt lt
  rw [finrank_prod, finrank_pi] at c
  omega

lemma growth [FiniteDimensional F V] (E H : Submodule F (Dual F V))
    (M : V →ₗ[F] Pair F ι)
    (h : ∀ x w, w ∈ E.dualCoannihilator → polar (M w) (M x) = 0)
    (nz : ∃ x y, polar (M x) (M y) ≠ 0)
    (kill : E.dualCoannihilator ⊓ LinearMap.ker M ≤ H.dualCoannihilator) :
    finrank F H < finrank F E + Fintype.card ι := by
  have a := orth_bound M E.dualCoannihilator h nz
  have b := rankMap M E.dualCoannihilator
  have c := Submodule.finrank_mono kill
  have d := Subspace.finrank_add_finrank_dualCoannihilator_eq E
  have e := Subspace.finrank_add_finrank_dualCoannihilator_eq H
  omega
