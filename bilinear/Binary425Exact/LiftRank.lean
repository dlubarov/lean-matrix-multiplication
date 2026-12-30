import Binary425Exact.ResidualRank

/-!
# From rank one on the lifts to binary residual rank at least three

Encode the four coefficients into a field by any injective binary
linear map. The condition used here is the vanishing of every two by
two minor between an original row and a row available in the product
span. Three rows on a common right factor would add to a nonzero binary
row times the encoding of the mask. This would force binary rank one.
-/

set_option autoImplicit false
noncomputable section
namespace LiftRank425
open Projection425 Minimal425 CrossRows425 Elimination425 EqualRows425 ResidualRank425 Module
open scoped Classical

variable {J K : Type} [Fintype J] [Field K] [Algebra F K]
variable {a : J → Input} {b : J → Other} {p : J → Z}

def entry (a : J → Input) (b : J → Other) (p : J → Z)
    (u : Input) (v : Other) (c : Index) : Bits :=
  row u v c • mask - blockWord (pay p (CrossRank425.columns a b c)) u v

def Line (a : J → Input) (b : J → Other) (p : J → Z) (enc : Bits →ₗ[F] K) : Prop :=
  ∀ (u : Input) (v : Other), Available a b u v → ∀ j c d,
    enc (entry a b p u v c) * enc (entry a b p (a j) (b j) d) =
    enc (entry a b p u v d) * enc (entry a b p (a j) (b j) c)

theorem available_add {u v : Input} {w : Other}
    (hu : Available a b u w) (hv : Available a b v w) : Available a b (u+v) w := by
  obtain ⟨r,hr⟩ := hu
  obtain ⟨s,hs⟩ := hv
  refine ⟨r+s,fun A B => ?_⟩
  simp only [LinearMap.add_apply,Pi.add_apply,add_mul,Finset.sum_add_distrib,hr A B,hs A B]

theorem add_entry (a : J → Input) (b : J → Other) (p : J → Z)
    (u v : Input) (w : Other) (c : Index) :
    entry a b p u w c + entry a b p v w c + entry a b p (u+v) w c =
      (row u w c + row v w c + row (u+v) w c) • mask := by
  have add (φ : Module.Dual F Z) : blockWord φ (u+v) w = blockWord φ u w + blockWord φ v w := by
    funext k l
    have e : raw (u+v) w k l = raw u w k l + raw v w k l := by
      ext
      simp [raw,x,add_mul]
    simp only [blockWord,Pi.add_apply,e,map_add]
  have step (r s t d e : Bits) : (r-d)+(s-e)+(t-(d+e)) = r+s+t := by
    calc
      _ = r+s+t - (d+e+(d+e)) := by abel
      _ = _ := by rw [ZModModule.add_self,sub_zero]
  unfold entry
  rw [add,add_smul,add_smul]
  exact step _ _ _ _ _

theorem not_additive (u v : Input) (w : Other) (nw : w ≠ 0)
    (hu : Full u) (hv : Full v) (hs : Full (u+v)) :
    ∃ c, row u w c + row v w c + row (u+v) w c = 1 := by
  have active (t : Input) (f : Full t) : ResidualLine425.full (x t 0) (x t 1) := by
    obtain ⟨i,k,m⟩ := pivot t f
    refine ⟨i,k,?_⟩
    rw [ResidualLine425.det,mul_comm (x t 1 i)]
    exact ne_zero_of_eq_one m
  let B (l : Fin 2 × Fin 5) := y w l.1 l.2
  have hit : ∃ l, B l ≠ 0 := by
    by_contra! h
    exact nw (LinearMap.ext (linear_zero _ (fun k j => h (k,j))))
  by_contra! bad
  apply ResidualLine425.no_shared_right _ _ _ _ B hit (active _ hu) (active _ hv) (active _ hs)
  rintro i k ⟨l,j⟩
  simp only [ResidualLine425.det]
  rw [mul_comm (x u 1 i),mul_comm (x v 1 i),mul_comm ((x u 1 + x v 1) i)]
  exact (ResidualLine425.binary _).resolve_right (bad (i,k,l,j))

variable {enc : Bits →ₗ[F] K}

theorem unique (inj : Function.Injective enc) (line : Line a b p enc)
    (big : 2 ≤ delta a b p) : NoPair a b := by
  intro u v w nw fu fv fs hu hv
  obtain ⟨c,hc⟩ := not_additive u v w nw fu fv fs
  let z (d : Index) := row u w d + row v w d + row (u+v) w d
  let Y := residual a b p ∘ CrossRank425.columns a b
  have nz : enc mask ≠ 0 := by
    intro e
    have h := inj (e.trans (map_zero enc).symm)
    exact one_ne_zero (show (1:F) = 0 from congrFun (congrFun h 0) 0)
  have one (d : Index) : Y d = z d • Y c := by
    funext j
    have e := congrArg₂ (· + ·) (congrArg₂ (· + ·) (line _ _ hu j c d) (line _ _ hv j c d))
      (line _ _ (available_add hu hv) j c d)
    simp only [← add_mul,← map_add,add_entry,hc,one_smul] at e
    change enc mask * enc (Y d j) = enc (z d • mask) * enc (Y c j) at e
    apply inj
    apply mul_left_cancel₀ nz
    rw [e,Pi.smul_apply,map_smul,map_smul,smul_mul_assoc,mul_smul_comm]
  have bound : Submodule.span F (Set.range Y) ≤ F ∙ Y c := by
    apply Submodule.span_le.mpr
    rintro _ ⟨d,rfl⟩
    exact Submodule.mem_span_singleton.mpr ⟨z d,(one d).symm⟩
  have up := finrank_span_le_card (R:=F) ({Y c} : Set (J → Bits))
  simp only [Set.toFinset_singleton,Finset.card_singleton] at up
  exact Nat.not_le_of_gt big ((Submodule.finrank_mono bound).trans up)

theorem lower (eight : NoEight) (seven : NoSmallThirteen) (six : NoDirectFourteen)
    (form : Formula a b p) (len : Fintype.card J = 32) (clean : Clean a b)
    (inj : Function.Injective enc) (line : Line a b p enc) :
    3 ≤ delta a b p ∧ NoPair a b :=
  ⟨three eight seven six form len clean (unique inj line),
    unique inj line (two eight seven six form len clean)⟩

end LiftRank425
end
