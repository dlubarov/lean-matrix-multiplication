import Binary425Exact.LiftRank

/-!
# The cubic encoding of the residual coefficients

The four coefficient blocks are ordered according to the left pencil
squared times the right pencil. Evaluating at the indeterminate keeps
them independent over the binary field. The mask evaluates to t²+t.
-/

set_option autoImplicit false
noncomputable section
namespace Cubic425
open Projection425 Minimal425 ResidualRank425 EqualRows425 LiftRank425 Polynomial

def poly (w : Bits) : F[X] :=
  C (w 0 1) * Polynomial.X^0 + C (w 0 0) * Polynomial.X^1 + C (w 1 1) * Polynomial.X^2 + C (w 1 0) * Polynomial.X^3

def encode : Bits →ₗ[F] Binary425.R where
  toFun w := Binary425.ev (poly w)
  map_add' w v := by
    rw [← map_add]
    apply congrArg Binary425.ev
    simp only [poly,Pi.add_apply,map_add,add_mul]
    abel
  map_smul' c w := by
    rcases ResidualLine425.binary c with rfl|rfl <;> simp [poly]

private theorem coeffs (w : Bits) :
    (poly w).coeff 0 = w 0 1 ∧ (poly w).coeff 1 = w 0 0 ∧
    (poly w).coeff 2 = w 1 1 ∧ (poly w).coeff 3 = w 1 0 := by
  simp only [poly,coeff_add,coeff_C_mul_X_pow] <;> simp

theorem injective : Function.Injective encode := by
  intro w v h
  have e : poly w = poly v := RatFunc.algebraMap_injective F h
  have a := coeffs w
  rw [e] at a
  obtain ⟨e₁,e₂,e₃,e₄⟩ := a
  obtain ⟨f₁,f₂,f₃,f₄⟩ := coeffs v
  funext i k
  fin_cases i <;> fin_cases k
  · exact e₂.symm.trans f₂
  · exact e₁.symm.trans f₁
  · exact e₄.symm.trans f₄
  · exact e₃.symm.trans f₃

theorem encode_mask : encode mask = Binary425.t ^ 2 + Binary425.t := by
  change Binary425.ev (poly mask) = _
  simp [poly,mask,Binary425.t,add_comm]

variable {J : Type} [Fintype J] {a : J → Input} {b : J → Other} {p : J → Z}

/-- The rank-one condition only compares a basis row with an available
row. No hypothesis is made about the binary residual rank. -/
theorem lower (eight : NoEight) (seven : NoSmallThirteen) (six : NoDirectFourteen)
    (form : Formula a b p) (len : Fintype.card J = 32) (clean : Clean a b)
    (line : Line a b p encode) : 3 ≤ delta a b p ∧ NoPair a b :=
  LiftRank425.lower eight seven six form len clean injective line

/-- For the lower bound it suffices to treat the following configurations.
The separation of right factors is needed only in the rank-one case. -/
theorem remaining (eight : NoEight) (seven : NoSmallThirteen) (six : NoDirectFourteen) :
    Binary425Exact.rank F = 33 ↔ ¬ ∃ (a : Fin 32 → Input) (b : Fin 32 → Other)
      (p : Fin 32 → Z), Formula a b p ∧ Clean a b ∧ 2 ≤ delta a b p ∧
        (Line a b p encode → 3 ≤ delta a b p ∧ NoPair a b) := by
  rw [Minimal425.rank_eq_33_iff_no_clean]
  apply not_congr
  constructor
  · rintro ⟨a,b,p,h,clean⟩
    exact ⟨a,b,p,h,clean,ResidualRank425.two eight seven six h (Fintype.card_fin _) clean,
      lower eight seven six h (Fintype.card_fin _) clean⟩
  · rintro ⟨a,b,p,h,clean,_⟩
    exact ⟨a,b,p,h,clean⟩

end Cubic425
end
