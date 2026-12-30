import Binary425Exact.Cubic
import Binary425Exact.PolynomialLine

/-!
# The residual line has a linear generator
-/

noncomputable section
namespace Generator425
open Projection425 Minimal425 ResidualRank425 LiftRank425 Cubic425 PolynomialLine425 Module
open Polynomial
open scoped Classical

abbrev K := Binary425.R

theorem degree (v : Bits) : encode v ∈ scaled 1 4 := by
  refine (polynomial (by decide : 0 < 4) _).mpr ⟨poly v,?_,rfl⟩
  have term (a : F) (n : ℕ) (h : n < 4) : (C a * Polynomial.X ^ n).natDegree < 4 :=
    natDegree_mul_le.trans_lt (by simpa using h)
  have plus (f g : F[X]) (hf : f.natDegree < 4) (hg : g.natDegree < 4) :
      (f+g).natDegree < 4 := (natDegree_add_le _ _).trans_lt (max_lt hf hg)
  unfold poly
  exact plus _ _ (plus _ _ (plus _ _ (term (v 0 1) 0 (by decide))
    (term (v 0 0) 1 (by decide))) (term (v 1 1) 2 (by decide))) (term (v 1 0) 3 (by decide))

variable {J : Type} [Fintype J] {a : J → Input} {b : J → Other} {p : J → Z}

def encodeWord : (J → Bits) →ₗ[F] (J → K) where
  toFun w j := encode (w j)
  map_add' u v := by funext j; exact map_add encode (u j) (v j)
  map_smul' c w := by funext j; exact map_smul encode c (w j)

def word (a : J → Input) (b : J → Other) (p : J → Z) (c : CrossRows425.Index) :=
  encodeWord (residual a b p (CrossRank425.columns a b c))

theorem generator (eight : NoEight) (seven : NoSmallThirteen) (six : NoDirectFourteen)
    (form : Formula a b p) (len : Fintype.card J = 32) (clean : Clean a b)
    (line : Line a b p encode) :
    ∃ g : J → K, g ≠ 0 ∧ (∀ i, g i ∈ scaled 1 2) ∧
      ∀ c, ∃ f : F[X], Binary425.ev f • g = word a b p c := by
  let U := Submodule.span F (Set.range (word a b p))
  let T := Submodule.span F (Set.range (residual a b p ∘ CrossRank425.columns a b))
  have inj : Function.Injective (encodeWord (J:=J)) :=
    fun _ _ h => funext fun j => Cubic425.injective (congrFun h j)
  have m : T.map encodeWord = U := by
    unfold T U
    simp only [Submodule.map_span,← Set.range_comp,Function.comp_def,word]
  have d : 3 ≤ finrank F U := by
    rw [← m,← (Submodule.equivMapOfInjective _ inj _).finrank_eq]
    exact (Cubic425.lower eight seven six form len clean line).1
  obtain ⟨c,j,nz⟩ : ∃ c j, word a b p c j ≠ 0 := by
    by_contra! hz
    have bot : U = ⊥ := by
      apply bot_unique
      apply Submodule.span_le.mpr
      rintro _ ⟨c,rfl⟩
      exact Submodule.mem_bot.mpr (funext (hz c))
    rw [bot,finrank_bot] at d
    omega
  let L := K ∙ word a b p c
  have dim : finrank K L = 1 := finrank_span_singleton (fun h => nz (congrFun h j))
  have sub : U ≤ L.restrictScalars F := by
    apply Submodule.span_le.mpr
    rintro _ ⟨r,rfl⟩
    change word a b p r ∈ L
    apply Submodule.mem_span_singleton.mpr
    refine ⟨word a b p r j / word a b p c j,?_⟩
    funext s
    have avail : EqualRows425.Available a b (a s) (b s) :=
      ⟨Pi.single s 1,by intro A B; simp [Pi.single_apply,ite_mul]⟩
    have e : word a b p c s * word a b p r j = word a b p r s * word a b p c j :=
      line _ _ avail j c r
    change word a b p r j / word a b p c j * word a b p c s = word a b p r s
    rw [div_mul_eq_mul_div,div_eq_iff nz]
    exact (mul_comm _ _).trans e
  have deg (w) (hw : w ∈ U) (i : J) : w i ∈ scaled 1 4 := by
    have h : U ≤ (scaled 1 4).comap (LinearMap.proj i) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨r,rfl⟩
      exact Generator425.degree (residual a b p (CrossRank425.columns a b r) i)
    exact h hw
  obtain ⟨g,_,ng,lo,fac⟩ := PolynomialLine425.linear dim sub d deg
  exact ⟨g,ng,lo,fun r => fac _ (Submodule.subset_span (Set.mem_range_self r))⟩

end Generator425
end
