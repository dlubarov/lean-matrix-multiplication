module

public import Minors.Graph
public import Mathlib.FieldTheory.RatFunc.Basic
public import Mathlib.Algebra.MvPolynomial.Eval

@[expose] public section

namespace Minors
open Module Submodule MvPolynomial
noncomputable section

variable {K F σ A E : Type} [CommRing K] [Field F]

/-- Homogeneous linear polynomials in the input variables. -/
def Lin (K σ : Type) [CommRing K] : Submodule K (MvPolynomial σ K) :=
  span K (Set.range X)

/-- A product scheme with prescribed spaces for the two factors. -/
def SchemeFrom (U V : Submodule K (MvPolynomial σ K))
    (out : E → MvPolynomial σ K) (n : ℕ) : Prop :=
  ∃ (ι : Type) (_ : Finite ι), Nat.card ι ≤ n ∧
    ∃ f g : ι → MvPolynomial σ K, (∀ i, f i ∈ U) ∧
      (∀ i, g i ∈ V) ∧ ∀ e, out e ∈ span K (Set.range fun i => f i * g i)

/-- At most n products, with arbitrary mixing of the inputs in either
factor. Equality is formal, including over finite fields. -/
def HasScheme (out : E → MvPolynomial σ K) (n : ℕ) : Prop :=
  SchemeFrom (Lin K σ) (Lin K σ) out n

lemma SchemeFrom.mixed {U V : Submodule K (MvPolynomial σ K)}
    {out : E → MvPolynomial σ K} {n : ℕ} (h : SchemeFrom U V out n)
    (hu : U ≤ Lin K σ) (hv : V ≤ Lin K σ) : HasScheme out n := by
  obtain ⟨ι,hi,le,f,g,hf,hg,mem⟩ := h
  exact ⟨ι,hi,le,f,g,fun i => hu (hf i),fun i => hv (hg i),mem⟩

lemma X_mem (i : σ) : X i ∈ Lin K σ := subset_span (Set.mem_range_self i)

lemma lift_form [Algebra K F] {V : Type} [AddCommGroup V] [Module F V]
    (input : σ → Dual F V) {p : MvPolynomial σ K} (hp : p ∈ Lin K σ) :
    ∃ f : Dual F V, ∀ v, aeval (fun s => input s v) p = f v := by
  unfold Lin at hp
  induction hp using span_induction with
  | mem p h =>
    obtain ⟨s,rfl⟩ := h
    exact ⟨input s, fun v => aeval_X _ _⟩
  | zero => exact ⟨0,by simp⟩
  | add p q _ _ ih₁ ih₂ =>
    obtain ⟨f,hf⟩ := ih₁
    obtain ⟨g,hg⟩ := ih₂
    exact ⟨f + g, by simp [hf,hg]⟩
  | smul a p _ ih =>
    obtain ⟨f,hf⟩ := ih
    exact ⟨algebraMap K F a • f, by simp [hf,Algebra.smul_def]⟩

/-- Transport a polynomial scheme to a functional identity on any
linear substitution over a field receiving the coefficients. -/
theorem realize [Algebra K F] {V : Type} [AddCommGroup V] [Module F V]
    (input : σ → Dual F V) {out : E → MvPolynomial σ K} {n : ℕ}
    (h : HasScheme out n) :
    ∃ (ι : Type) (_ : Fintype ι), Nat.card ι ≤ n ∧
      ∃ (f g : ι → Dual F V) (c : E → ι → F),
        ∀ e v, ∑ i, c e i * (f i v * g i v) = aeval (fun s => input s v) (out e) := by
  classical
  obtain ⟨ι,hi,le,p,q,hp,hq,mem⟩ := h
  let := Fintype.ofFinite ι
  choose f hf using fun i => lift_form input (hp i)
  choose g hg using fun i => lift_form input (hq i)
  choose c hc using fun e => (mem_span_range_iff_exists_fun K).mp (mem e)
  refine ⟨ι,inferInstance,le,f,g,fun e i => algebraMap K F (c e i),?_⟩
  intro e v
  rw [← hc e,map_sum]
  simp only [map_smul,map_mul,hf,hg]
  simp only [Algebra.smul_def]

lemma polarize_rep {ι V : Type} [Fintype ι] [AddCommGroup V] [Module F V]
    (f g : ι → Dual F V) (c : ι → F) (p : V → F)
    (rep : ∀ v, ∑ i, c i * (f i v * g i v) = p v) (x y : V) :
    ∑ i, c i * quad (f i) (g i) (x,y) = diff p (x,y) := by
  simp only [diff,← rep,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [quad,map_add]
  ring

theorem lower [Algebra K F] [Infinite F] [Fintype A] [Fintype E]
    {G : Graph A E} (R : Roots G) {out : E → MvPolynomial σ K} {n : ℕ}
    (input : σ → Dual F ((A → F) × (A → F)))
    (ident : ∀ e x y, aeval (fun s => input s (x,y)) (out e) = minor G e (x,y))
    (h : HasScheme out n) :
    Fintype.card E + (Fintype.card A - Nat.card (Node R)) ≤ n := by
  classical
  obtain ⟨ι,hi,le,f,g,c,rep⟩ := realize input h
  have bound := lower_infinite R f g c (fun e => polarize_rep f g (c e) (minor G e)
    (fun v => (rep e v).trans (ident e v.1 v.2)))
  rw [Nat.card_eq_fintype_card] at le ⊢
  have aux := Fintype.card_subtype_le (fun i => R.root i = i)
  change Fintype.card (Node R) ≤ Fintype.card A at aux
  omega

/-- Reduce modulo a maximal ideal, then adjoin an indeterminate.
A formal scheme can be evaluated over this infinite field. -/
lemma infinite_field (K : Type) [CommRing K] [Nontrivial K] :
    ∃ (F : Type) (_ : Field F) (_ : Infinite F), Nonempty (Algebra K F) := by
  obtain ⟨I,hI⟩ := Ideal.exists_maximal K
  let := Ideal.Quotient.field I
  let k := K ⧸ I
  exact ⟨RatFunc k, inferInstance,
    Infinite.of_injective _ (RatFunc.algebraMap_injective k),
    ⟨((algebraMap k (RatFunc k)).comp (Ideal.Quotient.mk I)).toAlgebra⟩⟩

theorem upper [Fintype A] [Fintype E] {G : Graph A E} (R : Roots G)
    {U V : Submodule K (MvPolynomial σ K)} {out : E → MvPolynomial σ K} {n : ℕ} (x y : A → MvPolynomial σ K)
    (hx : ∀ i, x i ∈ U) (hy : ∀ i, y i ∈ V)
    (ident : ∀ e, out e = x (G.src e) * y (G.dst e) - x (G.dst e) * y (G.src e))
    (le : Fintype.card E + (Fintype.card A - Nat.card (Node R)) ≤ n) :
    SchemeFrom U V out n := by
  classical
  let f : E ⊕ Other R → MvPolynomial σ K :=
    Sum.elim (fun e => x (G.src e) - x (G.dst e)) (fun i => x i.val)
  let g : E ⊕ Other R → MvPolynomial σ K :=
    Sum.elim (fun e => y (G.src e) + y (G.dst e) - y (R.root (G.src e)))
      (fun i => y i.val - y (R.root i.val))
  refine ⟨E ⊕ Other R,inferInstance,?_,f,g,?_,?_,?_⟩
  · rw [Nat.card_eq_fintype_card,Fintype.card_sum]
    rw [Nat.card_eq_fintype_card] at le
    simpa only [Other,Node,Fintype.card_subtype_compl] using le
  · rintro (e|i)
    · exact U.sub_mem (hx _) (hx _)
    · exact hx _
  · rintro (e|i)
    · exact V.sub_mem (V.add_mem (hy _) (hy _)) (hy _)
    · exact V.sub_mem (hy _) (hy _)
  · let S := span K (Set.range fun i => f i * g i)
    have gen (i) : f i * g i ∈ S := subset_span (Set.mem_range_self i)
    have aux (i : A) : x i * (y i - y (R.root i)) ∈ S := by
      by_cases h : R.root i = i
      · rw [h,sub_self,mul_zero]
        exact S.zero_mem
      · exact gen (.inr ⟨i,h⟩)
    intro e
    have eq : out e = f (.inl e) * g (.inl e) -
        x (G.src e) * (y (G.src e) - y (R.root (G.src e))) +
        x (G.dst e) * (y (G.dst e) - y (R.root (G.dst e))) := by
      simp only [ident,f,g,Sum.elim_inl,R.edge]
      ring
    rw [eq]
    exact S.add_mem (S.sub_mem (gen _) (aux _)) (aux _)
