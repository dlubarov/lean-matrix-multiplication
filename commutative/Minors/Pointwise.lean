module

public import Minors.Rectangular
public import Mathlib.Data.ZMod.Basic

@[expose] public section

namespace Minors
open Module Submodule MvPolynomial
noncomputable section

variable {K F σ E : Type} [CommRing K] [Field F]

/-- One layer of products of affine forms, with free affine corrections.
The equality is required only on inputs from K. For K = ZMod 2 this counts
AND gates at multiplicative depth at most one, with XOR and constants free. -/
def HasPointwise (out : E → MvPolynomial σ K) (p : ℕ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι), Nat.card ι ≤ p ∧
    ∃ (f g : ι → MvPolynomial σ K) (a b : ι → K) (c : E → ι → K)
      (l : E → MvPolynomial σ K) (d : E → K),
    (∀ i, f i ∈ Lin K σ) ∧ (∀ i, g i ∈ Lin K σ) ∧ (∀ e, l e ∈ Lin K σ) ∧
    ∀ (e : E) (x : σ → K), eval x (out e) =
      (∑ i, c e i * ((eval x (f i) + a i) * (eval x (g i) + b i))) + eval x (l e) + d e

theorem HasScheme.pointwise {out : E → MvPolynomial σ K} {p : ℕ}
    (h : HasScheme out p) : HasPointwise out p := by
  classical
  obtain ⟨ι,hi,le,f,g,hf,hg,mem⟩ := h
  let := Fintype.ofFinite ι
  choose c hc using fun e => (mem_span_range_iff_exists_fun K).mp (mem e)
  refine ⟨ι,inferInstance,le,f,g,0,0,c,0,0,hf,hg,fun _ => zero_mem _,?_⟩
  intro e x
  rw [← hc e,map_sum]
  simp [Algebra.smul_def]

section
variable {ι : Type} [Fintype ι] (f g : ι → Dual F (σ → F)) (c : ι → F)

private def slice (y : σ → F) : Dual F (σ → F) :=
  ∑ i, c i • (g i y • f i + f i y • g i)

private lemma slice_eval (x y : σ → F) :
    slice f g c y x = ∑ i, c i * quad (f i) (g i) (x,y) := by
  simp only [slice,LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.add_apply,smul_eq_mul,quad]
  apply Finset.sum_congr rfl
  intro i _
  ring

private lemma slice_comm (x y : σ → F) :
    slice f g c x y = slice f g c y x := by
  simp only [slice_eval,quad]
  apply Finset.sum_congr rfl
  intro i _
  ring

end

/-- Only the polar identity is transported. Its values on basis pairs
come from four evaluations over K, even if K has just two elements.
The formal witness is used solely to know that the targets are quadratic. -/
theorem pointwise_realize [Algebra K F] [Fintype σ]
    {out : E → MvPolynomial σ K} {m n : ℕ}
    (formal : HasScheme out m) (h : HasPointwise out n) :
    ∃ (ι : Type) (_ : Fintype ι), Nat.card ι ≤ n ∧
      ∃ (f g : ι → Dual F (σ → F)) (c : E → ι → F),
        ∀ e x y, ∑ i, c e i * quad (f i) (g i) (x,y) =
          diff (fun v => aeval v (out e)) (x,y) := by
  classical
  let input : σ → Dual F (σ → F) := fun i => LinearMap.proj i
  obtain ⟨ι,hi,le,p,q,a,b,c,l,d,hp,hq,hl,eq⟩ := h
  choose f hf using fun i => lift_form input (hp i)
  choose g hg using fun i => lift_form input (hq i)
  choose r hr using fun e => lift_form input (hl e)
  change ∀ i (v : σ → F), aeval v (p i) = f i v at hf
  change ∀ i (v : σ → F), aeval v (q i) = g i v at hg
  change ∀ e (v : σ → F), aeval v (l e) = r e v at hr
  obtain ⟨β,hβ,_,u,v,w,rep⟩ := realize input formal
  change ∀ e (x : σ → F), ∑ i, w e i * (u i x * v i x) = aeval x (out e) at rep
  let φ := algebraMap K F
  have transfer (x : σ → K) (P : MvPolynomial σ K) :
      φ (eval x P) = aeval (φ ∘ x) P := by
    rw [MvPolynomial.map_eval,aeval_eq_eval₂Hom]
    exact (eval₂_eq_eval_map φ (φ ∘ x) P).symm
  refine ⟨ι,hi,le,f,g,fun e i => φ (c e i),?_⟩
  intro e x y
  have pol := polarize_rep u v (w e) _ (rep e)
  -- Equality on pairs of vectors from the base ring.
  have base (s t : σ → K) :
      ∑ i, φ (c e i) * quad (f i) (g i) (φ ∘ s,φ ∘ t) =
        diff (fun z => aeval z (out e)) (φ ∘ s,φ ∘ t) := by
    have val (z : σ → K) : aeval (φ ∘ z) (out e) =
        (∑ i, φ (c e i) * ((f i (φ ∘ z) + φ (a i)) * (g i (φ ∘ z) + φ (b i)))) +
          r e (φ ∘ z) + φ (d e) := by
      rw [← transfer,eq e z]
      simp only [map_add,map_sum,map_mul,transfer,hf,hg,hr]
    have plus : φ ∘ (s + t) = (φ ∘ s) + (φ ∘ t) := by ext; simp
    have zero : φ ∘ (0 : σ → K) = 0 := by ext; simp
    have z : aeval (φ ∘ (0 : σ → K)) (out e) = 0 := by rw [zero,← rep]; simp
    unfold diff
    dsimp only
    rw [← plus,← add_zero (_ - _ - _),← z,val,val,val,val,plus,zero]
    simp only [map_add,map_zero]
    have rearrange (A B C D x y z : F) :
        A + (x + y) + z - (B + x + z) - (C + y + z) + (D + 0 + z) =
        A - B - C + D := by ring
    rw [rearrange,← Finset.sum_sub_distrib,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    unfold quad
    ring
  -- Bilinearity extends equality from basis pairs to all of F.
  rw [← pol,← slice_eval,← slice_eval]
  apply DFunLike.congr_fun
  apply (Pi.basisFun F σ).ext
  intro i
  rw [slice_comm, slice_comm u]
  apply DFunLike.congr_fun
  apply (Pi.basisFun F σ).ext
  intro j
  have single (k : σ) : φ ∘ (Pi.single k (1 : K)) = Pi.single k 1 := by
    ext a
    simp [Pi.single_apply]
  rw [slice_eval,slice_eval,pol,Pi.basisFun_apply,Pi.basisFun_apply,← single,← single]
  exact base _ _

private theorem pointwise_lower [Algebra K F] [Infinite F] [Fintype σ]
    {A : Type} [Fintype A] [Fintype E] {G : Graph A E} (R : Roots G)
    {out : E → MvPolynomial σ K} {m n : ℕ}
    (input : σ → Dual F ((A → F) × (A → F)))
    (ident : ∀ e x y, aeval (fun s => input s (x,y)) (out e) = minor G e (x,y))
    (formal : HasScheme out m) (h : HasPointwise out n) :
    Fintype.card E + (Fintype.card A - Nat.card (Node R)) ≤ n := by
  classical
  obtain ⟨ι,hi,le,f,g,c,rep⟩ := pointwise_realize (F:=F) formal h
  let w := LinearMap.pi input
  have sub (e) (v) : aeval (w v) (out e) = minor G e v := ident e v.1 v.2
  have bound := lower_infinite R (fun i => (f i).comp w) (fun i => (g i).comp w) c
    (by
      intro e x y
      have he := rep e (w x) (w y)
      simp only [diff,← map_add,sub] at he
      exact he)
  rw [Nat.card_eq_fintype_card] at le ⊢
  have aux := Fintype.card_subtype_le (fun i => R.root i = i)
  change Fintype.card (Node R) ≤ Fintype.card A at aux
  omega

theorem pointwise_minors {A : Type} (G : Graph A E) (K : Type) [CommRing K] [Nontrivial K]
    [Fintype A] [Fintype E] (p : ℕ) :
    HasPointwise (graphOutputs G K) p ↔
      Fintype.card E + (Fintype.card A - Nat.card (Component G)) ≤ p := by
  constructor
  · rw [← Nat.card_congr (rootEquiv G)]
    obtain ⟨F,_,_,⟨_⟩⟩ := infinite_field K
    apply pointwise_lower (roots G) (Sum.elim (xCoord F A) (yCoord F A)) _
      ((minors_iff G K _).mpr le_rfl)
    intro e x y
    simp [graphOutputs,minor,xCoord,yCoord]
  · exact fun h => ((minors_iff G K p).mpr h).pointwise

private theorem pointwise_pattern (I J K : Type) [CommRing K] [Nontrivial K]
    [Fintype E] [Fintype I] [Fintype J] (pos : E ↪ I × J)
    (R : Roots (pattern I J pos)) (p : ℕ) :
    HasPointwise (matrixOutputs I J K ∘ pos) p ↔
      Fintype.card E + (Fintype.card (I ⊕ J) - Nat.card (Node R)) ≤ p := by
  constructor
  · obtain ⟨F,_,_,⟨_⟩⟩ := infinite_field K
    apply pointwise_lower R (matrixInput I J F) _ ((selected_iff I J K pos R _).mpr le_rfl)
    intro e x y
    simp [Function.comp,matrixInput,matrixOutputs,xCoord,yCoord,minor,pattern]
    ring
  · exact fun h => ((selected_iff I J K pos R p).mpr h).pointwise

theorem pointwise_selected (I J K : Type) [CommRing K] [Nontrivial K]
    [Fintype E] [Fintype I] [Fintype J] (pos : E ↪ I × J) (p : ℕ) :
    HasPointwise (matrixOutputs I J K ∘ pos) p ↔
      Fintype.card E + (Fintype.card I + Fintype.card J -
        Nat.card (Component (pattern I J pos))) ≤ p := by
  rw [← Nat.card_congr (rootEquiv _),← Fintype.card_sum]
  exact pointwise_pattern I J K pos (roots _) p

/-- Exact pointwise quadratic complexity, in particular over the two-element field. -/
theorem pointwise_matrix (K : Type) [CommRing K] [Nontrivial K]
    (m n p : ℕ) (hm : 0 < m) (hn : 0 < n) :
    HasPointwise (matrixOutputs (Fin m) (Fin n) K) p ↔ m * n + m + n - 1 ≤ p := by
  let : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  let : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  have h := pointwise_pattern (Fin m) (Fin n) K (.refl _) (bipRoots _ _) p
  rw [Fintype.card_prod,Fintype.card_sum,one_root,Fintype.card_fin,Fintype.card_fin] at h
  rw [show m * n + m + n - 1 = m * n + (m + n - 1) by omega]
  exact h

theorem pointwise_arbitrary_inner (K : Type) [CommRing K] [Nontrivial K] (m k n p : ℕ)
    (hm : 0 < m) (hk : 2 ≤ k) (hn : 0 < n)
    (h : HasPointwise (entries (Fin m) (Fin n) k K) p) :
    m * n + (k-1) * n + m - 1 ≤ p := by
  let : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  let : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  cases k with
  | zero => omega
  | succ q =>
    let : NeZero q := ⟨by omega⟩
    let T := (Fin m × Fin n) × Fin (q+1)
    have formal : HasScheme (entries (Fin m) (Fin n) (q+1) K) (Nat.card T) := by
      refine ⟨T,inferInstance,le_rfl,fun i => X (.inl (i.1.1,i.2)),
        fun i => X (.inr (i.2,i.1.2)),fun _ => X_mem _,fun _ => X_mem _,?_⟩
      intro e
      exact Submodule.sum_mem _ fun a _ => subset_span (Set.mem_range_self (e,a))
    obtain ⟨F,_,_,⟨_⟩⟩ := infinite_field K
    obtain ⟨ι,hi,le,f,g,c,rep⟩ := pointwise_realize (F:=F) formal h
    rw [Nat.card_eq_fintype_card] at le
    have bound := Rectangular.lower_infinite f g c (by
      intro e u v
      rw [rep]
      simp [diff,entries,Rectangular.entry])
    simpa using bound.trans le
