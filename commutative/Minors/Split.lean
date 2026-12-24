module

public import Minors.Factor

@[expose] public section

namespace Minors
open Module Submodule
noncomputable section
variable {F V ι : Type} [Field F] [AddCommGroup V] [Module F V]
  [FiniteDimensional F V]

def quad (a b : Dual F V) (x : V × V) := a x.1 * b x.2 + b x.1 * a x.2

def fs (a b : ι → Dual F V) (s : Finset ι) : Submodule F (Dual F V) :=
  span F ((a '' ↑s) ∪ (b '' ↑s))
def qs (a b : ι → Dual F V) (s : Finset ι) : Submodule F (V × V → F) :=
  span F ((fun i => quad (a i) (b i)) '' ↑s)

omit [FiniteDimensional F V] in
lemma ann_fs (a b : ι → Dual F V) (s : Finset ι) (w : V) :
    w ∈ (fs a b s).dualCoannihilator ↔ ∀ i ∈ s, a i w = 0 ∧ b i w = 0 := by
  rw [Submodule.mem_dualCoannihilator]
  constructor
  · intro h i hi
    exact ⟨h _ (subset_span (.inl ⟨i,hi,rfl⟩)), h _ (subset_span (.inr ⟨i,hi,rfl⟩))⟩
  · intro h f hf
    induction hf using Submodule.span_induction with
    | mem x hx =>
      rcases hx with ⟨i,hi,rfl⟩ | ⟨i,hi,rfl⟩
      · exact (h i hi).1
      · exact (h i hi).2
    | zero => simp
    | add _ _ _ _ h₁ h₂ => simp [h₁,h₂]
    | smul _ _ _ h₁ => simp [h₁]

omit [FiniteDimensional F V] in
lemma fixed (a b : ι → Dual F V) (s : Finset ι) {Q : V × V → F} (hQ : Q ∈ qs a b s)
    (x w : V) (hw : w ∈ (fs a b s).dualCoannihilator) : Q (w,x) = 0 := by
  induction hQ using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨i,hi,rfl⟩ := hf
    obtain ⟨ha,hb⟩ := (ann_fs a b s w).mp hw i hi
    simp [quad,ha,hb]
  | zero => rfl
  | add _ _ _ _ h₁ h₂ => simp [h₁,h₂]
  | smul _ _ _ h₁ => simp [h₁]

lemma product_in (a b : ι → Dual F V) (s : Finset ι)
    (u v : Dual F V) (h : quad u v ∈ qs a b s) (nz : quad u v ≠ 0) :
    u ∈ fs a b s ∧ v ∈ fs a b s := by
  let E := fs a b s
  let H := E ⊔ span F {u,v}
  let M : V →ₗ[F] Pair F Unit :=
    (LinearMap.pi fun _ => u).prod (LinearMap.pi fun _ => v)
  have eq (x y) : polar (M x) (M y) = quad u v (x,y) := by simp [M,polar,quad]
  have hdim : finrank F H < finrank F E + Fintype.card Unit := by
    apply growth E H M
    · intro x w hw
      rw [eq]; exact fixed a b s h x w hw
    · by_contra! he
      exact nz (funext fun x => (eq x.1 x.2).symm.trans (he x.1 x.2))
    · rintro w ⟨hw,hm⟩
      have hu : u w = 0 := congrFun (congrArg Prod.fst (LinearMap.mem_ker.mp hm)) ()
      have hv : v w = 0 := congrFun (congrArg Prod.snd (LinearMap.mem_ker.mp hm)) ()
      rw [mem_dualCoannihilator]
      intro f hf
      obtain ⟨f₁,h₁,f₂,h₂,rfl⟩ := Submodule.mem_sup.mp hf
      rw [LinearMap.add_apply, (mem_dualCoannihilator w).mp hw f₁ h₁, zero_add]
      clear hf
      induction h₂ using Submodule.span_induction with
      | mem a ha => simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha; rcases ha with rfl|rfl <;> assumption
      | zero => simp
      | add _ _ _ _ h₁ h₂ => simp [h₁,h₂]
      | smul _ _ _ h₁ => simp [h₁]
  have he : E = H := by
    by_contra hn
    have := Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne (show E ≤ H from le_sup_left) hn)
    simp only [Fintype.card_unit] at hdim
    omega
  change u ∈ E ∧ v ∈ E
  rw [he]
  exact ⟨(show span F {u,v} ≤ H from le_sup_right) (subset_span (by simp)),
    (show span F {u,v} ≤ H from le_sup_right) (subset_span (by simp))⟩

lemma add_factors [DecidableEq ι] (a b : ι → Dual F V) (s t : Finset ι)
    (u v : Dual F V) (Q : V × V → F) (nz : Q ≠ 0) (hq : Q ∈ qs a b s)
    (c : t → F) (hc : ∀ i, c i ≠ 0)
    (eq : Q + ∑ i : t, c i • quad (a i) (b i) = quad u v) :
    finrank F (fs a b (s ∪ t)) ≤ finrank F (fs a b s) + t.card := by
  let f : Option t → Dual F V := fun i => Option.elim i u fun j => (-c j) • a j
  let g : Option t → Dual F V := fun i => Option.elim i v fun j => b j
  let M := (LinearMap.pi f).prod (LinearMap.pi g)
  have he (x y) : polar (M x) (M y) = Q (x,y) := by
    have h := congrFun eq (x,y)
    simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, quad] at h
    simp [polar,M,f,g,Fintype.sum_option,← h]
    rw [add_assoc,← Finset.sum_add_distrib]
    have zero : ∀ i : t, c i * (a i x * b i y + b i x * a i y) +
        (-(c i * a i x * b i y) + -(b i x * (c i * a i y))) = 0 := by intro i; ring
    simp only [zero,Finset.sum_const_zero,add_zero]
  suffices finrank F (fs a b (s ∪ t)) < finrank F (fs a b s) + Fintype.card (Option t) by
    simp only [Fintype.card_option, Fintype.card_coe] at this; omega
  apply growth _ _ M
  · intro x w hw; rw [he]; exact fixed a b s hq x w hw
  · by_contra! h; exact nz (funext fun x => (he x.1 x.2).symm.trans (h x.1 x.2))
  · rintro w ⟨hw,hm⟩
    rw [ann_fs]
    intro i hi
    rcases Finset.mem_union.mp hi with h|h
    · exact (ann_fs a b s w).mp hw i h
    · let j : t := ⟨i,h⟩
      have h₁ : (-c j) * a i w = 0 :=
        congrFun (congrArg Prod.fst (LinearMap.mem_ker.mp hm)) (some j)
      exact ⟨(mul_eq_zero.mp h₁).resolve_left (neg_ne_zero.mpr (hc j)),
        congrFun (congrArg Prod.snd (LinearMap.mem_ker.mp hm)) (some j)⟩
