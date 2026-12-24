module

public import Fourteen.TwoRows
public import Mathlib.Tactic.FinCases

@[expose] public section

namespace Fourteen.Matrix
open Module Submodule

variable {E : Type} [AddCommGroup E] [Module F E] [Fintype E]

def duplicate (d : E →ₗ[F] D) : (Fin 2 → E) →ₗ[F] Input :=
  unfoldSlots.comp (LinearMap.pi fun i => d.comp (LinearMap.proj i))

omit [Fintype E] in
theorem slot_dup (d : E →ₗ[F] D) (v : Fin 2 → E) (i) :
    vec (duplicate d v) i = d (v i) := slots _ _

def freeOf (d : E →ₗ[F] D) (c : C) : Prop :=
  ∀ v, grad c (d v) = 0 ∧ eval c (d v) = 0
def pays (t : K) (d : E →ₗ[F] D) : Prop :=
  ∀ v, v ≠ 0 → ∃ c, t c = true ∧ grad c (d v) ≠ 0 ∧
    ∀ a b, inner (grad c (d a)) (d b) = 0

instance [DecidableEq E] (t : K) (d : E →ₗ[F] D) : Decidable (pays t d) := by
  unfold pays
  infer_instance
instance (d : E →ₗ[F] D) (c : C) : Decidable (freeOf d c) := by
  unfold freeOf
  infer_instance

def rests (t : K) (d : E →ₗ[F] D) : K := fun c => t c && decide (freeOf d c)
def family (t : K) := Submodule.span F {w | ∃ c, t c = true ∧ form c = w}

theorem gives_iff {S : Reg Input} {t : K} : Gives S t ↔ family t ≤ S := by
  constructor
  · intro h
    apply span_le.mpr
    rintro w ⟨c,e,rfl⟩
    exact h c e
  · intro h c e
    exact h (subset_span ⟨c,e,rfl⟩)

theorem nondegenerate : ∀ u : D, u ≠ 0 → ∃ v, inner u v ≠ 0 := by
  rintro ⟨a,b,c⟩ h
  by_contra! bad
  have f := bad (1,0,0)
  have g := bad (0,1,0)
  have k : c = 0 := by
    funext i
    have t := bad (0,0,fun j => if j=i then 1 else 0)
    fin_cases i <;> simpa [inner,dot] using t
  apply h
  simp [inner,dot] at f g
  simp [f,g,k]

omit [Fintype E] in
theorem see {c : C} {v : Input} (i : Fin 2) (hg : grad c (vec v i) ≠ 0) :
    ¬ConstDiff (form c) v := by
  obtain ⟨u,hu⟩ := nondegenerate _ hg
  intro eq
  have hit := eq (unfoldSlots fun j => if j=i then u else 0)
  rw [form_diff,form_diff,slots,slots] at hit
  have hz (g : D) : inner g 0 = 0 := by simp [inner,dot]
  have v0 (j) : vec 0 j = 0 := rfl
  fin_cases i <;> simp [v0,hz] at hit <;> exact hu hit

omit [Fintype E] in
theorem separates {S : Reg Input} {t : K} {d : E →ₗ[F] D}
    (g : Gives S t) (p : pays t d) : Separated S (duplicate d) := by
  intro v hv
  obtain ⟨i,hi⟩ : ∃ i, v i ≠ 0 := by
    by_contra! e
    exact hv (funext e)
  obtain ⟨c,hc,ne,orth⟩ := p _ hi
  refine ⟨_,g c hc,see i (by rwa [slot_dup]),?_⟩
  intro w x
  simp only [form_diff,vec_add,slot_dup,inner_add,orth,add_zero]

theorem fixed {t : K} {d : E →ₗ[F] D} :
    ∀ w ∈ family (rests t d), preserve w (duplicate d) := by
  intro w hw
  induction hw using Submodule.span_induction with
  | mem w e =>
    obtain ⟨c,hc,rfl⟩ := e
    have h := of_decide_eq_true (Bool.and_eq_true_iff.mp hc).2
    intro v z
    have z0 (x : D) : inner 0 x = 0 := by simp [inner,dot]
    simp only [val_form,vec_add,slot_dup,val_add,(h _).1,(h _).2,z0,add_zero]
  | zero => exact fun _ _ => rfl
  | add x y _ _ hx hy => exact fun v z => congrArg₂ (· + ·) (hx v z) (hy v z)
  | smul a x _ hx => exact fun v z => congrArg (a • ·) (hx v z)

theorem pay {n : ℕ} {S : Reg Input} {t : K} {d : E →ₗ[F] D}
    (r : Run inputs n S) (g : Gives S t) (p : pays t d) :
    ∃ k U, k + 2*finrank F E ≤ n ∧ Run inputs k U ∧ Gives U (rests t d) := by
  have sub : family (rests t d) ≤ S :=
    gives_iff.mp fun c e => g c (Bool.and_eq_true_iff.mp e).1
  obtain ⟨j,hle,k,hk,U,run,out⟩ :=
    r.eliminate (base_flat _) (separates g p) sub fixed
  have h : finrank F (Fin 2 → E) = 2*finrank F E := by
    rw [finrank_pi_fintype]; simp
  rw [h] at hle
  exact ⟨k,U,by omega,run,gives_iff.mpr out⟩

end Fourteen.Matrix
