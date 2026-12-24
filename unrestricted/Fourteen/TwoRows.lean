module

public import Fourteen.Targets
public import Fourteen.Substitution
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Tactic.Ring

@[expose] public section

/-! Finite-dimensional version of the last gate and substitution
arguments for two rows. Coefficients are two triples. -/

namespace Fourteen.Matrix
open Module Submodule
abbrev V := Fin 3 → F
abbrev C := V × V
abbrev D := F × F × V
abbrev K := C → Bool

def dot (x y : V) := x 0*y 0 + x 1*y 1 + x 2*y 2
def pairing (a b : C) := dot a.1 b.1 + dot a.2 b.2
def restrictK (t : K) (a : C) : K := fun c => t c && pairing c a == 0

def form (c : C) : Wire Input :=
  c.1 0 • entry (0,0) + c.1 1 • entry (0,1) + c.1 2 • entry (0,2) +
  (c.2 0 • entry (1,0) + c.2 1 • entry (1,1) + c.2 2 • entry (1,2))

def Gives (S : Reg Input) (t : K) := ∀ c, t c = true → form c ∈ S

theorem last {S : Reg Input} {n : ℕ} {t : K}
    (run : Run inputs (n+1) S) (give : Gives S t) :
    ∃ a U, Run inputs n U ∧ Gives U (restrictK t a) := by
  cases run with
  | @gate _ U p q h _ _ =>
    by_cases e : p*q ∈ U
    · refine ⟨0,U,h,fun c hc => ?_⟩
      exact (sup_le le_rfl ((span_singleton_le_iff_mem _ _).mpr e) :
        U ⊔ F ∙ (p*q) ≤ U) (give c (Bool.and_eq_true_iff.mp hc).1)
    have ne : U.mkQ (p*q) ≠ 0 := fun he => e ((Quotient.mk_eq_zero U).mp he)
    obtain ⟨f,hf⟩ := Projective.exists_dual_ne_zero F ne
    let g := f.comp U.mkQ
    let a : C := (fun j => g (entry (0,j)), fun j => g (entry (1,j)))
    have val (c : C) : g (form c) = pairing c a := by
      simp only [form,map_add,map_smul,pairing,dot,a,smul_eq_mul]
    refine ⟨a,U,h,fun c hc => ?_⟩
    obtain ⟨i,j⟩ := Bool.and_eq_true_iff.mp hc
    have eq : g (form c) = 0 := (val c).trans (eq_of_beq j)
    rcases split_span (give c i) with z | z
    · exact z
    · have z0 : g (form c + p*q) = 0 := by
        change f (U.mkQ _) = 0
        rw [show U.mkQ (form c + p*q) = 0 from (Quotient.mk_eq_zero U).mpr z,map_zero]
      rw [map_add,eq,zero_add] at z0
      exact (hf z0).elim

theorem base_flat {E : Type} [AddCommGroup E] [Module F E] (d : E →ₗ[F] Input) :
    flatOn inputs d := by
  intro w hw v a
  have z := LinearMap.mem_ker.mp (flat a (d v) hw)
  change w (a+d v) + w a + w (d v) + w 0 = 0 at z
  rw [delta_zero]
  exact (by decide : ∀ i j k l : F, i+j+k+l=0 → i+j=k+l) _ _ _ _ z

/-- Direction data for one inner slot. -/
def vec (z : Input) (i : Fin 2) : D := (z.1 0 i,z.1 1 i,z.2 i)
def eval (c : C) (v : D) : F := v.1 * dot c.1 v.2.2 + v.2.1 * dot c.2 v.2.2
def grad (c : C) (v : D) : D :=
  (dot c.1 v.2.2,dot c.2 v.2.2, fun j => v.1*c.1 j + v.2.1*c.2 j)
def inner (u v : D) := u.1*v.1 + u.2.1*v.2.1 + dot u.2.2 v.2.2

theorem val_form (c : C) (z : Input) :
    form c z = eval c (vec z 0) + eval c (vec z 1) := by
  simp only [form,Pi.add_apply,Pi.smul_apply,smul_eq_mul,entry,eval,vec,dot]
  ring

theorem val_add (c : C) (u v : D) :
    eval c (u+v) = eval c u + eval c v + inner (grad c v) u := by
  simp only [eval,inner,grad,dot,Prod.fst_add,Prod.snd_add,Pi.add_apply]
  ring

theorem inner_add (g u v : D) : inner g (u+v) = inner g u + inner g v := by
  simp only [inner,dot,Prod.fst_add,Prod.snd_add,Pi.add_apply]
  ring

theorem vec_add (z w : Input) (i) : vec (z+w) i = vec z i + vec w i := rfl

theorem form_diff (c : C) (z x : Input) :
    delta (form c) z x = form c z +
      (inner (grad c (vec z 0)) (vec x 0) + inner (grad c (vec z 1)) (vec x 1)) := by
  unfold delta
  simp only [val_form,vec_add,val_add]
  exact (by decide : ∀ a b c d e f : F,
    a+b+c+(d+e+f)+(a+d) = b+e+(c+f)) _ _ _ _ _ _

def unfoldSlots : (Fin 2 → D) →ₗ[F] Input where
  toFun v := (fun j i => if j=0 then (v i).1 else if j=1 then (v i).2.1 else 0,
    fun i => (v i).2.2)
  map_add' _ _ := by
    apply Prod.ext
    · funext j i; by_cases a : j=0 <;> by_cases b : j=1 <;> simp [a,b]
    · rfl
  map_smul' _ _ := by
    apply Prod.ext
    · funext j i; by_cases a : j=0 <;> by_cases b : j=1 <;> simp [a,b]
    · rfl

theorem slots (v : Fin 2 → D) (i) : vec (unfoldSlots v) i = v i := by
  simp [unfoldSlots,vec]

end Fourteen.Matrix
