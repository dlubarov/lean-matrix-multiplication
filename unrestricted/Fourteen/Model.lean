module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.Algebra.Field.ZMod

@[expose] public section

/-! Unrestricted XOR--AND circuits, evaluated as functions on the input space. -/
namespace Fourteen
open Submodule Module
abbrev F := ZMod 2
abbrev Wire (X : Type) := X → F
abbrev Reg (X : Type) := Submodule F (Wire X)

variable {X Y : Type}

/-- B lists all free functions. Each new multiplication may use any old wires. -/
inductive Run (B : Reg X) : ℕ → Reg X → Prop
  | start : Run B 0 B
  | gate {n : ℕ} {S : Reg X} {u v : Wire X} :
      Run B n S → u ∈ S → v ∈ S → Run B (n+1) (S ⊔ F ∙ (u*v))

def Can (B : Reg X) (n : ℕ) (T : Reg X) : Prop :=
  ∃ d ≤ n, ∃ S, Run B d S ∧ T ≤ S

variable {B S T : Reg X} {n : ℕ}

theorem Run.base (h : Run B n S) : B ≤ S := by
  induction h with
  | start => exact le_rfl
  | gate _ _ _ ih => exact ih.trans le_sup_left

theorem Can.mono (h : Can B n T) {m : ℕ} (e : n ≤ m) : Can B m T := by
  obtain ⟨d,hd,S,hs,ht⟩ := h
  exact ⟨d,hd.trans e,S,hs,ht⟩

/-- Free operations plus a finite list of products of free functions. -/
theorem layer {I : Type} [Fintype I] (l r : I → Wire X)
    (hl : ∀ i, l i ∈ B) (hr : ∀ i, r i ∈ B)
    (hout : ∀ U : Reg X, B ≤ U → (∀ i, l i * r i ∈ U) → T ≤ U) :
    Can B (Fintype.card I) T := by
  classical
  have build (s : Finset I) :
      ∃ U, Run B s.card U ∧ ∀ i ∈ s, l i * r i ∈ U := by
    induction s using Finset.induction_on with
    | empty => exact ⟨B,Run.start,by simp⟩
    | @insert i s hi ih =>
      obtain ⟨U,hU,hmem⟩ := ih
      rw [Finset.card_insert_of_notMem hi]
      refine ⟨_,hU.gate (hU.base (hl i)) (hU.base (hr i)),?_⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl | h
      · exact mem_sup_right (mem_span_singleton_self _)
      · exact mem_sup_left (hmem j h)
  obtain ⟨U,hU,hmem⟩ := build Finset.univ
  exact ⟨_,le_rfl,U,hU,hout U hU.base fun i => hmem i (Finset.mem_univ _)⟩

/-- Pullback to a restriction of the input variables. -/
def restrictW (f : Y → X) : Wire X →ₗ[F] Wire Y where
  toFun p := p ∘ f
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem Run.image (h : Run B n S) (f : Y → X) :
    Run (B.map (restrictW f)) n (S.map (restrictW f)) := by
  induction h with
  | start => exact .start
  | @gate n U u v _ hu hv ih =>
    rw [Submodule.map_sup, Submodule.map_span,Set.image_singleton]
    exact ih.gate (mem_map_of_mem hu) (mem_map_of_mem hv)

section
variable [Finite X]

theorem Run.dimension (h : Run B n S) : finrank F S ≤ finrank F B + n := by
  induction h with
  | start => simp
  | @gate n U u v _ _ _ ih =>
    by_cases e : u*v = 0
    · rw [e,span_singleton_eq_bot.mpr rfl,sup_bot_eq]
      omega
    · have h := finrank_add_le_finrank_add_finrank U (F ∙ (u*v))
      rw [finrank_span_singleton e] at h
      omega

/-- Deleting all redundant gates computes the exact same space. -/
theorem Run.compress (h : Run B n S) :
    ∃ k, Run B k S ∧ finrank F S = finrank F B + k := by
  induction h with
  | start => exact ⟨0,.start,rfl⟩
  | @gate n U u v _ hu hv ih =>
    obtain ⟨k,hk,dim⟩ := ih
    let V := U ⊔ F ∙ (u*v)
    by_cases e : U = V
    · exact ⟨k,by change Run B k V; rw [← e]; exact hk,by change finrank F V = _; rw [← e,dim]⟩
    have step := hk.gate hu hv
    have upper := step.dimension
    have lower : ¬finrank F V ≤ finrank F U :=
      fun le => e (eq_of_le_of_finrank_le le_sup_left le)
    exact ⟨k+1,step,by change finrank F V = _; change finrank F V ≤ _ at upper; omega⟩

end

/-- Every lost dimension saves a gate, including dependencies on affine functions. -/
theorem Run.restrict (h : Run B n S) (f : Y → X) [Finite Y]
    (t : Reg Y) (ht : t ≤ S.map (restrictW f)) (m : ℕ)
    (hd : finrank F (S.map (restrictW f)) ≤ finrank F (B.map (restrictW f)) + m) :
    Can (B.map (restrictW f)) m t := by
  obtain ⟨k,hk,e⟩ := (h.image f).compress
  exact ⟨k,by omega,_,hk,ht⟩

end Fourteen
