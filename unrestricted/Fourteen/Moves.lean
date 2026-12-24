module
public import Fourteen.Deletion
public import Fourteen.Products
@[expose] public section

/-! A row operation, or exchange of the two factors with transposition,
pulls back an unrestricted circuit computing all entries to another one. -/
namespace Fourteen.Matrix
open Submodule Module

def Possible (S : Reg Input) : Prop :=
  ∃ k ≤ 13, Run inputs k S ∧ target ≤ S

structure Move (f : Input → Input) : Prop where
  rev : Function.Involutive f
  base : ∀ w ∈ inputs, restrictW f w ∈ inputs
  out : ∀ e, restrictW f (entry e) ∈ target

variable {f : Input → Input} {S : Reg Input}
theorem Move.back (h : Move f) (w : Wire Input) : restrictW f (restrictW f w) = w :=
  funext fun z => congrArg w (h.rev z)

theorem Move.eq (h : Move f) {U : Reg Input}
    (hs : ∀ w ∈ U, restrictW f w ∈ U) : U.map (restrictW f) = U :=
  le_antisymm (map_le_iff_le_comap.mpr (fun w hw => hs w hw))
    (fun w hw => mem_map.mpr ⟨_,hs w hw,h.back w⟩)

theorem Move.target (h : Move f) : target.map (restrictW f) = target := by
  apply h.eq
  apply (show Matrix.target ≤ Matrix.target.comap (restrictW f) → _ from fun e w hw => e hw)
  apply sup_le
  · exact fun w hw => mem_sup_left (h.base _ hw)
  · apply span_le.mpr
    rintro w ⟨i,rfl⟩
    exact h.out i

theorem Possible.move (h : Possible S) (m : Move f) : Possible (S.map (restrictW f)) := by
  obtain ⟨k,hk,r,t⟩ := h
  have ri := r.image f
  rw [m.eq m.base] at ri
  exact ⟨k,hk,ri,m.target ▸ map_mono (f := restrictW f) t⟩

def swap (z : Input) : Input := (fun i t => z.2 t i, fun t j => z.1 j t)
theorem swap_move : Move swap := by
  refine ⟨fun _ => rfl,?_,?_⟩
  · apply (show inputs ≤ inputs.comap (restrictW swap) → _ from fun e w hw => e hw)
    apply span_le.mpr
    rintro w (rfl|⟨i|i,rfl⟩|⟨i|i,rfl⟩)
    · exact subset_span (Set.mem_insert _ _)
    · exact y_mem (.inr i)
    · exact y_mem (.inl i)
    · exact x_mem (.inr i)
    · exact x_mem (.inl i)
  · intro e
    have v : restrictW swap (entry e) = entry (e.2,e.1) := by
      funext z
      simp [entry,restrictW,swap,mul_comm]
    rw [v]
    exact mem_sup_right (subset_span ⟨_,rfl⟩)

def rows (a : Fin 3 → V) (v : V) : V := fun i => dot (a i) v
def change (a : Fin 3 → V) (z : Input) : Input :=
  (fun i t => rows a (fun j => z.1 j t) i, z.2)
def mix (r : V) (w : Fin 3 → Wire Input) :=
  r 0 • w 0 + r 1 • w 1 + r 2 • w 2

theorem mix_mem {U : Reg Input} {w : Fin 3 → Wire Input}
    (h : ∀ j, w j ∈ U) (r : V) : mix r w ∈ U :=
  U.add_mem (U.add_mem (U.smul_mem _ (h 0)) (U.smul_mem _ (h 1))) (U.smul_mem _ (h 2))

theorem change_move (a : Fin 3 → V) (inv : Function.Involutive (rows a)) : Move (change a) := by
  refine ⟨?_,?_,?_⟩
  · intro z
    apply Prod.ext
    · funext i t
      exact congrFun (inv (fun j => z.1 j t)) i
    · rfl
  · apply (show inputs ≤ inputs.comap (restrictW (change a)) → _ from fun e w hw => e hw)
    apply span_le.mpr
    rintro w (rfl|⟨i|i,rfl⟩|⟨i|i,rfl⟩)
    · exact subset_span (Set.mem_insert _ _)
    · exact mix_mem (fun j => x_mem (.inl j)) (a i)
    · exact x_mem (.inr i)
    · exact mix_mem (fun j => y_mem (.inl j)) (a i)
    · exact y_mem (.inr i)
  · rintro ⟨i,j⟩
    have v : restrictW (change a) (entry (i,j)) = mix (a i) (fun h => entry (h,j)) := by
      funext z
      simp only [restrictW,entry,change,rows,mix,dot,Pi.add_apply,Pi.smul_apply,
        smul_eq_mul,LinearMap.coe_mk,AddHom.coe_mk,Function.comp_apply]
      ring
    rw [v]
    exact mem_sup_right (mix_mem (U := outputs) (w := fun l => entry (l,j)) (fun l => subset_span ⟨(l,j),rfl⟩) (a i))

end Fourteen.Matrix
