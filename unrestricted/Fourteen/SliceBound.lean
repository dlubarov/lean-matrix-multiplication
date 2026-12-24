module
public import Fourteen.Spectrum
public import Fourteen.Block
@[expose] public section

namespace Fourteen.Matrix
open Submodule Module
variable {X : Type} [AddCommGroup X]

/-- Allow coordinates on a slice to be affinely parameterized, even with redundancy. -/
def Param (f : X → Input) : Prop := inputs.map (restrictW f) ≤ affine X

/-- Enlarge the free functions to all affine functions of the parameters. -/
def required (f : X → Input) := affine X ⊔ outputs.map (restrictW f)

variable {f : X → Input}
theorem Param.quad (p : Param f) : required f ≤ quadratic X := by
  apply sup_le affine_quad
  apply map_le_iff_le_comap.mpr
  apply span_le.mpr
  rintro _ ⟨⟨i,j⟩,rfl⟩
  have hx (v : Vertex) : restrictW f (x v) ∈ affine X := p (mem_map_of_mem (x_mem v))
  have hy (v : Vertex) : restrictW f (y v) ∈ affine X := p (mem_map_of_mem (y_mem v))
  exact (quadratic X).add_mem (affine_product (hx (.inl i)) (hy (.inr j)))
    (affine_product (hy (.inl i)) (hx (.inr j)))

theorem Param.promote (p : Param f) {n : ℕ}
    (h : Can (inputs.map (restrictW f)) n (target.map (restrictW f))) :
    Can (affine X) n (required f) := by
  obtain ⟨k,hk,S,r,t⟩ := h
  obtain ⟨S',r',le⟩ := r.moreFree p
  exact ⟨k,hk,S',r',sup_le r'.base ((map_mono (show outputs ≤ target from le_sup_right)).trans
    (t.trans le))⟩

variable [Module F X] [Fintype X]
/-- For a restriction of the actual nine entries, the span test suffices to
refute an arbitrary circuit with only one gate above the output dimension. -/
theorem Param.reject (p : Param f) {n : ℕ} {P : Reg X}
    (hb : affine X ≤ P) (hp : P < required f)
    (covers : ∀ w ∈ required f, ordinary w → w ∈ P)
    (bad : ∀ a ∈ P, ∀ b ∈ P, a*b ∉ required f → ∃ R : Reg X,
      P ≤ R ∧ R < required f ∧ ∀ q ∈ required f, q ∉ P → Match q a b → q ∈ R)
    (budget : finrank F (affine X) + n ≤ finrank F (required f) + 1) :
    ¬Can (inputs.map (restrictW f)) n (target.map (restrictW f)) :=
  fun h => quadratic_obstruction hb hp.le p.quad hp.ne covers (by
    intro a ha b hb' out
    obtain ⟨R,r,s,t⟩ := bad a ha b hb' out
    exact ⟨R,r,s,fun q hq hn e => t q hq hn (e.matches p.quad hp.le covers ha hb' hq hn)⟩)
    budget (p.promote h)

omit [Fintype X] in
theorem linear_param (a : X →ₗ[F] Input) (b : Input) : Param (fun z => a z + b) := by
  rintro w hw
  rcases mem_map.mp hw with ⟨v,hv,rfl⟩
  intro u z
  change v (a (z+u)+b) + v (a z+b) = v (a (0+u)+b) + v (a 0+b)
  rw [zero_add,map_zero,zero_add,map_add,add_right_comm (a z),add_comm (a u)]
  have k := base_flat (LinearMap.id : Input →ₗ[F] Input) v hv (a u)
  exact (k (a z+b)).trans (k b).symm
end Fourteen.Matrix
