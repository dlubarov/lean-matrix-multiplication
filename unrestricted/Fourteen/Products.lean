module
public import Fourteen.Targets
@[expose] public section

/-! An affine product in the full target space has to be affine.
Look at the four variables of any one matrix entry. A product satisfies
the Pluecker relation on the six polar coefficients. A target has
only two possible nonzero coefficients and those must agree. -/
namespace Fourteen.Matrix
open Submodule

def linearPart (w : Wire Input) (x : Input) := w x + w 0
def det (a b c d : F) := a*d+b*c

theorem polar_product {u v : Wire Input} (hu : u ∈ inputs) (hv : v ∈ inputs) (a b : Input) :
    polar a b (u*v) = det (linearPart u a) (linearPart v a) (linearPart u b) (linearPart v b) := by
  have val {w : Wire Input} (h : w ∈ inputs) : w (a+b) = w a + w b + w 0 :=
    (by decide : ∀ x y z t : F, x+y+z+t=0 → x=y+z+t) _ _ _ _
      (LinearMap.mem_ker.mp (flat a b h))
  change u (a+b)*v (a+b)+u a*v a+u b*v b+u 0*v 0 = _
  rw [val hu,val hv]
  exact (by decide : ∀ x y z r s t : F,
    (x+y+z)*(r+s+t)+x*r+y*s+z*t = det (x+z) (r+t) (y+z) (s+t)) _ _ _ _ _ _

def shape (e : Edge) (w : Wire Input) :=
  polar (unitA e 0) (unitB e 0) w = polar (unitA e 1) (unitB e 1) w ∧
  polar (unitA e 0) (unitA e 1) w = 0 ∧ polar (unitB e 0) (unitB e 1) w = 0 ∧
  polar (unitA e 0) (unitB e 1) w = 0 ∧ polar (unitB e 0) (unitA e 1) w = 0

theorem shape_target (e : Edge) {w : Wire Input} (hw : w ∈ target) : shape e w := by
  have add {p q} (hp : shape e p) (hq : shape e q) : shape e (p+q) := by
    unfold shape at *
    simp only [map_add,hp.1,hp.2.1,hp.2.2.1,hp.2.2.2.1,hp.2.2.2.2,
      hq.1,hq.2.1,hq.2.2.1,hq.2.2.2.1,hq.2.2.2.2,add_zero,and_self]
  obtain ⟨p,hp,q,hq,rfl⟩ := mem_sup.mp hw
  apply add
  · have zero (a b) : polar a b p = 0 := LinearMap.mem_ker.mp (flat a b hp)
    simp [shape,zero]
  · clear hw
    induction hq using Submodule.span_induction with
    | mem q h =>
      obtain ⟨j,rfl⟩ := h
      simp [shape,polar,entry,unitA,unitB]
    | add _ _ _ _ ha hb => exact add ha hb
    | zero => simp [shape]
    | smul c u _ h =>
      rcases bit_cases c with rfl|rfl <;> simp_all [shape]

set_option maxHeartbeats 800000 in
theorem pluecker : ∀ a b c d e f g h : F,
    det a b c d = det e f g h → det a b e f = 0 → det c d g h = 0 →
    det a b g h = 0 → det c d e f = 0 → det a b c d = 0 := by decide

theorem no_target_product {u v : Wire Input} (hu : u ∈ inputs) (hv : v ∈ inputs)
    (h : u*v ∈ target) : u*v ∈ inputs := by
  rw [← target_dimension.2]
  refine mem_inf.mpr ⟨h,LinearMap.mem_ker.mpr ?_⟩
  funext e
  change polar (unitA e 0) (unitB e 0) (u*v) = 0
  have sh := shape_target e h
  simp only [shape,polar_product hu hv] at sh ⊢
  exact pluecker _ _ _ _ _ _ _ _ sh.1 sh.2.1 sh.2.2.1 sh.2.2.2.1 sh.2.2.2.2
end Fourteen.Matrix
