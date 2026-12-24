module
public import Fourteen.Block
@[expose] public section
namespace Fourteen.Matrix
open Submodule

/-! A block is the last row and last column, after choosing bases.
A local function depends only on the four inputs of this block. -/
def Local (u : Wire Input) := ∀ x z, u (x + cutBlock z) = u x
def Gentle (u : Wire Input) := ∀ z, ConstDiff u (cutBlock z)
def corner : Edge := (2,2)
def mixed (u : Wire Input) (e : Edge) (i j : Fin 2) := polar (unitA e i) (unitB e j) u
def Hidden (u : Wire Input) := ∀ e, e ≠ corner → ∀ i j, mixed u e i j = 0
def Simple (u : Wire Input) := ∀ e, e ≠ corner →
  mixed u e 0 0 * mixed u e 1 1 = mixed u e 0 1 * mixed u e 1 0

variable {u v : Wire Input}
theorem Local.gentle (h : Local u) : Gentle u := by
  intro z x
  unfold delta
  rw [h,h,bit_twice,bit_twice]

theorem Local.cut (h : Local u) : restrictW cutBlock u = fun _ => u 0 := by
  funext z
  simpa [restrictW] using h 0 z

theorem Local.falls (h : Local u) : Falls target cutBlock u :=
  mem_map.mpr ⟨_,mem_sup_left (constant (u 0)),h.cut.symm⟩

theorem Local.times (h : Local u) (e : Falls target cutBlock v) :
    Falls target cutBlock (u*v) := by
  change restrictW cutBlock u * restrictW cutBlock v ∈ target.map (restrictW cutBlock)
  rw [h.cut]
  exact (target.map (restrictW cutBlock)).smul_mem (u 0) e

theorem outsideA (e : Edge) (h : e.1 ≠ 2) (i) : cutBlock (unitA e i) = unitA e i := by
  ext j t
  · by_cases k : j = 2
    · simp [cutBlock,unitA,k,Ne.symm h]
    · simp [cutBlock,unitA,k]
  · simp [cutBlock,unitA]
theorem outsideB (e : Edge) (h : e.2 ≠ 2) (i) : cutBlock (unitB e i) = unitB e i := by
  ext j t
  · simp [cutBlock,unitB]
  · by_cases k : t = 2
    · simp [cutBlock,unitB,k,Ne.symm h]
    · simp [cutBlock,unitB,k]

theorem Local.at_shift (h : Local u) {z : Input} (e : cutBlock z = z) (x : Input) :
    u (x+z) = u x := by simpa [e] using h x z

theorem Local.polar_zero (h : Local u) {z : Input} (e : cutBlock z = z) (x : Input) :
    polar x z u = 0 := by
  have t : u z = u 0 := by simpa using h.at_shift e 0
  change u (x+z) + u x + u z + u 0 = 0
  rw [h.at_shift e,t,bit_twice,zero_add,bit_twice]

theorem polar_swap (x y : Input) (u : Wire Input) : polar x y u = polar y x u := by
  simp only [polar,LinearMap.coe_mk,AddHom.coe_mk,add_comm x y]
  ac_rfl

theorem away {e : Edge} (h : e ≠ corner) : e.1 ≠ 2 ∨ e.2 ≠ 2 :=
  or_iff_not_imp_left.mpr fun a b => h (Prod.ext (not_not.mp a) b)

theorem Local.hidden (h : Local u) : Hidden u := by
  intro e he i j
  unfold mixed
  rcases away he with r|r
  · rw [polar_swap]
    exact h.polar_zero (outsideA _ r i) _
  · exact h.polar_zero (outsideB _ r j) _

theorem Local.polar_mul (h : Local u) (g : Gentle v) {z : Input} (e : cutBlock z = z)
    (x : Input) : polar x z (u*v) = linearPart u x * linearPart v z := by
  have t : u z = u 0 := by simpa using h.at_shift e 0
  have d := g z x
  rw [e,delta_zero] at d
  change u (x+z)*v (x+z) + u x*v x + u z*v z + u 0*v 0 = _
  rw [h.at_shift e,t]
  exact (by decide : ∀ a b c d r s : F,
    c+d=r+s → a*c+a*d+b*r+b*s=(a+b)*(r+s)) _ _ _ _ _ _ d

theorem Local.simple (h : Local u) (g : Gentle v) : Simple (u*v) := by
  intro e he
  unfold mixed
  rcases away he with r|r
  · simp only [polar_swap (unitA e _), h.polar_mul g (outsideA e r _)]
    ac_rfl
  · simp only [h.polar_mul g (outsideB e r _)]
    ac_rfl

theorem Hidden.simple (h : Hidden u) : Simple u := fun e he => by simp [h e he]

theorem Simple.add (h : Simple u) (e : Hidden v) : Simple (u+v) := by
  intro t ht
  have z (i j) : mixed (u+v) t i j = mixed u t i j := by
    change polar _ _ (u+v) = polar (unitA t i) (unitB t j) u
    rw [map_add,show polar (unitA t i) (unitB t j) v = 0 from e t ht _ _,add_zero]
  simpa only [z] using h t ht

theorem Simple.target (h : Simple u) (e : u ∈ Matrix.target) :
    u ∈ addGate inputs (entry corner) := by
  have r (i : Edge) (hi : i ≠ corner) : readout u i = 0 := by
    have p := h i hi
    have s := shape_target i e
    simp only [mixed,s.1,s.2.2.2.1,zero_mul] at p
    change polar (unitA i 0) (unitB i 0) u = 0
    rw [s.1]
    exact (by decide : ∀ a : F, a*a=0 → a=0) _ p
  let c := readout u corner
  have t : c • entry corner ∈ Matrix.target :=
    mem_sup_right (outputs.smul_mem _ (subset_span ⟨_,rfl⟩))
  have z : u + c • entry corner ∈ inputs := by
    rw [← target_dimension.2]
    refine mem_inf.mpr ⟨Matrix.target.add_mem e t,LinearMap.mem_ker.mpr ?_⟩
    rw [map_add,map_smul]
    funext i
    by_cases a : i=corner
    · simp [entry_read,a,c,bit_twice]
    · simp [entry_read,Ne.symm a,r i a]
  apply (shift ((addGate inputs (entry corner)).smul_mem c (newMem _ _))).mp
  exact (old _ _) z
end Fourteen.Matrix
