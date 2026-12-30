import Binary425Exact.Lifts
import Binary425Exact.ResidualLine

/-!
# Relations on the enlarged list and uniqueness on a common right input

If the enlarged list avoids the scaled case, its residuals lie on
at most one line. A functional taking only binary multiples of β on
the columns must vanish there as soon as their binary rank is at least
two. Apply this to three lifts on a common right factor.
-/

noncomputable section
namespace Transfer425
open Binary425 BinaryGrowth425 CubicWords425 Lifts425 Wedge425 ResidualWords425 Module
open scoped Classical

variable {J : Type} [Fintype J]
variable {a : J → Left} {b : J → Right} {p : J → Out}

theorem restrict_output (a : J → Left) (b : J → Right) (p : J → Out)
    (w : ListOf a b → R) : output (out a b p) w = output p (fun j => w (.inl j)) := by
  ext q
  change (∑ s, algebraMap F R (out a b p s q.1 q.2) * w s) = _
  rw [Fintype.sum_sum_type]
  simp [out,output]

theorem restrict_col (a : J → Left) (b : J → Right) (p : J → Out) (c : Index) (j : J) :
    col (left a b) (right a b) (out a b p) c (.inl j) = col a b p c j := by
  simp only [col,residual,LinearMap.coe_mk,AddHom.coe_mk,correction,restrict_output,
    Pi.sub_apply,Finset.sum_apply,Pi.smul_apply,Pi.mul_apply,Pi.pow_apply]
  rfl

theorem transfer (form : valid a b p) (len : Fintype.card J = 32)
    (small : ¬ Large a b) (many : 2 ≤ δ a b p) (φ : Dual R (ListOf a b → R))
    (z : Index → F)
    (eq : ∀ c, φ (col (left a b) (right a b) (out a b p) c) = β * algebraMap F R (z c)) :
    ∀ c, z c = 0 := by
  intro c
  by_contra n
  let L := line (left a b) (right a b) (out a b p)
  let C := col (left a b) (right a b) (out a b p)
  let f := φ.domRestrict L
  have ne : f ≠ 0 := by
    intro h
    have e : φ (C c) = 0 := LinearMap.congr_fun h ⟨C c,in_line form len c⟩
    unfold C at e
    rw [eq,(ResidualLine425.binary _).resolve_left n,map_one,mul_one] at e
    exact t_valid e
  have ker := Module.Dual.finrank_ker_add_one_of_ne_zero ne
  obtain ⟨dims,hi,large⟩ := growth_lifts form len
  have le : finrank R L ≤ 1 := by
    unfold L
    have lt := mt large small
    omega
  have inj : Function.Injective f :=
    LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp (by omega))
  have all (d : Index) : C d = algebraMap F R (z d) • C c := by
    have m : algebraMap F R (z d) • C c ∈ L :=
      L.smul_mem _ (in_line form len c)
    apply congrArg Subtype.val (inj (a₁:=⟨_,in_line form len d⟩) (a₂:=⟨_,m⟩) ?_)
    change φ (C d) = φ (algebraMap F R (z d) • C c)
    rw [map_smul,smul_eq_mul]
    unfold C
    rw [eq,eq,(ResidualLine425.binary _).resolve_left n,map_one,mul_one,mul_comm]
  have sub : family a b p ≤ F ∙ col a b p c := by
    apply Submodule.span_le.mpr
    rintro _ ⟨d,rfl⟩
    apply Submodule.mem_span_singleton.mpr
    refine ⟨z d,funext fun j => ?_⟩
    rw [Pi.smul_apply,Algebra.smul_def,← restrict_col,← restrict_col a b p d]
    exact (congrFun (all d) (.inl j)).symm
  have up := Submodule.finrank_mono sub
  have low := finrank_span_le_card (R:=F) ({col a b p c} : Set (J → R))
  simp only [Set.toFinset_singleton,Finset.card_singleton] at low
  exact Nat.not_le_of_gt many (up.trans low)

/-- A functional annihilating all square products transfers to the
alternating columns whenever its values on them are binary. -/
theorem relation (form : valid a b p) (len : Fintype.card J = 32)
    (small : ¬ Large a b) (many : 2 ≤ δ a b p) (φ : Dual R (ListOf a b → R))
    (zero : ∀ i j, φ (leftWord (left a b) i ^ 2 * rightWord (right a b) j) = 0)
    (z : Index → F)
    (eq : ∀ c, φ (bitWord (H (left a b) (right a b) c)) = algebraMap F R (z c)) :
    ∀ c, z c = 0 := by
  apply transfer form len small many φ z
  intro c
  simp only [col,residual,LinearMap.coe_mk,AddHom.coe_mk,correction,map_sub,map_smul,map_sum,
    zero,mul_zero,Finset.sum_const_zero,sub_zero,eq,smul_eq_mul]

def xy (u : Left) (k : Fin 2) (i : Fin 4) := u (Matrix.single i k 1)
def Full (u : Left) := ResidualLine425.full (xy u 0) (xy u 1)

theorem nonzero {u : Left} (h : Full u) : u ≠ 0 := by
  rintro rfl
  obtain ⟨i,j,m⟩ := h
  simp [ResidualLine425.det,xy] at m

omit [Fintype J] in
theorem full_of (a : J → Left) (j : J) (hj : full a j) : Full (a j) := by
  obtain ⟨i,k,h⟩ := minor_one _ _ hj
  refine ⟨i,k,?_⟩
  unfold ResidualLine425.det
  rw [mul_comm (xy _ 1 i)]
  exact ne_zero_of_eq_one h

theorem shared (form : valid a b p) (len : Fintype.card J = 32)
    (small : ¬ Large a b) (many : 2 ≤ δ a b p)
    (u v : Left) (w : Right) (nw : w ≠ 0)
    (fu : Full u) (fv : Full v) (fs : Full (u+v))
    (hu : Available a b u w) (hv : Available a b v w) : False := by
  have hs : Available a b (u+v) w := by
    obtain ⟨r,hr⟩ := hu
    obtain ⟨s,hs⟩ := hv
    refine ⟨r+s,fun X Y => ?_⟩
    simp only [LinearMap.add_apply,Pi.add_apply,add_mul,Finset.sum_add_distrib,hr X Y,hs X Y]
  let i : ListOf a b := .inr ⟨(u,w),nonzero fu,nw,hu⟩
  let j : ListOf a b := .inr ⟨(v,w),nonzero fv,nw,hv⟩
  let k : ListOf a b := .inr ⟨(u+v,w),nonzero fs,nw,hs⟩
  let proj (s : ListOf a b) : Dual R (ListOf a b → R) := LinearMap.proj s
  let φ := proj i + proj j + proj k
  let Y := leftWord (left a b)
  let B := rightWord (right a b)
  have zero (r s) : φ (Y r ^ 2 * B s) = 0 := by
    have sum : Y r k = Y r i + Y r j := by
      change algebraMap F R (xy u 0 r + xy v 0 r) + t * algebraMap F R (xy u 1 r + xy v 1 r) =
        (algebraMap F R (xy u 0 r) + t * algebraMap F R (xy u 1 r)) +
        (algebraMap F R (xy v 0 r) + t * algebraMap F R (xy v 1 r))
      rw [map_add,map_add,mul_add]
      abel
    change Y r i ^ 2 * B s i + Y r j ^ 2 * B s j + Y r k ^ 2 * B s k = 0
    rw [sum,CharTwo.add_sq,add_mul,show B s j = B s i from rfl,show B s k = B s i from rfl,double]
  let T := H (left a b) (right a b)
  have dep := relation form len small many φ zero (fun c => T c i + T c j + T c k)
    (by intro c; rw [map_add,map_add]; rfl)
  let rightCoord (l : Fin 2 × Fin 5) := w (Matrix.single l.1 l.2 1)
  have hit : ∃ l, rightCoord l ≠ 0 := by
    by_contra! h
    exact nw (LinearMap.ext (Projection425.linear_zero _ (fun r s => h (r,s))))
  have fs' : ResidualLine425.full (xy u 0 + xy v 0) (xy u 1 + xy v 1) := fs
  refine ResidualLine425.no_shared_right _ _ _ _ rightCoord hit fu fv fs' ?_
  rintro r s ⟨l,m⟩
  have h := dep (r,s,l,m)
  simp only [T,H,columns,minor,Pi.mul_apply,Pi.sub_apply] at h
  simp only [ResidualLine425.det,Pi.add_apply]
  rw [mul_comm (xy u 1 r),mul_comm (xy v 1 r),mul_comm (xy u 1 r + xy v 1 r)]
  exact h

end Transfer425
end
