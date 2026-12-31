import Binary425Exact.Projection

/-!
# Looking at a single projection

In each of the three positions the projected block has the form
`x u`. There are two other blocks `x v` and `y u` which both
restrict to the identity on the target. Their difference on the
kernel of the projection accounts for at most `12 - k` dimensions
when the projection has dimension `k`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace Color425
open Module Projection425

structure View where
  project : D →ₗ[F] Z
  left : D →ₗ[F] Z
  right : D →ₗ[F] Z
  shape : ∀ (x y : X) (u v : Y), ∃ (a b : X) (c d : Y),
    let t := blocks x y u v
    project t.2 = outer a c ∧ t.1 + left t.2 = outer a d ∧ t.1 + right t.2 = outer b c

abbrev P : D →ₗ[F] Z := LinearMap.fst F Z (Z × Z)
abbrev Q : D →ₗ[F] Z := (LinearMap.fst F Z Z).comp (LinearMap.snd F Z (Z × Z))
abbrev R : D →ₗ[F] Z := (LinearMap.snd F Z Z).comp (LinearMap.snd F Z (Z × Z))

theorem swapped (x y : X) (u v : Y) :
    outer x v + (P+Q+R) (blocks x y u v).2 = outer y u := by
  change outer x v + (outer x u + outer y v + outer (x+y) (u+v)) = _
  ext i j
  simp only [Matrix.add_apply,outer,Matrix.of_apply,Pi.add_apply,add_mul,mul_add]
  generalize x i = a
  generalize y i = b
  generalize u j = c
  generalize v j = d
  exact (show ∀ a b c d : F, a*d + (a*c + b*d + (a*c+b*c+(a*d+b*d))) = b*c by
    decide +kernel) _ _ _ _

def one : View where
  project := P
  left := 0
  right := P+Q+R
  shape x y u v := ⟨x,y,u,v,rfl,add_zero _,swapped x y u v⟩

def two : View where
  project := Q
  left := P+Q+R
  right := 0
  shape x y u v := ⟨y,x,v,u,rfl,swapped x y u v,add_zero _⟩

def three : View where
  project := R
  left := Q
  right := P
  shape x y u v := by
    refine ⟨x+y,x,u+v,v,rfl,?_,?_⟩
    · change outer x v + outer y v = _
      ext
      simp [outer,add_mul]
    change outer x v + outer x u = _
    ext
    simp [outer,mul_add,add_comm]

namespace View
variable (c : View) (W : Space)

def color := W.map c.project
def kernel := W ⊓ c.project.ker
def error := (c.kernel W).map (c.left + c.right)
abbrev Target := Z ⧸ c.error W
def mask := (c.error W).mkQ

def L : (Z × D) →ₗ[F] Z := LinearMap.fst _ _ _ + c.left.comp (LinearMap.snd _ _ _)
def B : (Z × D) →ₗ[F] Z := LinearMap.fst _ _ _ + c.right.comp (LinearMap.snd _ _ _)
def A : (Z × D) →ₗ[F] Z := c.project.comp (LinearMap.snd _ _ _)

theorem read {t : Z × D} (m : t ∈ lifts W) : ∃ (a b : X) (u v : Y),
    c.A t = outer a u ∧ c.L t = outer a v ∧ c.B t = outer b u := by
  obtain ⟨_,x,y,u,v,rfl⟩ := m
  exact c.shape x y u v

theorem cost : finrank F (c.color W) + finrank F (c.kernel W) = finrank F W := by
  have e : (c.project.domRestrict W).ker.map W.subtype = c.kernel W := by
    ext z
    constructor
    · rintro ⟨x,m,rfl⟩
      exact ⟨x.property,m⟩
    intro h
    exact ⟨⟨z,h.1⟩,h.2,rfl⟩
  have h := (c.project.domRestrict W).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict,← Submodule.finrank_map_subtype_eq W,e] at h
  exact h

theorem target_lower (dim : finrank F W = 12) :
    8 + finrank F (c.color W) ≤ finrank F (c.Target W) := by
  have a : finrank F (c.error W) ≤ finrank F (c.kernel W) := Submodule.finrank_map_le _ _
  have b := c.cost W
  have e := (c.error W).finrank_quotient_add_finrank
  rw [show finrank F Z = 20 by simp [Z,finrank_matrix]] at e
  unfold Target
  omega

theorem agree {r t : Z × D} (a : r.2 ∈ W) (b : t.2 ∈ W) (e : c.A r = c.A t) :
    c.mask W (c.L r - c.L t) = c.mask W (c.B r - c.B t) := by
  rw [← sub_eq_zero,← map_sub]
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  refine ⟨r.2-t.2,⟨W.sub_mem a b,LinearMap.mem_ker.mpr ?_⟩,?_⟩
  · exact (map_sub c.project _ _).trans (sub_eq_zero.mpr e)
  change (c.left + c.right) _ = (r.1+c.left r.2-(t.1+c.left t.2)) -
    (r.1+c.right r.2-(t.1+c.right t.2))
  simp only [LinearMap.add_apply,ZModModule.sub_eq_add]
  abel_nf
  simp [two_smul,ZModModule.add_self,add_assoc]

theorem zero {t : Z × D} (b : t ∈ lifts W) (e : c.A t = 0) :
    c.mask W (c.L t) = 0 ∧ c.mask W (c.B t) = 0 := by
  have h := c.agree W b.1 (t := 0) W.zero_mem (e.trans (map_zero c.A).symm)
  rw [map_zero,map_zero,sub_zero,sub_zero] at h
  obtain ⟨x,y,u,v,k,l,r⟩ := c.read W b
  rw [k] at e
  by_cases hx : x = 0
  · have z : c.L t = 0 := by rw [l,hx]; ext; simp [outer]
    rw [← h,z,map_zero]
    exact ⟨rfl,rfl⟩
  have hu : u = 0 := by
    obtain ⟨i,m⟩ := Function.ne_iff.mp hx
    ext j
    exact (mul_eq_zero.mp (show x i * u j = 0 from congrArg (fun M : Z => M i j) e)).resolve_left m
  have z : c.B t = 0 := by rw [r,hu]; ext; simp [outer]
  rw [h,z,map_zero]
  exact ⟨rfl,rfl⟩

theorem lift_basis (h : Complete W) {k : ℕ} (e : finrank F (c.color W) = k) :
    ∃ b : Fin k → Z × D, (∀ i, b i ∈ lifts W) ∧
      LinearIndependent F (c.A ∘ b) ∧ Submodule.span F (Set.range (c.A ∘ b)) = c.color W := by
  classical
  have s : Submodule.span F (c.A '' lifts W) = c.color W := by
    rw [← Submodule.map_span,h]
    ext z
    constructor
    · rintro ⟨t,m,rfl⟩
      exact ⟨_,m.2,rfl⟩
    rintro ⟨a,m,rfl⟩
    exact ⟨(0,a),⟨Submodule.mem_top,m⟩,rfl⟩
  have v := Submodule.exists_fun_fin_finrank_span_eq F (c.A '' lifts W)
  rw [s,e] at v
  obtain ⟨f,m,g,d⟩ := v
  choose b u p using m
  have eq : c.A ∘ b = f := funext p
  exact ⟨b,u,eq.symm ▸ d,eq.symm ▸ g⟩

end View
end Color425
end
