import Binary425

/-!
# A residual line forces distinct right factors

For the full list of lifts, suppose the residual at each position has
the form β T + A = g γ. If γ has two distinct nonzero entries, every
binary relation among the rows A is a relation on the wedge rows T.
The last lemma applies this to two products on one right factor and
their sum. All three left inputs cannot have rank two.

The minor argument works for arbitrarily many left rows.
-/

set_option autoImplicit false
namespace ResidualLine425

abbrev F := ZMod 2
variable {K J L : Type} [Field K]

theorem binary (x : F) : x = 0 ∨ x = 1 := by
  revert x
  decide

theorem twice (x : F) : x + x = 0 := by
  revert x
  decide

/-- A line with two distinct nonzero coordinates has no nonzero binary point. -/
theorem line (φ : F →+* K) (γ : L → K) (w : L → F)
    (distinct : ∃ i j, γ i ≠ 0 ∧ γ j ≠ 0 ∧ γ i ≠ γ j)
    {β g : K} (nz : β ≠ 0) (eq : ∀ l, β * φ (w l) = g * γ l) :
    ∀ l, w l = 0 := by
  have hg : g = 0 := by
    by_contra hn
    obtain ⟨i,j,hi,hj,ne⟩ := distinct
    have one (l : L) (h : γ l ≠ 0) : w l = 1 := by
      rcases binary (w l) with hw|hw
      · have bad := eq l
        rw [hw,map_zero,mul_zero] at bad
        exact False.elim (mul_ne_zero hn h bad.symm)
      · exact hw
    apply ne
    apply mul_left_cancel₀ hn
    rw [← eq, ← eq, one i hi, one j hj]
  intro l
  have h := eq l
  rw [hg,zero_mul] at h
  exact φ.injective (by rw [map_zero]; exact (mul_eq_zero.mp h).resolve_left nz)

/-- A binary dependency on A transfers to the wedge rows. -/
theorem transfer (φ : F →+* K) (γ : L → K)
    (distinct : ∃ i j, γ i ≠ 0 ∧ γ j ≠ 0 ∧ γ i ≠ γ j)
    {β : K} (nz : β ≠ 0) (T : J → L → F) (A : J → L → K) (g : J → K)
    (eq : ∀ j l, β * φ (T j l) + A j l = g j * γ l)
    (S : Finset J) (dep : ∀ l, ∑ j ∈ S, A j l = 0) :
    ∀ l, ∑ j ∈ S, T j l = 0 := by
  apply line φ γ _ distinct (g := ∑ j ∈ S, g j) nz
  intro l
  rw [map_sum,Finset.mul_sum,Finset.sum_mul]
  conv_rhs =>
    arg 2
    ext j
    rw [← eq]
  rw [Finset.sum_add_distrib,dep,add_zero]

variable {I : Type}

def det (x y : I → F) (i j : I) : F := x i * y j - y i * x j
def pair (x y u v : I → F) (i j : I) : F := x i * v j - y i * u j
def full (x y : I → F) : Prop := ∃ i j, det x y i j ≠ 0

theorem minor (x y u v : I → F) (i j k l : I) :
    det x y i j * det u v k l =
    pair x y u v i k * pair x y u v j l - pair x y u v i l * pair x y u v j k := by
  unfold pair det
  ring

/-- Additive wedges on three full binary labels are impossible. -/
theorem singular (x y u v : I → F) (hxy : full x y) (huv : full u v)
    (add : ∀ i j, det (x+u) (y+v) i j = det x y i j + det u v i j) :
    ¬ full (x+u) (y+v) := by
  have cross (i j : I) : pair x y u v i j = -pair u v x y i j := by
    have h := add i j
    simp only [det,Pi.add_apply] at h
    unfold pair
    linear_combination h
  have swap (i j k l : I) : det x y i j * det u v k l = det u v i j * det x y k l := by
    rw [minor,minor u v, cross i k,cross j l,cross i l,cross j k,neg_mul_neg,neg_mul_neg]
  obtain ⟨i,j,h⟩ := hxy
  obtain ⟨k,l,h'⟩ := huv
  have one := (binary _).resolve_left h
  have one' := (binary _).resolve_left h'
  have pivot := swap i j k l
  rw [one,one',one_mul] at pivot
  have same : det u v i j = 1 := by
    apply (binary _).resolve_left
    intro hz
    rw [hz,zero_mul] at pivot
    exact one_ne_zero pivot
  rintro ⟨r,s,ne⟩
  have m := swap i j r s
  rw [one,same,one_mul,one_mul] at m
  exact ne (by rw [add,m,twice])

/-- On one common nonzero right factor, wedge additivity reduces
to the minor identity. -/
theorem no_shared_right (x y u v : I → F) (b : J → F) (hb : ∃ j, b j ≠ 0)
    (hxy : full x y) (huv : full u v) (hs : full (x+u) (y+v))
    (dep : ∀ i k j, det x y i k * b j + det u v i k * b j +
      det (x+u) (y+v) i k * b j = 0) : False := by
  obtain ⟨j,hj⟩ := hb
  apply singular x y u v hxy huv _ hs
  intro i k
  have h := dep i k j
  rw [← add_mul,← add_mul] at h
  have eq := (mul_eq_zero.mp h).resolve_right hj
  exact add_left_cancel (eq.trans (twice _).symm)

end ResidualLine425
