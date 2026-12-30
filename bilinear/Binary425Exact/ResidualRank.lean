import Binary425Exact.CrossRank

/-!
# The four coefficient blocks of the residual matrix

The entries at (0,1), (0,0), (1,1), (1,0) are the coefficients
of degrees 0, 1, 2, 3 respectively. A word of zero residual is read
by a functional on the quotient by the matched blocks.
-/

set_option autoImplicit false
noncomputable section
namespace ResidualRank425
open Projection425 Minimal425 CrossRows425 EqualRows425 Module
open scoped Classical

abbrev Bits := Fin 2 → Fin 2 → F
def mask : Bits := fun k l => if k = l then 1 else 0

variable {J : Type} [Fintype J] {a : J → Input} {b : J → Other} {p : J → Z}

def pairing (M : Z) : Dual F Z where
  toFun z := ∑ i, ∑ j, M i j * z i j
  map_add' x y := by simp [mul_add,Finset.sum_add_distrib]
  map_smul' c z := by simp [Finset.mul_sum,mul_left_comm]

def pay (p : J → Z) : (J → F) →ₗ[F] Dual F Z where
  toFun w := ∑ s, w s • pairing (p s)
  map_add' u v := by simp [add_smul,Finset.sum_add_distrib]
  map_smul' c w := by simp [mul_smul,Finset.smul_sum]

def raw (u : Input) (v : Other) (k l : Fin 2) : Z :=
  Matrix.of fun i j => x u k i * y v l j

def blockWord (φ : Dual F Z) (u : Input) (v : Other) : Bits :=
  fun k l => φ (raw u v k l)

def residual (a : J → Input) (b : J → Other) (p : J → Z) : (J → F) →ₗ[F] (J → Bits) where
  toFun w j := w j • mask - blockWord (pay p w) (a j) (b j)
  map_add' w v := by
    ext
    simp only [Pi.add_apply,Pi.sub_apply,add_smul,map_add,blockWord,LinearMap.add_apply]
    abel
  map_smul' c w := by
    ext
    simp only [Pi.smul_apply,Pi.sub_apply,smul_eq_mul,map_smul,blockWord,LinearMap.smul_apply,
      RingHom.id_apply,mul_assoc,mul_sub]

private theorem kills (φ : Dual F Z) (q : J → Z) (h : ∀ j, φ (q j) = 0) :
    (combine q).range ≤ φ.ker := by
  rintro _ ⟨w,rfl⟩
  apply LinearMap.mem_ker.mpr
  change φ (∑ j, w j • q j) = 0
  simp [map_sum,h]

theorem reads (a : J → Input) (b : J → Other) (p : J → Z) :
    CrossRank425.Reads a b (residual a b p) := by
  intro w zero
  let φ := pay p w
  have e (s : J) (k l : Fin 2) : φ (pair a b k l s) = w s * mask k l :=
    (sub_eq_zero.mp (show w s * mask k l - φ (pair a b k l s) = 0 from
      congrFun (congrFun (congrFun zero s) k) l)).symm
  refine ⟨φ,?_,fun s => (e s 0 0).trans (mul_one _)⟩
  have g (s) : φ (pair a b 0 1 s) = 0 := (e s 0 1).trans (mul_zero _)
  have h (s) : φ (pair a b 1 0 s) = 0 := (e s 1 0).trans (mul_zero _)
  refine sup_le (sup_le (kills _ _ g) (kills _ _ h)) (kills _ _ ?_)
  intro s
  have eq : prod (cols a 0 + cols a 1) (rows b 1 + rows b 0) s =
      pair a b 0 1 s + pair a b 1 0 s + pair a b 0 0 s + pair a b 1 1 s := by
    ext
    simp only [prod,pair,Matrix.of_apply,Pi.add_apply,Matrix.add_apply]
    ring
  rw [eq,map_add,map_add,map_add,g,h,zero_add,zero_add,e,e]
  exact ZModModule.add_self (w s * (1:F))

def delta (a : J → Input) (b : J → Other) (p : J → Z) :=
  CrossRank425.rank a b (residual a b p)

theorem two (eight : NoEight) (seven : NoSmallThirteen) (six : NoDirectFourteen)
    (form : Formula a b p) (len : Fintype.card J = 32) (clean : Clean a b) :
    2 ≤ delta a b p := by
  obtain ⟨_,C,many⟩ := four eight seven six form len
  exact CrossRank425.lower_two C form len clean many (reads a b p)

theorem three (eight : NoEight) (seven : NoSmallThirteen) (six : NoDirectFourteen)
    (form : Formula a b p) (len : Fintype.card J = 32) (clean : Clean a b)
    (no : 2 ≤ delta a b p → NoPair a b) : 3 ≤ delta a b p :=
  CrossRank425.reduction eight seven six form len clean (reads a b p) no

end ResidualRank425
end
