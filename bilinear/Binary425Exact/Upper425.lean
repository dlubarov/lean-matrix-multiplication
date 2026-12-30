import Binary425

/-!
# A 33-product binary formula for 4 × 2 by 2 × 5

The certificate is 33 triples of natural numbers. The kernel checks the
output masks on all 80 pairs of basis matrices, using ordinary reduction.
-/
set_option autoImplicit false
namespace Upper425

abbrev Term := ℕ × ℕ × ℕ
def terms : List Term :=
  [(176, 462, 101399),
   (6, 31, 132),
   (192, 576, 784298),
   (13, 264, 953367),
   (16, 858, 31710),
   (238, 25, 393226),
   (2, 363, 572920),
   (8, 1023, 236676),
   (6, 24, 405504),
   (17, 26, 6),
   (34, 352, 587626),
   (72, 1011, 757907),
   (3, 17, 953372),
   (221, 256, 979997),
   (64, 627, 777952),
   (12, 12, 561299),
   (226, 377, 587690),
   (176, 990, 23),
   (68, 19, 559251),
   (66, 371, 575200),
   (18, 378, 31704),
   (96, 768, 759),
   (183, 30, 557079),
   (184, 1006, 101380),
   (237, 281, 953373),
   (96, 992, 622743),
   (187, 16, 422935),
   (232, 992, 622611),
   (48, 544, 128989),
   (192, 960, 753687),
   (224, 825, 31677),
   (187, 14, 557075),
   (189, 272, 979991)]

def test (s t : ℕ) : List Term → ℕ
  | [] => 0
  | w :: ws =>
    (if w.1.testBit s && w.2.1.testBit t then w.2.2 else 0) ^^^ test s t ws

set_option maxHeartbeats 1000000 in
theorem certificate : ∀ (i : Fin 4) (k l : Fin 2) (j : Fin 5),
    test (i.val + 4*k.val) (j.val + 5*l.val) terms =
      if k = l then 2 ^ (5*i.val + j.val) else 0 := by decide +kernel

abbrev F := ZMod 2
abbrev L := Matrix (Fin 4) (Fin 2) F
abbrev R := Matrix (Fin 2) (Fin 5) F
abbrev Z := Matrix (Fin 4) (Fin 5) F

def bit (x i : ℕ) : F := if x.testBit i then 1 else 0

theorem bit_xor (x y i : ℕ) : bit (x ^^^ y) i = bit x i + bit y i := by
  unfold bit
  rw [Nat.testBit_xor]
  cases x.testBit i <;> cases y.testBit i <;> decide

theorem test_sum (ts : List Term) (s t r : ℕ) :
    bit (test s t ts) r = ∑ n : Fin ts.length,
      (bit (ts.get n).1 s * bit (ts.get n).2.1 t) * bit (ts.get n).2.2 r := by
  induction ts with
  | nil => simp [test,bit]
  | cons w ws ih =>
    rw [test, bit_xor, ih]
    simp only [List.length_cons, Fin.sum_univ_succ]
    congr 1
    change _ = bit w.1 s * bit w.2.1 t * bit w.2.2 r
    unfold bit
    cases w.1.testBit s <;> cases w.2.1.testBit t <;> simp

def linear {m n : Type} [Fintype m] [Fintype n] (idx : m → n → ℕ) (mask : ℕ) :
    Matrix m n F →ₗ[F] F where
  toFun A := ∑ i, ∑ j, A i j * bit mask (idx i j)
  map_add' A B := by simp [add_mul, Finset.sum_add_distrib]
  map_smul' a A := by simp [Finset.mul_sum, mul_assoc]

theorem linear_single {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (idx : m → n → ℕ) (mask : ℕ) (i : m) (j : n) :
    linear idx mask (Matrix.single i j 1) = bit mask (idx i j) := by
  simp [linear, Matrix.single_apply, ite_and, ite_mul]

def a (t : Fin terms.length) : L →ₗ[F] F :=
  linear (fun i k => i.val + 4*k.val) (terms.get t).1
def b (t : Fin terms.length) : R →ₗ[F] F :=
  linear (fun l j => j.val + 5*l.val) (terms.get t).2.1
def p (t : Fin terms.length) : Z :=
  Matrix.of fun i j => bit (terms.get t).2.2 (5*i.val + j.val)

theorem basis (i : Fin 4) (k l : Fin 2) (j : Fin 5) :
    Matrix.single i k (1 : F) * Matrix.single l j (1 : F) =
    ∑ t, (a t (Matrix.single i k 1) * b t (Matrix.single l j 1)) • p t := by
  ext u v
  simp only [a,b,p,linear_single,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,
    Matrix.of_apply, ← test_sum,certificate]
  by_cases h : k = l
  · subst l
    rw [Matrix.single_mul_single_same]
    have ij : (5*i.val + j.val = 5*u.val + v.val) ↔ i = u ∧ j = v := by omega
    simp [bit, Nat.testBit_two_pow, Matrix.single_apply,ij]
  · rw [Matrix.single_mul_single_of_ne _ _ _ _ h]
    simp [h,bit]

theorem arbitrary_right (i : Fin 4) (k : Fin 2) (B : R) :
    Matrix.single i k (1 : F) * B =
    ∑ t, (a t (Matrix.single i k 1) * b t B) • p t := by
  have expand : B = ∑ l, ∑ j, B l j • Matrix.single l j (1 : F) := by
    simpa only [Matrix.smul_single, smul_eq_mul, mul_one] using Matrix.matrix_eq_sum_single B
  rw [expand]
  simp only [Matrix.mul_sum,Matrix.mul_smul,basis,map_sum,map_smul,smul_eq_mul,
    Finset.smul_sum,smul_smul,Finset.mul_sum,Finset.sum_smul]
  rw [Finset.sum_comm (f := fun t l => ∑ j,
    (a t (Matrix.single i k 1) * (B l j * b t (Matrix.single l j 1))) • p t)]
  apply Finset.sum_congr rfl
  intro l _
  rw [Finset.sum_comm]
  simp only [mul_left_comm (B l _)]

theorem formula (A : L) (B : R) :
    A * B = ∑ t, (a t A * b t B) • p t := by
  have expand : A = ∑ i, ∑ k, A i k • Matrix.single i k (1 : F) := by
    simpa only [Matrix.smul_single, smul_eq_mul, mul_one] using Matrix.matrix_eq_sum_single A
  rw [expand]
  simp only [Matrix.sum_mul,Matrix.smul_mul,arbitrary_right,map_sum,map_smul,smul_eq_mul,
    Finset.smul_sum,smul_smul,Finset.sum_mul,Finset.sum_smul]
  rw [Finset.sum_comm (f := fun t i => ∑ k,
    (A i k * a t (Matrix.single i k 1) * b t B) • p t)]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  simp only [mul_assoc]

/-- Existence of a length-33 bilinear formula, in the model of Binary425. -/
theorem matrix_multiplication :
    ∃ (α : Fin 33 → L →ₗ[F] F) (β : Fin 33 → R →ₗ[F] F) (P : Fin 33 → Z),
      ∀ A B, A * B = ∑ t, (α t A * β t B) • P t :=
  ⟨a,b,p,formula⟩

end Upper425
