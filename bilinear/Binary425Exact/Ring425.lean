import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix

/-!
# A 33-term formula over any associative ring

Each coefficient is a base-four digit minus one. The digits in the
certificate are 0, 1 and 2, giving only -1, 0 and 1 as coefficients.
The output weights act by integer multiples. No commutativity is needed.
-/

set_option autoImplicit false
namespace Ring425

abbrev Term := ℕ × ℕ × ℕ
def terms : List Term :=
  [(21012, 353620, 367577613653),
   (9553, 333461, 366490178901),
   (22609, 333140, 365434329446),
   (6481, 333381, 383697179989),
   (22036, 353881, 362213106777),
   (34149, 415381, 435491788117),
   (18021, 415110, 366500730261),
   (6485, 103525, 366503679317),
   (6545, 349285, 383697376597),
   (22865, 333141, 350379970884),
   (21841, 333125, 366517720405),
   (38229, 87381, 91357336917),
   (21909, 349269, 147442714193),
   (22613, 348500, 367577616725),
   (22610, 349524, 367573419332),
   (21589, 334165, 367576568148),
   (21844, 349510, 366503876005),
   (38420, 353621, 369725101397),
   (21780, 353625, 366499681873),
   (22101, 616025, 366503876181),
   (22100, 349785, 370794644817),
   (18005, 399750, 366507021653),
   (18020, 349574, 366503875861),
   (39253, 354645, 367577617749),
   (21913, 349530, 366503880021),
   (35157, 693589, 366503941461),
   (21897, 349861, 366490244437),
   (17765, 415061, 297717290261),
   (21861, 415125, 366305695061),
   (34133, 677525, 366235374933),
   (34085, 349845, 297770767701),
   (18005, 354645, 366499681621),
   (21830, 349530, 366499681621)]

def digit (a i : ℕ) : ℤ := ((a / 4^i % 4 : ℕ) : ℤ) - 1

def test (s t r : ℕ) : List Term → ℤ
  | [] => 0
  | w :: ws => digit w.2.2 r * (digit w.1 s * digit w.2.1 t) + test s t r ws

set_option maxHeartbeats 20000000 in
theorem certificate : ∀ (i : Fin 4) (k l : Fin 2) (j : Fin 5) (u : Fin 4) (v : Fin 5),
    test (i.val + 4*k.val) (j.val + 5*l.val) (5*u.val + v.val) terms =
      if i = u ∧ j = v ∧ k = l then 1 else 0 := by decide +kernel

theorem test_sum (ts : List Term) (s t r : ℕ) :
    test s t r ts = ∑ n : Fin ts.length, digit (ts.get n).2.2 r *
      (digit (ts.get n).1 s * digit (ts.get n).2.1 t) := by
  induction ts with
  | nil => simp [test]
  | cons w ws ih =>
    rw [test,ih]
    simp only [List.length_cons,Fin.sum_univ_succ]
    rfl

abbrev AIndex := Fin 4 × Fin 2
abbrev BIndex := Fin 2 × Fin 5

def a (t : Fin terms.length) (i : AIndex) := digit (terms.get t).1 (i.1.val + 4*i.2.val)
def b (t : Fin terms.length) (j : BIndex) := digit (terms.get t).2.1 (j.2.val + 5*j.1.val)
def p (t : Fin terms.length) (u : Fin 4) (v : Fin 5) := digit (terms.get t).2.2 (5*u.val + v.val)

theorem coefficients (i : AIndex) (j : BIndex) (u : Fin 4) (v : Fin 5) :
    ∑ t, p t u v * (a t i * b t j) =
      if i.1 = u ∧ j.2 = v ∧ i.2 = j.1 then 1 else 0 := by
  unfold p a b
  rw [← test_sum,certificate]

def signed (x : ℤ) : Prop := x = -1 ∨ x = 0 ∨ x = 1
instance (x : ℤ) : Decidable (signed x) := by unfold signed; infer_instance

set_option maxHeartbeats 5000000 in
theorem signs :
    (∀ t i, signed (a t i)) ∧ (∀ t j, signed (b t j)) ∧ (∀ t u v, signed (p t u v)) := by
  decide +kernel

variable {R : Type} [Ring R]

def left (t : Fin terms.length) (A : Matrix (Fin 4) (Fin 2) R) : R :=
  ∑ i : AIndex, a t i • A i.1 i.2

def right (t : Fin terms.length) (B : Matrix (Fin 2) (Fin 5) R) : R :=
  ∑ j : BIndex, b t j • B j.1 j.2

theorem formula (A : Matrix (Fin 4) (Fin 2) R) (B : Matrix (Fin 2) (Fin 5) R)
    (u : Fin 4) (v : Fin 5) :
    (A * B) u v = ∑ t, p t u v • (left t A * right t B) := by
  let term (t : Fin terms.length) (i : AIndex) (j : BIndex) :=
    (p t u v * (a t i * b t j)) • (A i.1 i.2 * B j.1 j.2)
  have exp (t : Fin terms.length) :
      p t u v • (left t A * right t B) = ∑ i, ∑ j, term t i j := by
    simp only [left,right,Finset.sum_mul,Finset.mul_sum,Finset.smul_sum,
      smul_mul_assoc,mul_smul_comm,smul_smul,term]
    rw [Finset.sum_comm]
    simp only [mul_comm (b t _)]
  simp_rw [exp]
  rw [Finset.sum_comm]
  have one (i : AIndex) :
      ∑ t, ∑ j, term t i j =
      if i.1 = u then A i.1 i.2 * B i.2 v else 0 := by
    rw [Finset.sum_comm]
    simp only [term,← Finset.sum_smul,coefficients,Fintype.sum_prod_type]
    by_cases h : i.1 = u <;> simp [h,ite_and,ite_smul,Finset.sum_ite_eq']
  simp_rw [one]
  rw [Fintype.sum_prod_type]
  simp [Matrix.mul_apply]

/-- The same integer coefficients work simultaneously over all rings. -/
theorem matrix_multiplication :
    ∃ (α : Fin 33 → AIndex → ℤ) (β : Fin 33 → BIndex → ℤ)
      (P : Fin 33 → Fin 4 → Fin 5 → ℤ),
      ((∀ t i, signed (α t i)) ∧ (∀ t j, signed (β t j)) ∧ (∀ t u v, signed (P t u v))) ∧
      ∀ (S : Type) [Ring S] (A : Matrix (Fin 4) (Fin 2) S) (B : Matrix (Fin 2) (Fin 5) S)
        (u : Fin 4) (v : Fin 5),
        (A * B) u v = ∑ t, P t u v •
          ((∑ i, α t i • A i.1 i.2) * (∑ j, β t j • B j.1 j.2)) :=
  ⟨a,b,p,signs,fun _ _ A B u v => formula A B u v⟩

end Ring425
