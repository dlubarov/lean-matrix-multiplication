import Binary425Exact.Projection
import Binary425Exact.Ring425

/-!
# Bilinear rank and reduction modulo two

The rank over the two-element field is 32 or 33. It is 33 exactly when
there is no complete defect space of dimension 12. The latter exclusion
is the computer-assisted part of the paper and remains an explicit condition.

The same lower bound transfers to every commutative ring with a homomorphism
to the binary field, in particular the integers.
-/

namespace Binary425Exact

abbrev F := ZMod 2

/-- A formula with separated linear forms on the two inputs. -/
def HasFormula (S : Type) [CommRing S] (n : ℕ) : Prop :=
  ∃ (a : Fin n → Matrix (Fin 4) (Fin 2) S →ₗ[S] S)
    (b : Fin n → Matrix (Fin 2) (Fin 5) S →ₗ[S] S)
    (p : Fin n → Matrix (Fin 4) (Fin 5) S),
    ∀ A B, A * B = ∑ i, (a i A * b i B) • p i

variable {S : Type} [CommRing S]

private def signedForm {m n : Type} [Fintype m] [Fintype n] (c : m × n → ℤ) :
    Matrix m n S →ₗ[S] S where
  toFun A := ∑ i : m × n, c i • A i.1 i.2
  map_add' A B := by simp [smul_add, Finset.sum_add_distrib]
  map_smul' r A := by
    simp only [Matrix.smul_apply, RingHom.id_apply, Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => smul_comm _ _ _

/-- The universal signed construction in the same model as the lower bound. -/
theorem upper (S : Type) [CommRing S] : HasFormula S 33 := by
  obtain ⟨a,b,p,_,formula⟩ := Ring425.matrix_multiplication
  refine ⟨fun t => signedForm (a t), fun t => signedForm (b t),
    fun t => Matrix.of fun i j => (p t i j : S), ?_⟩
  intro A B
  ext u v
  rw [formula S A B u v, Matrix.sum_apply]
  apply Finset.sum_congr rfl
  intro t _
  simp only [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, zsmul_eq_mul]
  rw [mul_comm (p t u v : S)]
  simp [signedForm, zsmul_eq_mul]

/-- Minimum number of products. The set is nonempty by `upper`. -/
noncomputable def rank (S : Type) [CommRing S] : ℕ := sInf {n | HasFormula S n}

theorem realizes (S : Type) [CommRing S] : HasFormula S (rank S) :=
  Nat.sInf_mem (s := {n | HasFormula S n}) ⟨33, upper S⟩

theorem rank_le {n : ℕ} (h : HasFormula S n) : rank S ≤ n :=
  Nat.sInf_le (s := {n | HasFormula S n}) h

private def reduceForm {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (φ : S →+* F) (a : Matrix m n S →ₗ[S] S) : Matrix m n F →ₗ[F] F where
  toFun A := ∑ i, ∑ j, A i j * φ (a (Matrix.single i j 1))
  map_add' A B := by simp [add_mul, Finset.sum_add_distrib]
  map_smul' r A := by simp [Finset.mul_sum, mul_assoc]

private theorem reduce_single {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (φ : S →+* F) (a : Matrix m n S →ₗ[S] S) (i : m) (j : n) :
    reduceForm φ a (Matrix.single i j 1) = φ (a (Matrix.single i j 1)) := by
  simp [reduceForm, Matrix.single_apply, ite_and, ite_mul]

/-- Apply the homomorphism to the identities on pairs of matrix units.
Surjectivity is unnecessary. -/
theorem reduce {n : ℕ} (φ : S →+* F) (h : HasFormula S n) : HasFormula F n := by
  obtain ⟨a,b,p,formula⟩ := h
  refine ⟨fun t => reduceForm φ (a t), fun t => reduceForm φ (b t),
    fun t => (p t).map φ, Projection425.extend_basis _ _ _ ?_⟩
  intro i k l j
  ext u v
  have eq := congrArg (fun M => φ (M u v))
    (formula (Matrix.single i k 1) (Matrix.single l j 1))
  simpa only [reduce_single, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.map_apply, Matrix.mul_apply, Matrix.single_apply, map_sum, map_mul,
    apply_ite φ, map_zero, map_one] using eq

theorem rank_mono (φ : S →+* F) : rank F ≤ rank S :=
  rank_le (reduce φ (realizes S))

/-- The unconditional, fully formalized binary bounds. -/
theorem binary_bounds : 32 ≤ rank F ∧ rank F ≤ 33 := by
  obtain ⟨a,b,p,h⟩ := realizes F
  exact ⟨by simpa using Binary425.matrix_multiplication a b p h, rank_le (upper F)⟩

/-- The exact step still needed for the binary lower bound of 33. -/
theorem rank_eq_33_iff :
    rank F = 33 ↔ ¬ ∃ W : Projection425.Space,
      Module.finrank F W = 12 ∧ Projection425.Complete W := by
  rw [← Projection425.rank32_iff]
  change rank F = 33 ↔ ¬ HasFormula F 32
  have ⟨lo,hi⟩ := binary_bounds
  constructor
  · intro e h
    have := rank_le h
    omega
  · intro h
    have ne : rank F ≠ 32 := fun e => h (e ▸ realizes F)
    omega

theorem integer_bounds : 32 ≤ rank F ∧ rank F ≤ rank ℤ ∧ rank ℤ ≤ 33 :=
  ⟨binary_bounds.1, rank_mono (Int.castRingHom F), rank_le (upper ℤ)⟩

theorem integer_of_binary (h : rank F = 33) : rank ℤ = 33 := by
  have ⟨_,lo,hi⟩ := integer_bounds
  omega

end Binary425Exact
