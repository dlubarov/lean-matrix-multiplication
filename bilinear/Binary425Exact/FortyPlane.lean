import Binary425Exact.FortyShort

/-!
# Equations required by a codimension-one or codimension-two projection

A projected basis with at least 28 elements leaves room to delete at most
12 positions. If two equations vanish on the basis, their three nonzero
combinations count at most 24 deletions with multiplicity. Two equations
of weight at least ten and a third of weight at least six cannot fit.
-/

set_option autoImplicit false
noncomputable section
namespace FortyPlane425
open Module Projection425 Forty425 FortyCode425 FortyWeight425 FortyShort425 TruthBits425

variable {n : ℕ}

def avoids (b : Fin n → Index) (x : ℕ) := ∀ i, x.testBit (b i).val = false

theorem avoids.union {b : Fin n → Index} {x y : ℕ} (h : avoids b x) (k : avoids b y) :
    avoids b (x ||| y) := fun i => by rw [Nat.testBit_or,h i,k i]; rfl

theorem avoids_xor {b : Fin n → Index} {x y : ℕ} (h : avoids b x) (k : avoids b y) :
    avoids b (x ^^^ y) := fun i => by rw [Nat.testBit_xor,h i,k i]; rfl

theorem bound (φ : Dual F V) : mask φ < 2^40 := by
  unfold mask
  generalize List.finRange 12 = l
  induction l with
  | nil => rw [encode]; decide
  | cons j l ih =>
    rw [encode]
    split
    · exact ih
    exact Nat.xor_lt_two_pow ((show ∀ j : Slot, row j < 2^40 by decide +kernel) j) ih

theorem mask_add (φ ψ : Dual F V) : mask (φ+ψ) = mask φ ^^^ mask ψ := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases h : i < 40
  · have e : get i (mask (φ+ψ)) = get i (mask φ ^^^ mask ψ) := by
      rw [TruthBits425.xor,mask_bit (φ+ψ) ⟨i,h⟩,mask_bit φ ⟨i,h⟩,mask_bit ψ ⟨i,h⟩]
      rfl
    exact (show Function.Injective bit from by
      intro a b; cases a <;> cases b <;> decide) e
  · have m : (2:ℕ)^40 ≤ 2^i := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.testBit_lt_two_pow ((bound _).trans_le m),
      Nat.testBit_lt_two_pow ((Nat.xor_lt_two_pow (bound _) (bound _)).trans_le m)]

def equations (b : Fin n → Index) (k : ℕ) :=
  ∃ s : Submodule F V, finrank F s + k ≤ 12 ∧ ∀ i, label (point (b i)).2 ∈ s

theorem nonzero_masks {b : Fin n → Index} {k : ℕ} (h : equations b k) :
    ∃ u : Fin k → Dual F V, Function.Injective u ∧
      ∀ i, mask (u i) ≠ 0 ∧ avoids b (mask (u i)) := by
  obtain ⟨s,r,m⟩ := h
  have dim : k ≤ finrank F s.dualAnnihilator := by
    have t := Subspace.finrank_add_finrank_dualAnnihilator_eq s
    rw [show finrank F V = 12 by simp [V,Slot]] at t
    omega
  obtain ⟨u,v⟩ := exists_linearIndependent_of_le_finrank dim
  refine ⟨fun i => u i,fun _ _ e => v.injective (Subtype.ext e),fun i => ⟨?_,?_⟩⟩
  · intro e
    exact v.ne_zero i (Subtype.ext (injective (e.trans mask_zero.symm)))
  · intro j
    have e := (mask_bit (u i) (b j)).trans ((Submodule.mem_dualAnnihilator _).mp
      (u i).property _ (m j))
    exact (show ∀ t : Bool, bit t = 0 → t = false by decide) _ e

theorem line_case {b : Fin n → Index} (inj : Function.Injective b) (len : 30 ≤ n)
    (h : equations b 1) : ∃ x ∈ lines, avoids b x := by
  obtain ⟨u,_,m⟩ := nonzero_masks h
  have w := capacity b inj _ (m 0).2
  exact ⟨_,short _ (m 0).1 (by omega),(m 0).2⟩

theorem plane_case {b : Fin n → Index} (inj : Function.Injective b) (len : 28 ≤ n)
    (h : equations b 2) :
    ∃ x ∈ singles, ∃ y ∈ singles, x ≠ y ∧ avoids b (x ||| y) := by
  obtain ⟨u,j,m⟩ := nonzero_masks h
  let φ := u 0
  let ψ := u 1
  obtain ⟨nx,hx⟩ := m 0
  obtain ⟨ny,hy⟩ := m 1
  have xy : mask φ ≠ mask ψ := fun e => (by decide : (0 : Fin 2) ≠ 1) (j (injective e))
  have nz : mask (φ+ψ) ≠ 0 := by
    intro e
    have s : φ+ψ = 0 := injective (e.trans mask_zero.symm)
    exact xy (congrArg mask (add_left_cancel (s.trans (ZModModule.add_self φ).symm)).symm)
  have xz : mask φ ≠ mask (φ+ψ) := by
    intro e
    have z : ψ = 0 := add_left_cancel ((injective e).symm.trans (add_zero φ).symm)
    exact ny ((congrArg mask z).trans mask_zero)
  have yz : mask ψ ≠ mask (φ+ψ) := by
    intro e
    have z : φ = 0 := add_right_cancel ((injective e).symm.trans (zero_add ψ).symm)
    exact nx ((congrArg mask z).trans mask_zero)
  have hz : avoids b (mask (φ+ψ)) := by rw [mask_add]; exact avoids_xor hx hy
  have small := capacity b inj _ (hx.union hy)
  have t := twice (mask φ) (mask ψ)
  rw [← mask_add] at t
  change n + weight (mask φ ||| mask ψ) ≤ 40 at small
  rcases gap φ nx with a|a <;> rcases gap ψ ny with c|c <;>
    rcases gap (φ+ψ) nz with d|d
  all_goals
    first
    | exact ⟨_,a.2,_,c.2,xy,hx.union hy⟩
    | exact ⟨_,a.2,_,d.2,xz,hx.union hz⟩
    | exact ⟨_,c.2,_,d.2,yz,hy.union hz⟩
    | omega

end FortyPlane425
end
