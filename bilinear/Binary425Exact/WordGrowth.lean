import Binary425Exact.Directions
import Binary425Exact.FirstProduct

/-!
# The second product has dimension between 20 and 22

The map Q takes the twenty square products to the matrix units. This
single condition gives the independent square products needed for the
expansion argument. The equality case produces both a multiplier and
the colon condition used in the cubic reduction.
-/

noncomputable section
namespace WordGrowth425
open Module Binary425 Binary425.Growth Directions425 FirstProduct425

variable {K S : Type} [Field K]
variable {Y : Fin 4 → S → K} {B : Fin 5 → S → K}

theorem product_eq (Y : Fin 4 → S → K) (B : Fin 5 → S → K) :
    products Y B = act Y (words ⊥ B) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨⟨i,j⟩,rfl⟩
    exact act_mem Y _ i (words_mem B ⊥ j)
  · apply act_le.mpr
    intro i
    have h : words ⊥ B ≤ (products Y B).comap (times (Y i)) := by
      refine sup_le bot_le (Submodule.span_le.mpr ?_)
      rintro _ ⟨j,rfl⟩
      exact FirstProduct425.mul_mem Y B i j
    exact fun _ m => h m

def second (Y : Fin 4 → S → K) (B : Fin 5 → S → K) :=
  act Y (products Y B)

theorem square_mem (Y : Fin 4 → S → K) (B : Fin 5 → S → K) (i j) :
    Y i ^ 2 * B j ∈ second Y B := by
  rw [sq,mul_assoc]
  exact act_mem Y _ i (FirstProduct425.mul_mem Y B i j)

variable [Fintype S]
variable {Q : (S → K) →ₗ[K] Out20 K}

theorem room (paid : ∀ i j, Q (Y i^2 * B j) = Pi.single (i,j) 1)
    (T : Submodule K (S → K)) (h : ∀ i j, Y i^2 * B j ∈ T) :
    20 + finrank K (T ⊓ Q.ker : Submodule K (S → K)) = finrank K T := by
  have sur : Function.Surjective (Q.domRestrict T) := by
    apply single_surjective
    rintro ⟨i,j⟩
    exact ⟨⟨_,h i j⟩,paid i j⟩
  simpa only [Fintype.card_prod,Fintype.card_fin] using room_for_output Q T sur

theorem five (paid : ∀ i j, Q (Y i^2 * B j) = Pi.single (i,j) 1) :
    finrank K (words ⊥ B) = 5 := by
  have lo := words_dim (D:=⊥) (by simp) paid
  simpa using le_antisymm (words_upper B) (by simpa using lo)

theorem square_bound [CharP K 2] (paid : ∀ i j, Q (Y i^2 * B j) = Pi.single (i,j) 1)
    {a b c : K} (nz : ∀ i, pivot Y a b c i ≠ 0) :
    let u := pivot Y a b c
    20 ≤ finrank K (Expansion425.squares (words ⊥ B)
      (times (Y 1/u)) (times (Y 2/u)) (times (Y 3/u))) := by
  intro u
  let V := words ⊥ B
  let A := Expansion425.squares V (times (Y 1/u)) (times (Y 2/u)) (times (Y 3/u))
  let T := A.map (times (u^2))
  have inc : V ≤ A := le_sup_left.trans (le_sup_left.trans le_sup_left)
  have lower (i j) : Y i^2 * B j ∈ T := by
    have h (l : Fin 4) (m : (V.map (times (Y l/u))).map (times (Y l/u)) ≤ A) :
        Y l^2 * B j ∈ T := by
      refine ⟨_,m ⟨_,⟨B j,words_mem B ⊥ j,rfl⟩,rfl⟩,?_⟩
      change u^2 * (Y l/u * (Y l/u * B j)) = _
      rw [← mul_assoc (Y l/u),← sq,cancel_square nz]
    have e₁ := h 1 (le_sup_right.trans (le_sup_left.trans le_sup_left))
    have e₂ := h 2 (le_sup_right.trans le_sup_left)
    have e₃ := h 3 le_sup_right
    fin_cases i
    · have m : u^2 * B j ∈ T := ⟨_,inc (words_mem B ⊥ j),rfl⟩
      rw [pivot_sq,add_mul,add_mul,add_mul,smul_mul_assoc,smul_mul_assoc,smul_mul_assoc] at m
      exact (T.add_mem_iff_left (T.smul_mem (a^2) e₁)).mp
        ((T.add_mem_iff_left (T.smul_mem (b^2) e₂)).mp
          ((T.add_mem_iff_left (T.smul_mem (c^2) e₃)).mp m))
    · exact e₁
    · exact e₂
    · exact e₃
  have eq := room paid T lower
  have up : finrank K T ≤ finrank K A := by
    unfold T
    rw [← LinearMap.range_domRestrict]
    exact LinearMap.finrank_range_le _
  change 20 ≤ finrank K A
  omega

/-- No choice of a generating hyperplane is assumed. -/
theorem bounds [Infinite K] [CharP K 2]
    (active : ∀ s, ∃ i, Y i s ≠ 0)
    (paid : ∀ i j, Q (Y i^2 * B j) = Pi.single (i,j) 1)
    (dim : finrank K (products Y B) = 12) :
    20 + finrank K (second Y B ⊓ Q.ker : Submodule K (S → K)) = finrank K (second Y B) ∧
    finrank K (second Y B) ≤ 22 ∧
    (finrank K (second Y B) = 22 → Scaled Y (words ⊥ B)) := by
  obtain ⟨a,b,c,nz⟩ := pivot_exists Y active
  refine ⟨room paid _ (square_mem Y B),?_⟩
  rw [product_eq] at dim
  unfold second
  rw [product_eq]
  exact (initial nz).upper _ (five paid) dim (square_bound paid nz)

end WordGrowth425
end
