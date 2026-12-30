import Binary425

/-!
# Splitting a relation on one binary left plane

Write x = (a,b) and y = (c,d) in an adapted basis. The vanishing of
both X columns in the linear case gives three weighted sum identities.
They would split the relation into relations with at most two labels.
The proof works for arbitrary T in a binary vector space.
-/

set_option autoImplicit false
namespace TwoLabels425

abbrev F := ZMod 2
abbrev Label := F × F × F × F

variable {J E : Type} [AddCommGroup E] [Module F E]

theorem binary (x : F) : x = 0 ∨ x = 1 := by
  revert x
  decide

theorem twice (v : E) : v + v = 0 := by
  have z : (1 : F) + 1 = 0 := by decide
  simpa only [add_smul,one_smul,zero_smul] using congrArg (fun t : F => t • v) z

/-- Isolate either fiber of a binary weight on a relation. -/
theorem fiber (S : Finset J) (T : J → E) (w : J → F)
    (rel : ∑ j ∈ S, T j = 0) (weighted : ∑ j ∈ S, w j • T j = 0) (k : F) :
    ∑ j ∈ S.filter (fun j => w j = k), T j = 0 := by
  rw [Finset.sum_filter]
  have aux (j : J) : (if w j = k then T j else 0) = w j • T j + (1+k) • T j := by
    rcases binary (w j) with h|h <;> rcases binary k with e|e <;>
      simp [h,e,show (1 : F) + 1 = 0 by decide,twice]
  simp_rw [aux]
  rw [Finset.sum_add_distrib,weighted,← Finset.smul_sum,rel,smul_zero,zero_add]

/-- On each fiber with fixed first column there are at most two labels. -/
theorem fixed (b c d : F) (det : 0*d - b*c = 1) :
    ((0,b,c,d) : Label) = (0,1,1,0) ∨ ((0,b,c,d) : Label) = (0,1,1,1) := by
  revert b c d
  decide

/-- The case v = 0, so the second coordinate of x also has zero sum. -/
theorem fixedSecond (b c d : F) (det : 1*d - b*c = 1) :
    ((1,b,c,d) : Label) = (1,b,0,1) ∨ ((1,b,c,d) : Label) = (1,b,1,1+b) := by
  revert b c d
  decide

/-- If v is the second basis vector, then c+e*b is constant on a fiber. -/
theorem sliced (b c d e k : F) (det : 1*d - b*c = 1) (h : c + e*b = k) :
    ((1,b,c,d) : Label) = (1,0,k,1) ∨ ((1,b,c,d) : Label) = (1,1,k+e,1+(k+e)) := by
  revert b c d e k
  decide

/-- If no nonempty relation uses at most two labels, the three
coordinate identities of Section 14 force S to be empty. -/
theorem split (S : Finset J) (T : J → E) (a b c d : J → F)
    (det : ∀ j ∈ S, a j*d j - b j*c j = 1)
    (small : ∀ U : Finset J, U ⊆ S → ∑ j ∈ U, T j = 0 → ∀ l m : Label,
      (∀ j ∈ U, (a j,b j,c j,d j) = l ∨ (a j,b j,c j,d j) = m) → U = ∅)
    (rel : ∑ j ∈ S, T j = 0)
    (ha : ∑ j ∈ S, a j • T j = 0)
    (γ : E) (v e : F)
    (hb : ∑ j ∈ S, b j • T j = v • γ)
    (hc : ∑ j ∈ S, c j • T j = e • γ) :
    S = ∅ := by
  have noZero : S.filter (fun j => a j = 0) = ∅ := by
    apply small _ (Finset.filter_subset _ _) (fiber S T a rel ha 0) (0,1,1,0) (0,1,1,1)
    intro j hj
    obtain ⟨hs,hz⟩ := Finset.mem_filter.mp hj
    have h := det j hs
    rw [hz] at h ⊢
    exact fixed _ _ _ h
  have one (j : J) (hs : j ∈ S) : a j = 1 := by
    apply (binary _).resolve_left
    intro hz
    have this : j ∈ S.filter (fun i => a i = 0) := Finset.mem_filter.mpr ⟨hs,hz⟩
    rw [noZero] at this
    exact Finset.notMem_empty _ this
  apply Finset.eq_empty_of_forall_notMem
  intro i hi
  rcases binary v with h|h
  · rw [h,zero_smul] at hb
    have empty : S.filter (fun j => b j = b i) = ∅ := by
      apply small _ (Finset.filter_subset _ _) (fiber S T b rel hb (b i))
        (1,b i,0,1) (1,b i,1,1+b i)
      intro j hj
      obtain ⟨hs,he⟩ := Finset.mem_filter.mp hj
      have hd := det j hs
      rw [one j hs,he] at hd ⊢
      exact fixedSecond _ _ _ hd
    have bad : i ∈ S.filter (fun j => b j = b i) := Finset.mem_filter.mpr ⟨hi,rfl⟩
    rw [empty] at bad
    exact Finset.notMem_empty _ bad
  · rw [h,one_smul] at hb
    let w := fun j => c j + e * b j
    have hw : ∑ j ∈ S, w j • T j = 0 := by
      simp only [w,add_smul,mul_smul,Finset.sum_add_distrib,← Finset.smul_sum,hc,hb,twice]
    have empty : S.filter (fun j => w j = w i) = ∅ := by
      apply small _ (Finset.filter_subset _ _) (fiber S T w rel hw (w i))
        (1,0,w i,1) (1,1,w i+e,1+(w i+e))
      intro j hj
      obtain ⟨hs,he⟩ := Finset.mem_filter.mp hj
      have hd := det j hs
      rw [one j hs] at hd ⊢
      exact sliced _ _ _ e (w i) hd he
    have bad : i ∈ S.filter (fun j => w j = w i) := Finset.mem_filter.mpr ⟨hi,rfl⟩
    rw [empty] at bad
    exact Finset.notMem_empty _ bad

/-- Coefficient comparison after applying Φ to the two wedge
identities. Take g₁ = 0 for a constant column, or γ₃ = 0 for a linear
column. The arguments p, M, N, q here already include multiplication by Φ.
Each of x,y represents a single coordinate of the two left columns. -/
theorem coefficients (S : Finset J) (T p M N q : J → E)
    (x y g₀ g₁ : J → F) (γ₀ γ₁ γ₂ γ₃ : E)
    (h₀ : ∀ j, p j = g₀ j • γ₀)
    (h₁ : ∀ j, M j + T j = g₀ j • γ₁ + g₁ j • γ₀)
    (h₂ : ∀ j, N j + T j = g₀ j • γ₂ + g₁ j • γ₁)
    (h₃ : ∀ j, q j = g₀ j • γ₃ + g₁ j • γ₂)
    (u : ∑ j ∈ S, (x j • N j + y j • p j) = 0)
    (v : ∑ j ∈ S, (y j • M j + x j • q j) = 0) :
    (∑ j ∈ S, x j • T j =
      (∑ j ∈ S, x j * g₀ j) • γ₂ + (∑ j ∈ S, x j * g₁ j) • γ₁ +
      (∑ j ∈ S, y j * g₀ j) • γ₀) ∧
    (∑ j ∈ S, y j • T j =
      (∑ j ∈ S, y j * g₀ j) • γ₁ + (∑ j ∈ S, y j * g₁ j) • γ₀ +
      ((∑ j ∈ S, x j * g₀ j) • γ₃ + (∑ j ∈ S, x j * g₁ j) • γ₂)) := by
  constructor
  · rw [← zero_add (∑ j ∈ S, x j • T j),← u]
    simp only [Finset.sum_smul,mul_smul,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [add_right_comm,← smul_add,h₂,h₀,smul_add]
  · rw [← zero_add (∑ j ∈ S, y j • T j),← v]
    simp only [Finset.sum_smul,mul_smul,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [add_right_comm,← smul_add,h₁,h₃,smul_add,smul_add]

/-- In a basis with Y'₀ vertical, vanishing of X₀ and X₁ forces
the empty relation. The three weighted sums used in split are now
conclusions of the coefficient calculation. -/
theorem injective_at_zero (S : Finset J) (T p M N q : J → E)
    (a b c d g₀ g₁ : J → F) (γ₀ γ₁ γ₂ : E)
    (det : ∀ j ∈ S, a j*d j - b j*c j = 1)
    (small : ∀ U : Finset J, U ⊆ S → ∑ j ∈ U, T j = 0 → ∀ l m : Label,
      (∀ j ∈ U, (a j,b j,c j,d j) = l ∨ (a j,b j,c j,d j) = m) → U = ∅)
    (rel : ∑ j ∈ S, T j = 0)
    (h₀ : ∀ j, p j = g₀ j • γ₀)
    (h₁ : ∀ j, M j + T j = g₀ j • γ₁ + g₁ j • γ₀)
    (h₂ : ∀ j, N j + T j = g₀ j • γ₂ + g₁ j • γ₁)
    (h₃ : ∀ j, q j = g₁ j • γ₂)
    (ua : ∑ j ∈ S, (a j • N j + c j • p j) = 0)
    (va : ∑ j ∈ S, (c j • M j + a j • q j) = 0)
    (ub : ∑ j ∈ S, (b j • N j + d j • p j) = 0)
    (vb : ∑ j ∈ S, (d j • M j + b j • q j) = 0)
    (a₀ : ∑ j ∈ S, a j * g₀ j = 0) (a₁ : ∑ j ∈ S, a j * g₁ j = 0)
    (b₀ : ∑ j ∈ S, b j * g₀ j = 0) (b₁ : ∑ j ∈ S, b j * g₁ j = 0)
    (c₀ : ∑ j ∈ S, c j * g₀ j = 0) : S = ∅ := by
  have top (j : J) : q j = g₀ j • (0 : E) + g₁ j • γ₂ := by simp [h₃]
  obtain ⟨ha,hc⟩ := coefficients S T p M N q a c g₀ g₁ γ₀ γ₁ γ₂ 0 h₀ h₁ h₂ top ua va
  obtain ⟨hb,_⟩ := coefficients S T p M N q b d g₀ g₁ γ₀ γ₁ γ₂ 0 h₀ h₁ h₂ top ub vb
  simp only [a₀,a₁,b₀,b₁,c₀,zero_smul,zero_add,add_zero] at ha hb hc
  exact split S T a b c d det small rel ha γ₀ _ _ hb hc

end TwoLabels425
