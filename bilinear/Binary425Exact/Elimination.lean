import Binary425Exact.CrossRows

/-!
# Residual rows of the extra positions

A zero row would give a linear dependence among raw products. Equal
rows on different extra positions force both rows to be simple, with
the same nonzero right factor and the same left plane.
-/

set_option autoImplicit false
noncomputable section
namespace Elimination425
open Projection425 Minimal425 CrossRows425
open scoped Classical

variable {J : Type} [Fintype J] {a : J → Input} {b : J → Other} {p : J → Z}
variable {n : ℕ} (C : Chart a b n)

theorem pivot (u : Input) (h : Full u) : ∃ i k, minor u i k = 1 := by
  obtain ⟨hx,hy,hz⟩ := h
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
  have one : x u 0 i = 1 := (ResidualLine425.binary _).resolve_left hi
  by_contra! bad
  have eq (k) : x u 1 k = x u 0 k * x u 1 i := by
    have e := (ResidualLine425.binary _).resolve_right (bad i k)
    rwa [minor,one,one_mul,sub_eq_zero] at e
  rcases ResidualLine425.binary (x u 1 i) with zero|nz
  · apply hy
    funext k
    change x u 1 k = 0
    rw [eq k,zero,mul_zero]
  · apply hz
    funext k
    change x u 0 k + x u 1 k = 0
    rw [eq k,nz,mul_one,ZModModule.add_self]

theorem faithful (u : Input) (hu : Full u) (v : Other) (zero : row u v = 0) : v = 0 := by
  obtain ⟨i,k,h⟩ := pivot u hu
  apply LinearMap.ext
  apply linear_zero
  intro l j
  have e : minor u i k * y v l j = 0 := congrFun zero (i,k,l,j)
  rwa [h,one_mul] at e

def weights (j s : J) : F :=
  (if s = j then 1 else 0) + ∑ r, if s = C.f r then C.coeff r j else 0

theorem sum_weights {V : Type} [AddCommGroup V] [Module F V] (j : J) (g : J → V) :
    ∑ s, weights C j s • g s = g j + ∑ i, C.coeff i j • g (C.f i) := by
  simp only [weights,add_smul,Finset.sum_add_distrib,Finset.sum_smul]
  conv_lhs => rhs; rw [Finset.sum_comm]
  simp [ite_smul]

theorem away (j s : J) (hs : outside C s) : weights C j s = if s = j then 1 else 0 := by
  simp [weights,hs.2]

theorem support (j : J) (hj : outside C j) : ∀ s, weights C j s ≠ 0 → Full (a s) := by
  intro s nz
  by_cases h : Full (a s)
  · exact h
  have ne : s ≠ j := fun e => h (e.symm ▸ hj.1)
  have off (r : Fin n) : s ≠ C.f r := fun e => h (e.symm ▸ C.pivot r)
  exact False.elim (nz (by simp [weights,ne,off]))

theorem weighted (j : J) :
    ∑ s, weights C j s • row (a s) (b s) = reduced C j :=
  sum_weights C j (fun s => row (a s) (b s))

theorem detect_left (r : Fin n) (j k : J) (eq : reduced C j = reduced C k) :
    C.coeff r j • (a j + a (C.f r)) = C.coeff r k • (a k + a (C.f r)) := by
  rw [← sub_eq_zero]
  apply LinearMap.ext
  apply linear_zero
  intro i l
  obtain ⟨ψ,h⟩ := detect C r l i
  have e := congrArg ψ eq
  rw [h,h] at e
  exact sub_eq_zero.mpr e

theorem same_left (j k : J) (eq : reduced C j = reduced C k) (same : a j = a k) :
    ∀ s, (weights C j + weights C k) s ≠ 0 → a s = a j := by
  intro s h
  by_contra bad
  have nj : s ≠ j := fun e => bad (congrArg a e)
  have nk : s ≠ k := fun e => bad ((congrArg a e).trans same.symm)
  have co (r : Fin n) (hs : s = C.f r) : C.coeff r j = C.coeff r k := by
    have e := detect_left C r j k eq
    rw [← same,← hs] at e
    have nz : a j + a s ≠ 0 := by
      intro z
      exact bad (add_left_cancel (z.trans (ZModModule.add_self _).symm))
    rcases ResidualLine425.binary (C.coeff r j) with l|l <;>
      rcases ResidualLine425.binary (C.coeff r k) with r'|r'
    · exact l.trans r'.symm
    · rw [l,r',zero_smul,one_smul] at e
      exact False.elim (nz e.symm)
    · rw [l,r',one_smul,zero_smul] at e
      exact False.elim (nz e)
    · exact l.trans r'.symm
  apply h
  rw [Pi.add_apply,weights,weights,ite_eq_right nj,ite_eq_right nk,zero_add,zero_add]
  have e : (∑ r, if s = C.f r then C.coeff r j else 0) =
      ∑ r, if s = C.f r then C.coeff r k else 0 := by
    apply Finset.sum_congr rfl
    intro r _
    by_cases m : s = C.f r
    · rw [co r m]
    · rw [ite_eq_right m,ite_eq_right m]
  rw [e,ZModModule.add_self]

def combineRight (b : J → Other) (w : J → F) := ∑ s, w s • b s

theorem on_label (w : J → F) (u : Input) (fixed : ∀ s, w s ≠ 0 → a s = u) :
    row u (combineRight b w) = ∑ s, w s • row (a s) (b s) ∧
    ∀ A B, u A * combineRight b w B = ∑ s, w s * (a s A * b s B) := by
  constructor
  · rw [combineRight,map_sum]
    apply Finset.sum_congr rfl
    intro s _
    by_cases h : w s = 0
    · simp [h]
    rw [map_smul,fixed s h]
  · intro A B
    simp only [combineRight,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro s _
    by_cases h : w s = 0
    · simp [h]
    rw [fixed s h,mul_left_comm]

theorem independent (form : Formula a b p) (len : Fintype.card J = 32)
    (w : J → F) (u : Input) (full : Full u) (fixed : ∀ s, w s ≠ 0 → a s = u)
    (zero : ∑ s, w s • row (a s) (b s) = 0) : w = 0 := by
  obtain ⟨e,h⟩ := on_label (b:=b) w u fixed
  have z := faithful u full _ (e.trans zero)
  apply irredundant a b p form len
  intro A B
  rw [← h A B,z,LinearMap.zero_apply,mul_zero]

theorem different (form : Formula a b p) (len : Fintype.card J = 32)
    (j k : J) (hj : outside C j) (ne : j ≠ k) (eq : reduced C j = reduced C k) :
    a j ≠ a k := by
  intro same
  have zero := independent form len _ (a j) hj.1 (same_left C j k eq same) (by
    simp only [Pi.add_apply,add_smul,Finset.sum_add_distrib,weighted,eq,ZModModule.add_self])
  have h := congrFun zero j
  rw [Pi.add_apply,away C j j hj,away C k j hj,ite_eq_left rfl,ite_eq_right ne,add_zero] at h
  exact one_ne_zero h

theorem label (j : J) (h : ∀ r, C.coeff r j • (a j + a (C.f r)) = 0) :
    ∀ s, weights C j s ≠ 0 → a s = a j := by
  intro s nz
  by_contra bad
  have nj : s ≠ j := fun e => bad (congrArg a e)
  have z (r : Fin n) : (if s = C.f r then C.coeff r j else 0) = 0 := by
    split
    next hs =>
      rcases smul_eq_zero.mp (h r) with e|e
      · exact e
      · rw [← hs] at e
        exact False.elim (bad (add_left_cancel (e.trans (ZModModule.add_self _).symm)))
    next => rfl
  exact nz (by simp [weights,nj,z])

theorem nonzero (form : Formula a b p) (len : Fintype.card J = 32)
    (j : J) (hj : outside C j) : reduced C j ≠ 0 := by
  intro eq
  have h (r) : C.coeff r j • (a j + a (C.f r)) = 0 := by
    apply LinearMap.ext
    apply linear_zero
    intro i l
    obtain ⟨ψ,m⟩ := detect C r l i
    exact (m j).symm.trans (by rw [eq,map_zero])
  have e := independent form len _ _ hj.1 (label C j h) ((weighted C j).trans eq)
  have v := congrFun e j
  rw [away C j j hj,ite_eq_left rfl] at v
  exact one_ne_zero v

theorem simple (form : Formula a b p) (len : Fintype.card J = 32)
    (j k : J) (hj : outside C j) (ne : j ≠ k) (eq : reduced C j = reduced C k) :
    ∀ s, weights C j s ≠ 0 → a s = a j := by
  apply label C j
  intro r
  have e := detect_left C r j k eq
  rcases ResidualLine425.binary (C.coeff r j) with zero|one
  · rw [zero,zero_smul]
  rw [e]
  rcases ResidualLine425.binary (C.coeff r k) with z|o
  · rw [z,zero_smul]
  rw [one,o,one_smul,one_smul] at e
  exact False.elim (different C form len j k hj ne eq (add_right_cancel e))

end Elimination425
end
