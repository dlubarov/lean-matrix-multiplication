import Binary425Exact.Elimination

/-!
# Counting different nonzero residual rows

If two extra rows coincide, they give two products with the same
right factor and the same left plane. Cleanliness forces their sum
to have a full left factor. A fixed plane has only three possible
nonzero first columns, so four equal rows are impossible. The
common-right-factor exclusion then separates all the rows.
-/

set_option autoImplicit false
noncomputable section
namespace EqualRows425
open Projection425 Minimal425 CrossRows425 Elimination425
open scoped Classical

variable {J : Type} [Fintype J] {a : J → Input} {b : J → Other} {p : J → Z}
variable {n : ℕ} (C : Chart a b n)

def Available (a : J → Input) (b : J → Other) (u : Input) (v : Other) : Prop :=
  ∃ z : J → F, ∀ A B, u A * v B = ∑ s, z s * (a s A * b s B)

def NoPair (a : J → Input) (b : J → Other) : Prop :=
  ∀ (u v : Input) (w : Other), w ≠ 0 → Full u → Full v → Full (u + v) →
    Available a b u w → Available a b v w → False

theorem factors (u v : Input) (w z : Other) (hu : Full u) (nw : w ≠ 0)
    (eq : row u w = row v z) :
    w = z ∧ ∀ i k, minor u i k = minor v i k := by
  obtain ⟨i,k,m⟩ := pivot u hu
  obtain ⟨l,j,h⟩ : ∃ l j, y w l j ≠ 0 := by
    by_contra! bad
    exact nw (LinearMap.ext (linear_zero _ bad))
  have e (r s d t) : minor u r s * y w d t = minor v r s * y z d t :=
    congrFun eq (r,s,d,t)
  have f := e i k l j
  rw [m,one_mul] at f
  have m' : minor v i k = 1 := by
    apply (ResidualLine425.binary _).resolve_left
    intro zero
    exact h (f.trans (by rw [zero,zero_mul]))
  have r : w = z := by
    rw [← sub_eq_zero]
    apply LinearMap.ext
    apply linear_zero
    intro d t
    have g := e i k d t
    rw [m,m',one_mul,one_mul] at g
    exact sub_eq_zero.mpr g
  subst z
  exact ⟨rfl,fun r s => mul_right_cancel₀ h (e r s l j)⟩

theorem collision (form : Formula a b p) (len : Fintype.card J = 32) (clean : Clean a b)
    (j k : J) (hj : outside C j) (hk : outside C k) (ne : j ≠ k)
    (eq : reduced C j = reduced C k) :
    (∀ i l, minor (a j) i l = minor (a k) i l) ∧ Full (a j + a k) ∧
    ∃ w, w ≠ 0 ∧ Available a b (a j) w ∧ Available a b (a k) w := by
  obtain ⟨rj,ej⟩ := on_label (b:=b) _ _ (simple C form len j k hj ne eq)
  obtain ⟨rk,ek⟩ := on_label (b:=b) _ _ (simple C form len k j hk ne.symm eq.symm)
  rw [weighted] at rj rk
  have nz : combineRight b (weights C j) ≠ 0 := by
    intro zero
    rw [zero,map_zero] at rj
    exact nonzero C form len j hj rj.symm
  obtain ⟨r,h⟩ := factors _ _ _ _ hj.1 nz (rj.trans (eq.trans rk.symm))
  rw [← r] at ek
  refine ⟨h,?_,_,nz,⟨_,ej⟩,⟨_,ek⟩⟩
  apply clean (weights C j + weights C k) _ (combineRight b (weights C j))
  · intro zero
    have g := congrFun zero j
    rw [Pi.add_apply,away C j j hj,away C k j hj,ite_eq_left rfl,ite_eq_right ne,add_zero] at g
    exact one_ne_zero g
  · intro s h
    by_cases z : weights C j s = 0
    · rw [Pi.add_apply,z,zero_add] at h
      exact support C k hk s h
    · exact support C j hj s z
  · intro A B
    simp only [LinearMap.add_apply,Pi.add_apply,add_mul,Finset.sum_add_distrib,ej A B,ek A B]

theorem distinct (form : Formula a b p) (len : Fintype.card J = 32) (clean : Clean a b)
    (noPair : NoPair a b) :
    Set.InjOn (reduced C) {j | outside C j} := by
  intro j hj k hk eq
  by_contra ne
  obtain ⟨_,full,w,nz,u,v⟩ := collision C form len clean j k hj hk ne eq
  exact noPair _ _ _ nz (show outside C j from hj).1 (show outside C k from hk).1 full u v

private theorem reconstruct (u : Input) (i k : Fin 4) (m : minor u i k = 1)
    (r : Fin 4) : x u 0 r = minor u r k * x u 0 i + minor u i r * x u 0 k := by
  calc
    _ = x u 0 r * minor u i k := by rw [m,mul_one]
    _ = _ := by unfold minor; ring

/-- Four extras require at least two different nonzero residual rows.
This step does not use the common-right-factor exclusion. -/
theorem two (form : Formula a b p) (len : Fintype.card J = 32) (clean : Clean a b)
    (many : 4 ≤ size (outside C)) :
    ∃ j k, outside C j ∧ outside C k ∧ reduced C j ≠ reduced C k := by
  let O := {s // outside C s}
  have lo : 4 ≤ Fintype.card O := many
  obtain ⟨s⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card O by omega)
  obtain ⟨i,k,m⟩ := pivot (a s.val) s.property.1
  by_contra! same
  have all (j : O) (r d : Fin 4) : minor (a s.val) r d = minor (a j.val) r d := by
    by_cases h : s.val = j.val
    · rw [h]
    exact (collision C form len clean _ _ s.property j.property h
      (same _ _ s.property j.property)).1 r d
  have unit (j : O) : minor (a j.val) i k = 1 := (all j i k).symm.trans m
  let P := {z : F × F // z ≠ 0}
  let f : O → P := fun j => ⟨(x (a j.val) 0 i,x (a j.val) 0 k),by
    intro z
    have u : x (a j.val) 0 i = 0 := congrArg Prod.fst z
    have v : x (a j.val) 0 k = 0 := congrArg Prod.snd z
    have d := unit j
    rw [minor,u,v,zero_mul,zero_mul,sub_zero] at d
    exact zero_ne_one d⟩
  have inj : Function.Injective f := by
    intro j l eq
    apply Subtype.ext
    by_contra ne
    have h := (collision C form len clean _ _ j.property l.property ne
      (same _ _ j.property l.property)).2.1
    have z := congrArg Subtype.val eq
    have e₁ : x (a j.val) 0 i = x (a l.val) 0 i := congrArg Prod.fst z
    have e₂ : x (a j.val) 0 k = x (a l.val) 0 k := congrArg Prod.snd z
    apply h.1
    funext r
    change x (a j.val) 0 r + x (a l.val) 0 r = 0
    have e : x (a j.val) 0 r = x (a l.val) 0 r := by
      rw [reconstruct _ i k (unit j) r,reconstruct _ i k (unit l) r,
        ← all j,← all j,← all l,← all l,e₁,e₂]
    rw [e,ZModModule.add_self]
  have bound := Fintype.card_le_of_injective f inj
  have small : Fintype.card P = 3 := by
    change Fintype.card {z : F × F // ¬ z = 0} = 3
    rw [Fintype.card_subtype_compl]
    simp [F,ZMod.card]
  omega

end EqualRows425
end
