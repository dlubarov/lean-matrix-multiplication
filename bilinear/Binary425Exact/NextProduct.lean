import Binary425

/-!
# One more multiplication at equality

After dividing by a unit in the four-dimensional space, let the three
remaining generators act by a, b, c. Assume the first three generators
1, a, b already generate W from V. Directions425.Frame.generate supplies
that hypothesis in the application. The rank bound below is purely linear algebra.
-/
set_option autoImplicit false
namespace NextProduct425
open Module Binary425.Growth

variable {K E : Type} [Field K] [AddCommGroup E] [Module K E] [FiniteDimensional K E]

/-- Any subspace of the five-dimensional side expands by a factor
strictly greater than two under the four multipliers. The first
multiplier is 1 and the second is chosen for largest pair dimension. -/
theorem expand {V W : Submodule K E} {a b c : E →ₗ[K] E}
    (ab : Commute a b) (ac : Commute a c)
    (vw : V ≤ W) (va : V.map a ≤ W) (vb : V.map b ≤ W) (vc : V.map c ≤ W)
    (hb : finrank K (V ⊔ V.map b : Submodule K E) ≤ finrank K (V ⊔ V.map a : Submodule K E))
    (hc : finrank K (V ⊔ V.map c : Submodule K E) ≤ finrank K (V ⊔ V.map a : Submodule K E))
    (sq : 4 * finrank K V ≤ finrank K
      (W ⊔ (V.map a).map a ⊔ (V.map b).map b ⊔ (V.map c).map c : Submodule K E)) :
    29 * finrank K V ≤ 14 * finrank K W := by
  let A := V ⊔ V.map a
  have av : A = V ⊔ V.map a := rfl
  have aw : A ≤ W := sup_le vw va
  have first := bound vw va
  have second := bound aw (hits_first ab av vw vb).2
  have third := bound aw ((hits_first ac av vw vc).2.trans
    (le_sup_left (b:=W.map b)))
  have comparison := Submodule.finrank_mono (sup_le_sup
    (sup_le_sup (sup_le_sup (le_refl W) (Submodule.map_mono (f:=a) va))
      (Submodule.map_mono (f:=b) vb)) (Submodule.map_mono (f:=c) vc))
  have gain (f : E →ₗ[K] E) (vf : V.map f ≤ W) (T : Submodule K E) (wt : W ≤ T) :
      finrank K (T ⊔ (V.map f).map f : Submodule K E) + finrank K V ≤
      finrank K T + finrank K (V ⊔ V.map f : Submodule K E) := by
    have e := bound (le_sup_left (b:=V.map f) (a:=V)) (vf.trans wt)
    rw [Submodule.map_sup,← sup_assoc,sup_eq_left.mpr (vf.trans wt)] at e
    exact e
  have sa := gain a va W le_rfl
  have sb := gain b vb _ (le_sup_left (a:=W) (b:=(V.map a).map a))
  have sc := gain c vc _ ((le_sup_left (a:=W) (b:=(V.map a).map a)).trans
    (le_sup_left (b:=(V.map b).map b)))
  rw [av] at second third
  omega

/-- The dimension is at most 22. Equality forces a common vector for
all three operators, a nine-dimensional first pair span, and a tight
preimage equality identifying the colon space. -/
theorem upper {V W : Submodule K E} {a b c : E →ₗ[K] E}
    (ab : Commute a b) (ac : Commute a c) (bc : Commute b c)
    (dv : finrank K V = 5) (dw : finrank K W = 12)
    (gen : V ⊔ V.map a ⊔ V.map b = W) (extra : V.map c ≤ W)
    (order : finrank K (V ⊔ V.map b : Submodule K E) ≤ finrank K (V ⊔ V.map a : Submodule K E)) :
    let n := finrank K (step W a b c)
    n ≤ 22 ∧ (n = 22 → finrank K (V ⊔ V.map a : Submodule K E) = 9 ∧
      W ⊓ W.comap a = V ∧ ∃ x ∈ V, x ≠ 0 ∧ a x ∈ V ∧ b x ∈ V ∧ c x ∈ V) := by
  let A := V ⊔ V.map a
  have av : A = V ⊔ V.map a := rfl
  have aw : A ≤ W := by rw [← gen]; exact le_sup_left
  have vw : V ≤ W := le_trans (le_sup_left (b:=V.map a)) aw
  have va : V.map a ≤ W := le_trans le_sup_right aw
  have vb : V.map b ≤ W := by rw [← gen]; exact le_sup_right
  have noGrowth : step W a b c = W ⊔ W.map a ⊔ W.map b := by
    unfold step
    apply sup_eq_left.mpr
    have last : W.map c = A.map c ⊔ (V.map b).map c := by
      conv => lhs; rw [← gen,Submodule.map_sup]
    rw [last]
    exact sup_le (((hits_first ac av vw extra).2).trans le_sup_left)
      ((commute_map bc extra).trans le_sup_right)
  have first := bound vw va
  have second := bound aw (hits_first ab av vw vb).2
  have inc := Submodule.finrank_mono
    (le_inf (le_sup_left (a:=V) (b:=V.map a)) (le_sup_left (b:=V.map b)))
  have dims := Submodule.finrank_sup_add_finrank_inf_eq (V ⊔ V.map a) (V ⊔ V.map b)
  rw [← sup_assoc,sup_eq_left.mpr le_sup_left,gen] at dims
  rw [av] at second
  dsimp only
  rw [noGrowth]
  refine ⟨by omega,?_⟩
  intro eq
  refine ⟨by omega,?_⟩
  have inj := tight vw va (by omega)
  have dim := increment V V a
  have pos : 0 < finrank K (V ⊓ V.comap a : Submodule K E) := by omega
  have := Module.finrank_pos_iff.mp pos
  obtain ⟨x,nx⟩ := exists_ne (0 : ↥(V ⊓ V.comap a : Submodule K E))
  refine ⟨inj,x.val,x.property.1,fun h => nx (Subtype.ext h),x.property.2,?_,?_⟩
  · exact inj.le ((hits_first ab av vw vb).1 ⟨x.val,x.property,rfl⟩)
  · exact inj.le ((hits_first ac av vw extra).1 ⟨x.val,x.property,rfl⟩)

end NextProduct425
