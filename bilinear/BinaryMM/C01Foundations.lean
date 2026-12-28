import BinaryMM.Prelude

/-!
# 1. Exact formulas, supports, and elimination
-/

set_option autoImplicit false

noncomputable section
namespace Audit43
open Module

-- Pivots
/-! Information sets, disjoint pivots and deletion from a trilinear formula over any field. -/
section
variable {K I U : Type} [Field K] [AddCommGroup U] [Module K U]

/-- Restrict a coordinate list to positions in s. -/
def readAt (s : Finset I) : (I → K) →ₗ[K] (s → K) :=
  LinearMap.pi fun i => LinearMap.proj i.val

@[simp] theorem readAt_apply (s : Finset I) (w : I → K) (i : s) :
    readAt s w i = w i := rfl

def Detects (f : U →ₗ[K] (I → K)) (s : Finset I) : Prop :=
  ∀ u, (∀ i ∈ s, f u i = 0) → u = 0

theorem Detects.inj {f : U →ₗ[K] (I → K)} {s : Finset I} (d : Detects f s) :
    Function.Injective ((readAt s).comp f) := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro u hu
  exact d u (fun i hi => congrFun hu ⟨i,hi⟩)

/-- A shortest detecting subset has one private test word per coordinate. -/
theorem information (f : U →ₗ[K] (I → K)) (t : Finset I) (dt : Detects f t) :
    ∃ s : Finset I, s ⊆ t ∧ s.card = finrank K U ∧
        Function.Bijective ((readAt s).comp f) := by
  classical
  let good := t.powerset.filter (Detects f)
  have hn : good.Nonempty := ⟨t, by simp [good, dt]⟩
  obtain ⟨s, hs, minS⟩ := good.exists_min_image Finset.card hn
  obtain ⟨hsub, ds⟩ := Finset.mem_filter.mp hs
  have st := Finset.mem_powerset.mp hsub
  have priv : ∀ i : s, ∃ u, ∀ j : s, f u j = if i = j then 1 else 0 := by
    intro i
    have nd : ¬ Detects f (s.erase i) := by
      intro d
      have hmem : s.erase i.val ∈ good :=
        Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ((Finset.erase_subset _ _).trans st),d⟩
      exact (not_le.mpr (Finset.card_erase_lt_of_mem i.property)) (minS _ hmem)
    unfold Detects at nd
    push Not at nd
    obtain ⟨u,hu,hne⟩ := nd
    have hfi : f u i ≠ 0 := by
      intro h0
      apply hne
      apply ds
      intro j hj
      by_cases h : j = i.val
      · exact h ▸ h0
      · exact hu j (Finset.mem_erase.mpr ⟨h,hj⟩)
    refine ⟨(f u i)⁻¹ • u, ?_⟩
    intro j
    by_cases eq : i = j
    · subst j
      simp [hfi]
    · have z := hu j.val (Finset.mem_erase.mpr ⟨fun h => eq (Subtype.ext h.symm), j.property⟩)
      simp [z,eq]
  choose e he using priv
  have bij : Function.Bijective ((readAt s).comp f) := by
    refine ⟨ds.inj, ?_⟩
    intro y
    refine ⟨∑ i, y i • e i, ?_⟩
    ext j
    change f _ j.val = _
    simp [map_sum, Finset.sum_apply, he]
  have hdim := (LinearEquiv.ofBijective _ bij).finrank_eq
  rw [finrank_pi, Fintype.card_coe] at hdim
  exact ⟨s, st, hdim.symm, bij⟩

variable [Fintype I]
variable {X Y A B C : Type} [AddCommGroup X] [Module K X]
    [AddCommGroup Y] [Module K Y] [AddCommGroup A] [Module K A]
    [AddCommGroup B] [Module K B] [AddCommGroup C] [Module K C]

/-- The diagonal trilinear tensor on the lists. -/
def tri (u v w : I → K) : K := ∑ i, u i * v i * w i

/-- Every information set on one side leaves a detecting set on the other. -/
theorem residual_detects [DecidableEq I]
    (a : A →ₗ[K] (I → K)) (x : X →ₗ[K] (I → K)) (y : Y →ₗ[K] (I → K))
    (active : ∀ i, ∃ u, a u i ≠ 0)
    (orth : ∀ u p q, tri (a u) (x p) (y q) = 0)
    (iy : Function.Injective y) (s : Finset I)
    (full : Function.Surjective ((readAt s).comp x)) : Detects y sᶜ := by
  classical
  intro q hq
  apply iy
  ext i
  rw [map_zero, Pi.zero_apply]
  by_cases hi : i ∈ s
  · obtain ⟨u,hu⟩ := active i
    obtain ⟨p,hp⟩ := full (fun j => if j.val = i then 1 else 0)
    have hp' : ∀ k ∈ s, x p k = if k = i then 1 else 0 :=
      fun k hk => congrFun hp ⟨k,hk⟩
    have h := orth u p q
    unfold tri at h
    rw [Finset.sum_eq_single i] at h
    · simpa [hp' i hi,hu] using h
    · intro j _ hji
      by_cases hj : j ∈ s
      · simp [hp' j hj,hji]
      · simp [hq j (Finset.mem_compl.mpr hj)]
    · simp
  · exact hq i (Finset.mem_compl.mpr hi)

theorem all_detect {x : X →ₗ[K] (I → K)} (ix : Function.Injective x) :
    Detects x Finset.univ := by
  intro u hu
  apply ix
  ext i
  rw [map_zero]
  exact hu i (Finset.mem_univ i)

omit [Fintype I] in
/-- Solve at s for the linear correction in the auxiliary variable. -/
theorem solve_on (b : B →ₗ[K] (I → K)) (x : X →ₗ[K] (I → K))
    (s : Finset I) (bij : Function.Bijective ((readAt s).comp x)) :
    ∃ d : B →ₗ[K] X, ∀ v i, i ∈ s → b v i = x (d v) i := by
  let e := LinearEquiv.ofBijective _ bij
  refine ⟨e.symm.toLinearMap.comp ((readAt s).comp b), ?_⟩
  intro v i hi
  exact (congrFun (e.apply_symm_apply ((readAt s) (b v))) ⟨i,hi⟩).symm

/-- Simultaneous elimination for two evaluation lists of arbitrary rank.
Only the first slot must be active. The new formula has exactly the claimed
number of indices, possibly including terms with a zero factor. -/
theorem two_sided_elimination
    (a : A →ₗ[K] (I → K)) (b : B →ₗ[K] (I → K)) (c : C →ₗ[K] (I → K))
    (x : X →ₗ[K] (I → K)) (y : Y →ₗ[K] (I → K))
    (active : ∀ i, ∃ u, a u i ≠ 0)
    (ortX : ∀ u p w, tri (a u) (x p) (c w) = 0)
    (ortY : ∀ u v q, tri (a u) (b v) (y q) = 0)
    (cross : ∀ u p q, tri (a u) (x p) (y q) = 0) :
    ∃ (r : Finset I) (b' : B →ₗ[K] (I → K)) (c' : C →ₗ[K] (I → K)),
      r.card + finrank K x.range + finrank K y.range = Fintype.card I ∧
      ∀ u v w, tri (a u) (b v) (c w) = ∑ i ∈ r, a u i * b' v i * c' w i := by
  classical
  obtain ⟨s,-,cs,bs⟩ :=
    information x.range.subtype _ (all_detect x.range.injective_subtype)
  have core : ∀ u (p : x.range) (q : y.range), tri (a u) p.val q.val = 0 := by
    rintro u ⟨_,p,rfl⟩ ⟨_,q,rfl⟩
    exact cross u p q
  obtain ⟨t,ht,ct,bt⟩ := information y.range.subtype _
    (residual_detects a x.range.subtype y.range.subtype active core
      y.range.injective_subtype s bs.2)
  obtain ⟨dx,hdx⟩ := solve_on b x.range.subtype s bs
  obtain ⟨dy,hdy⟩ := solve_on c y.range.subtype t bt
  let b' := b - x.range.subtype.comp dx
  let c' := c - y.range.subtype.comp dy
  refine ⟨(s ∪ t)ᶜ, b', c', ?_, ?_⟩
  · have hd : Disjoint s t :=
      Finset.disjoint_left.mpr fun _ hi hj => Finset.mem_compl.mp (ht hj) hi
    have hle := Finset.card_le_univ (s ∪ t)
    rw [Finset.card_compl, Finset.card_union_of_disjoint hd]
    rw [Finset.card_union_of_disjoint hd] at hle
    omega
  intro u v w
  have hx : tri (a u) (dx v).val (c w) = 0 := by
    obtain ⟨p,hp⟩ := (dx v).property
    rw [← hp]
    exact ortX u p w
  have hy : tri (a u) (b v) (dy w).val = 0 := by
    obtain ⟨q,hq⟩ := (dy w).property
    rw [← hq]
    exact ortY u v q
  have hxy := core u (dx v) (dy w)
  calc
    _ = tri (a u) (b' v) (c' w) := by
      change _ = tri (a u) (b v - (dx v).val) (c w - (dy w).val)
      unfold tri at hx hy hxy ⊢
      simp only [Pi.sub_apply, mul_sub, sub_mul, Finset.sum_sub_distrib, hx, hy, hxy, sub_zero]
    _ = _ := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro i _ hi
      simp only [Finset.mem_compl, not_not, Finset.mem_union] at hi
      rcases hi with h|h
      · have hb : b' v i = 0 := sub_eq_zero.mpr (hdx v i h)
        simp [hb]
      · have hc : c' w i = 0 := sub_eq_zero.mpr (hdy w i h)
        simp [hc]
end

-- TwoColumns
/-! The dimension bound for the orthogonal complement of an injective code. -/
section
variable {K I : Type} [Field K] [Fintype I]
variable {C X : Type} [AddCommGroup C] [Module K C]
    [AddCommGroup X] [Module K X]

/-- Words orthogonal to every element of the given list of relations. -/
def ortho (x : X →ₗ[K] (I → K)) : Submodule K (I → K) where
  carrier := {v | ∀ u, ∑ i, x u i * v i = 0}
  zero_mem' := by simp
  add_mem' := by
    intro v w h k u
    simp [mul_add, Finset.sum_add_distrib, h u, k u]
  smul_mem' := by
    intro a v h u
    simp only [Pi.smul_apply, smul_eq_mul]
    simp_rw [mul_left_comm (x u _) a, ← Finset.mul_sum, h u, mul_zero]

theorem ortho_le (x : X →ₗ[K] (I → K)) (ix : Function.Injective x) :
    finrank K X + finrank K (ortho x) ≤ Fintype.card I := by
  classical
  obtain ⟨s,-,cs,hs⟩ := information x _ (all_detect ix)
  let a : K →ₗ[K] (I → K) := LinearMap.pi fun _ => LinearMap.id
  have h0 : ∀ u p (q : ortho x), tri (a u) (x p) q.val = 0 := by
    intro u p q
    change ∑ i, u * x p i * q.val i = 0
    simp_rw [mul_assoc, ← Finset.mul_sum, q.property p, mul_zero]
  have hi := residual_detects a x (ortho x).subtype
    (fun _ => ⟨1,one_ne_zero⟩) h0 (ortho x).injective_subtype s hs.2
  have hdim := LinearMap.finrank_le_finrank_of_injective hi.inj
  rw [finrank_pi, Fintype.card_coe, Finset.card_compl] at hdim
  have := Finset.card_le_univ s
  omega
end

end Audit43
end

-- Groups
/-! Products with the ruling code, including the small-defect case.
All labels in this file are binary. Groups consist of coordinates with
identical labels. The local space is generated by words of J confined
to one group. -/
noncomputable section

namespace Audit43
namespace Binary
open Module
abbrev F := ZMod 2
private theorem bit (b : F) : b = 0 ∨ b = 1 := by revert b; decide

variable {I A : Type} [AddCommGroup A] [Module F A]
variable (a : A →ₗ[F] (I → F)) (J : Submodule F (I → F))

def Same (i j : I) : Prop := ∀ u, a u i = a u j
def Active : Prop := ∀ i, ∃ u, a u i ≠ 0

def allowed : Submodule F (I → F) where
  carrier := {v | ∀ u, a u * v ∈ J}
  zero_mem' := by simp
  add_mem' := by
    intro v w hv hw u
    rw [mul_add]
    exact J.add_mem (hv u) (hw u)
  smul_mem' := by
    intro b v hv u
    rw [mul_smul_comm]
    exact J.smul_mem b (hv u)

def pieces : Submodule F (I → F) :=
  Submodule.span F {v | v ∈ J ∧ ∃ i, ∀ j, ¬ Same a i j → v j = 0}

variable {a J}

theorem separate (act : Active a) {i j : I} (hne : ¬ Same a i j) :
    ∃ u, a u i = 0 ∧ a u j = 1 := by
  by_contra no
  have h (u : A) (h0 : a u i = 0) : a u j = 0 := by
    rcases bit (a u j) with h|h
    · exact h
    · exact False.elim (no ⟨u,h0,h⟩)
  obtain ⟨v,hv⟩ := act j
  have vi := (bit (a v i)).resolve_left (mt (h v) hv)
  have vj := (bit (a v j)).resolve_left hv
  apply hne
  intro u
  rcases bit (a u i) with hu|hu
  · rw [hu,h u hu]
  · have hx := h (u-v) (by simp [hu,vi])
    rw [hu,← vj]
    exact (sub_eq_zero.mp (show a u j - a v j = 0 by simpa using hx)).symm

theorem two_groups (act : Active a) {v : I → F} (hv : v ∈ allowed a J)
    (i j : I) (supp : ∀ t, ¬ Same a i t → ¬ Same a j t → v t = 0) :
    v ∈ pieces a J := by
  by_cases h : Same a i j
  · have p (t) (ht : ¬ Same a i t) : v t = 0 :=
      supp t ht fun m => ht fun u => (h u).trans (m u)
    obtain ⟨u,hu⟩ := act i
    have hh := (bit (a u i)).resolve_left hu
    have eq : a u * v = v := by
      funext t
      by_cases ht : Same a i t
      · simp [← ht u,hh]
      · simp [p t ht]
    exact Submodule.subset_span ⟨eq ▸ hv u,i,p⟩
  obtain ⟨u,ui,uj⟩ := separate act h
  obtain ⟨w,wj,wi⟩ := separate act (i:=j) (j:=i) (fun h' => h fun r => (h' r).symm)
  have eq : v = a u * v + a w * v := by
    funext t
    by_cases hi : Same a i t
    · simp [← hi u,← hi w,ui,wi]
    by_cases hj : Same a j t
    · simp [← hj u,← hj w,uj,wj]
    simp [supp t hi hj]
  rw [eq]
  apply Submodule.add_mem
  · apply Submodule.subset_span
    refine ⟨hv u,j,?_⟩
    intro t ht
    by_cases hi : Same a i t
    · simp [← hi u,ui]
    simp [supp t hi ht]
  · apply Submodule.subset_span
    refine ⟨hv w,i,?_⟩
    intro t ht
    by_cases hj : Same a j t
    · simp [← hj w,wj]
    simp [supp t ht hj]

/-- The part of the product space obtained by using only tests zero at i. -/
def outside (a : A →ₗ[F] (I → F)) (i : I) (v : I → F) : Submodule F (I → F) :=
  (((LinearMap.mulRight F v).comp a).domRestrict
    (LinearMap.ker ((LinearMap.proj i).comp a))).range

theorem outside_uses (act : Active a) {i t : I} (ht : ¬ Same a i t) (v : I → F) :
    (∃ z ∈ outside a i v, z t ≠ 0) ↔ v t ≠ 0 := by
  constructor
  · rintro ⟨_, ⟨u,rfl⟩, hu⟩ hv
    change a u.val t * v t ≠ 0 at hu
    simp [hv] at hu
  · intro hv
    obtain ⟨u,hu,ht'⟩ := separate act ht
    refine ⟨a u * v, ⟨⟨u,hu⟩,rfl⟩,?_⟩
    simp [ht',hv]

theorem outside_eq (act : Active a) {i j : I} {v w : I → F}
    (hv : v ∈ allowed a J) (hw : w ∈ allowed a J)
    (eq : outside a i v = outside a j w) : v - w ∈ pieces a J := by
  apply two_groups act ((allowed a J).sub_mem hv hw) i j
  intro t ht hu
  have e : v t ≠ 0 ↔ w t ≠ 0 := by
    rw [← outside_uses act ht, ← outside_uses act hu, eq]
  change v t - w t = 0
  by_cases h : v t = 0
  · simp [h, not_ne_iff.mp (mt e.mpr (not_not.mpr h))]
  rw [(bit _).resolve_left h, (bit _).resolve_left (e.mp h), sub_self]

theorem outside_zero (act : Active a) {i : I} {v : I → F}
    (hv : v ∈ allowed a J) (h : outside a i v = ⊥) : v ∈ pieces a J := by
  apply two_groups act hv i i
  intro t ht _
  by_contra hn
  obtain ⟨z,hz,h0⟩ := (outside_uses act ht v).mpr hn
  rw [h,Submodule.mem_bot] at hz
  exact h0 (by rw [hz]; rfl)

variable [Fintype I]

/-- In a space of dimension at most two, mark each proper nonzero subspace
with one of its nonzero vectors. Zero marks the whole space. -/
theorem marks (K : Submodule F (I → F)) (d : finrank F K ≤ 2) :
    ∃ tag : Submodule F (I → F) → K, ∀ P Q, P ≤ K → Q ≤ K →
      P ≠ ⊥ → Q ≠ ⊥ → tag P = tag Q → P = Q := by
  classical
  have pick : ∀ P : Submodule F (I → F), ∃ x : K,
      P ≤ K → P ≠ ⊥ → (P = K ∧ x = 0) ∨ (P = F ∙ x.val ∧ x.val ≠ 0) := by
    intro P
    by_cases hp : P ≤ K ∧ P ≠ ⊥
    · by_cases e : P = K
      · exact ⟨0,fun _ _ => Or.inl ⟨e,rfl⟩⟩
      obtain ⟨x,hx,h0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hp.2
      have hdim := Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne hp.1 e)
      have eq : F ∙ x = P := by
        apply Submodule.eq_of_le_of_finrank_le ((Submodule.span_singleton_le_iff_mem x P).mpr hx)
        rw [finrank_span_singleton h0]
        omega
      exact ⟨⟨x,hp.1 hx⟩,fun _ _ => Or.inr ⟨eq.symm,h0⟩⟩
    exact ⟨0,fun h e => False.elim (hp ⟨h,e⟩)⟩
  choose tag ht using pick
  refine ⟨tag,?_⟩
  intro P Q hp hq np nq e
  have t := ht P hp np
  rw [e] at t
  rcases t with ⟨h,k⟩|⟨h,k⟩ <;> rcases ht Q hq nq with ⟨g,l⟩|⟨g,l⟩
  · exact h.trans g.symm
  · exact False.elim (l (by rw [k]; rfl))
  · exact False.elim (k (by rw [l]; rfl))
  · exact h.trans g.symm

/-- J restricted to information coordinates for the allowed code is onto.
On those same coordinates the systematic outside products vanish. -/
theorem systematic (act : Active a) (J : Submodule F (I → F)) :
    ∃ (s : Finset I) (w : s → (I → F)) (K : Submodule F (I → F)),
      (∀ i, w i ∈ allowed a J) ∧
      (∀ v ∈ allowed a J, v = ∑ i : s, v i • w i) ∧
      (∀ i, outside a i.val (w i) ≤ K) ∧
      finrank F K + finrank F (allowed a J) = finrank F J := by
  classical
  let D := allowed a J
  obtain ⟨s,-,sc,h⟩ := information D.subtype _ (all_detect D.injective_subtype)
  have e : ∀ i : s, ∃ v : D, ∀ j : s, v.val j = if j = i then 1 else 0 := by
    intro i
    obtain ⟨v,hv⟩ := h.2 (fun j => if j = i then 1 else 0)
    exact ⟨v,fun j => congrFun hv j⟩
  choose w hw using e
  let r := (readAt s).comp J.subtype
  have surj : Function.Surjective r := by
    have ee : ∀ i : s, ∃ z : J, ∀ j : s, z.val j = if j = i then 1 else 0 := by
      intro i
      obtain ⟨u,hu⟩ := act i
      refine ⟨⟨a u * (w i).val, (w i).property u⟩, ?_⟩
      intro j
      by_cases eq : j = i
      · subst j
        simp [hw, (bit _).resolve_left hu]
      · simp [hw,eq]
    choose z hz using ee
    intro y
    refine ⟨∑ i, y i • z i, ?_⟩
    ext j
    simp [r, map_sum, Finset.sum_apply,hz]
  let K := (LinearMap.ker r).map J.subtype
  refine ⟨s,fun i => (w i).val,K,fun i => (w i).property,?_,?_,?_⟩
  · intro v hv
    have eq : (⟨v,hv⟩ : D) = ∑ i : s, v i • w i := by
      apply h.1
      ext j
      simp [map_sum, Finset.sum_apply,hw]
    simpa using congrArg D.subtype eq
  · intro i v hv
    obtain ⟨u,rfl⟩ := hv
    have hu : a u.val i = 0 := u.property
    refine ⟨⟨a u.val * (w i).val,(w i).property u.val⟩,?_,rfl⟩
    change r ⟨a u.val * (w i).val,(w i).property u.val⟩ = 0
    ext j
    change a u.val j * (w i).val j = 0
    by_cases eij : j = i
    · simp [eij,hu]
    · simp [hw,eij]
  · have rank := r.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr surj,finrank_top,finrank_pi,Fintype.card_coe,sc] at rank
    have hk : finrank F K = finrank F (LinearMap.ker r) := by
      rw [show K = (J.subtype.comp (LinearMap.ker r).subtype).range from by
        simp [LinearMap.range_comp,K]]
      exact LinearMap.finrank_range_of_inj (J.injective_subtype.comp
        (LinearMap.ker r).injective_subtype)
    rw [hk,add_comm]
    exact rank

/-- At equality every allowed word is generated by local words of J. -/
theorem exact_split (act : Active a)
    (eq : finrank F J = finrank F (allowed a J)) : allowed a J ≤ pieces a J := by
  obtain ⟨s,w,K,hw,gen,hk,rank⟩ := systematic act J
  have hK := Submodule.finrank_eq_zero.mp (show finrank F K = 0 by omega)
  intro v hv
  rw [gen v hv]
  apply Submodule.sum_mem
  intro i _
  apply Submodule.smul_mem
  exact outside_zero act (i:=i.val) (hw i) (eq_bot_iff.mpr (by rw [hK] at hk; exact hk i))

/-- If the dimensions differ by at most two, four further words suffice
in addition to the local words. No bound on the number of labels is used. -/
theorem near_split (act : Active a)
    (dif : finrank F J ≤ finrank F (allowed a J) + 2) :
    finrank F (allowed a J) ≤ finrank F (pieces a J) + 4 := by
  classical
  obtain ⟨s,w,K,hw,gen,hk,rank⟩ := systematic act J
  have dk : finrank F K ≤ 2 := by omega
  obtain ⟨tag,mark⟩ := marks K dk
  let P (i : s) := outside a i.val (w i)
  have pick : ∀ t : K, ∃ z : I → F, ∀ i, P i ≠ ⊥ → tag (P i) = t →
      w i - z ∈ pieces a J := by
    intro t
    by_cases h : ∃ i, P i ≠ ⊥ ∧ tag (P i) = t
    · obtain ⟨j,hj,ej⟩ := h
      refine ⟨w j,fun i hi ei => ?_⟩
      exact outside_eq act (hw i) (hw j) (mark _ _ (hk i) (hk j) hi hj (ei.trans ej.symm))
    exact ⟨0,fun i hi ei => False.elim (h ⟨i,hi,ei⟩)⟩
  choose z hz using pick
  let M := Submodule.span F (Set.range z)
  have le : allowed a J ≤ pieces a J ⊔ M := by
    intro v hv
    rw [gen v hv]
    apply Submodule.sum_mem
    intro i _
    apply Submodule.smul_mem
    by_cases hi : P i = ⊥
    · exact (show pieces a J ≤ pieces a J ⊔ M from le_sup_left)
        (outside_zero act (hw i) hi)
    apply Submodule.mem_sup.mpr
    exact ⟨_,hz _ i hi rfl,_,Submodule.subset_span ⟨tag (P i),rfl⟩,sub_add_cancel _ _⟩
  have dc : Fintype.card K ≤ 4 := by
    rw [Fintype.card_congr (Module.finBasis F K).equivFun.toEquiv,
      Fintype.card_fun,Fintype.card_fin, ZMod.card]
    exact Nat.pow_le_pow_right (by decide : 0 < 2) dk
  have dm : finrank F M ≤ 4 := by
    have h := finrank_span_le_card (R:=F) (Set.range z)
    have hl := Fintype.card_range_le z
    simp only [Set.toFinset_card] at h
    exact h.trans (hl.trans dc)
  have h := Submodule.finrank_mono le
  have h' := Submodule.finrank_sup_add_finrank_inf_eq (pieces a J) M
  omega

end Binary
end Audit43
end

noncomputable section
namespace Audit43
open Module

-- Neighbours
/-! The ruling-neighbour inequality starting at the matrix multiplication
identity. Matrices and the trace use explicit four-indexed coordinate lists.
Only the field and the finite term set are parameters. -/
section
variable {K I X Y A : Type} [Field K] [Fintype I]
    [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]
    [AddCommGroup A] [Module K A]

theorem rank_pair (a : A →ₗ[K] (I → K)) (x : X →ₗ[K] (I → K))
    (y : Y →ₗ[K] (I → K)) (active : ∀ i, ∃ u, a u i ≠ 0)
    (orth : ∀ u p q, tri (a u) (x p) (y q) = 0) :
    finrank K x.range + finrank K y.range ≤ Fintype.card I := by
  classical
  obtain ⟨s,-,cs,hs⟩ := information x.range.subtype _ (all_detect x.range.injective_subtype)
  have cross (u) (p : x.range) (q : y.range) : tri (a u) p.val q.val = 0 := by
    obtain ⟨v,hv⟩ := p.property
    obtain ⟨w,hw⟩ := q.property
    rw [← hv, ← hw]
    exact orth u v w
  have d := residual_detects a x.range.subtype y.range.subtype active cross
    y.range.injective_subtype s hs.2
  have bound := LinearMap.finrank_le_finrank_of_injective d.inj
  rw [finrank_pi,Fintype.card_coe,Finset.card_compl] at bound
  have := Finset.card_le_univ s
  omega

abbrev Vec (K : Type) := Fin 4 → K
abbrev Mat (K : Type) := Fin 4 → Vec K

def trABC (a b c : Mat K) : K :=
  ∑ i, ∑ j, a i j * ∑ k, b j k * c k i

def Exact (a b c : Mat K →ₗ[K] (I → K)) : Prop :=
  ∀ x y z, trABC x y z = tri (a x) (b y) (c z)

def ruling (u : Vec K) : Vec K →ₗ[K] Mat K where
  toFun y j k := y j * u k
  map_add' := by intro y z; ext j k; simp [add_mul]
  map_smul' := by intro r y; ext j k; simp [mul_assoc]

def rowAction (u : Vec K) : Mat K →ₗ[K] Vec K where
  toFun c i := ∑ k, u k * c k i
  map_add' := by intro c d; ext i; simp [mul_add,Finset.sum_add_distrib]
  map_smul' := by
    intro r c
    ext i
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply]
    simp_rw [mul_left_comm (u _) r, ← Finset.mul_sum]

theorem kills (x : Mat K) (u y : Vec K) (z : (rowAction u).ker) :
    trABC x (ruling u y) z.val = 0 := by
  have h : ∀ i, ∑ k, u k * z.val k i = 0 := fun i => congrFun z.property i
  change ∑ i, ∑ j, x i j * ∑ k, y j * u k * z.val k i = 0
  simp_rw [mul_assoc, ← Finset.mul_sum,h,mul_zero, Finset.sum_const_zero]

/-- Each of the two kernels is the space of matrices disjoint from the
given ruling support, with all evaluations taken in the original list. -/
theorem neighbours (a b c : Mat K →ₗ[K] (I → K)) (identity : Exact a b c)
    (u : Vec K) (P : Submodule K (Vec K)) (s : Finset I)
    (supp : ∀ i, i ∈ s ↔ ∃ y : P, b (ruling u y.val) i ≠ 0) :
    28 ≤ s.card + finrank K ((readAt s).comp a).ker +
                      finrank K ((readAt s).comp c).ker := by
  classical
  let H := (rowAction u).ker
  let f := (readAt s).comp a
  let g := (readAt s).comp c
  let h := ((readAt s).comp b).comp ((ruling u).domRestrict P)
  have act (i : s) : ∃ y, h y i ≠ 0 := (supp i).mp i.property
  have orth (y : P) (x : Mat K) (z : H) :
      tri (h y) (f x) (g.domRestrict H z) = 0 := by
    let w := ruling u y.val
    let r (i : I) := a x i * b w i * c z.val i
    calc
      _ = ∑ i : s, r i := by
        apply Finset.sum_congr rfl
        intro i _
        change b w i * a x i * c z.val i = a x i * b w i * c z.val i
        rw [mul_comm (b w i)]
      _ = ∑ i ∈ s, r i := (Finset.sum_subtype s (fun _ => Iff.rfl) r).symm
      _ = ∑ i, r i := by
        apply Finset.sum_subset (Finset.subset_univ s)
        intro i _ hi
        have hi' : b w i = 0 := by
          by_contra hn
          exact hi ((supp i).mpr ⟨y,hn⟩)
        simp [r, hi']
      _ = 0 := (identity x w z.val).symm.trans (kills x u y.val z)
  have size := rank_pair h f (g.domRestrict H) act orth
  rw [Fintype.card_coe] at size
  have dm : finrank K (Mat K) = 16 := by
    simp [Mat,Vec,finrank_pi_fintype]
  have dh : 12 ≤ finrank K H := by
    have bnd := Submodule.finrank_le ((rowAction u).range)
    have eq := (rowAction u).finrank_range_add_finrank_ker
    have dv : finrank K (Vec K) = 4 := by simp [Vec]
    unfold H
    omega
  have cle : finrank K (g.domRestrict H).ker ≤ finrank K g.ker := by
    let incl : (g.domRestrict H).ker →ₗ[K] g.ker :=
      (H.subtype.comp (g.domRestrict H).ker.subtype).codRestrict g.ker (fun z => z.property)
    exact LinearMap.finrank_le_finrank_of_injective (f:=incl)
      (by
        intro v w e
        have hx : (incl v).val = (incl w).val := congrArg (fun z : g.ker => z.val) e
        apply Subtype.ext
        apply Subtype.ext
        exact hx)
  have df := f.finrank_range_add_finrank_ker
  have dg := (g.domRestrict H).finrank_range_add_finrank_ker
  change 28 ≤ s.card + finrank K f.ker + finrank K g.ker
  omega
end

-- Cuts
/-! Coordinate restrictions on supported words. -/
section
variable {K I X : Type} [Field K] [Fintype I] [AddCommGroup X] [Module K X]

def onSet (s : Finset I) (v : I → K) : Prop := ∀ i, i ∉ s → v i = 0

namespace Binary
variable {A : Type} [AddCommGroup A] [Module F A]

omit [Fintype I] in
theorem local_allowed {a : A →ₗ[F] (I → F)} {J : Submodule F (I → F)}
    {v : I → F} (hv : v ∈ J) (i : I) (hs : ∀ j, ¬ Same a i j → v j = 0) :
    v ∈ allowed a J := by
  intro y
  have eq : a y * v = (a y i) • v := by
    funext j
    by_cases h : Same a i j
    · simp [h y]
    simp [hs j h]
  rw [eq]
  exact J.smul_mem _ hv

end Binary
end

end Audit43
end

-- Saturation
/-! An obstruction on 27 coordinates, before interpreting the codes as matrices. -/
noncomputable section
namespace Audit43.Binary
open Module

variable {I : Type} [Fintype I]

/-- A local list is zero outside the class of i. -/
def Confined (h : Vec F →ₗ[F] (I → F)) (i : I) (w : I → F) :=
  ∀ j, ¬ Same h i j → w j = 0

/-- Each label allows at most one nonzero local word. -/
def OnePer (h : Vec F →ₗ[F] (I → F)) (E : Submodule F (I → F)) :=
  ∀ i (x y : I → F), x ∈ E → y ∈ E → Confined h i x → Confined h i y →
    x ≠ 0 → y ≠ 0 → x = y

theorem label_bound (P : Type) [Fintype P] (b : P → Vec F →ₗ[F] F)
    (inj : Function.Injective b) (nz : ∀ i, b i ≠ 0) : Fintype.card P < 16 := by
  classical
  let V := Vec F →ₗ[F] F
  let : Finite V := Finite.of_injective (fun f : V => (⇑f : Vec F → F))
    (fun _ _ eq => LinearMap.ext (congrFun eq))
  let : Fintype V := Fintype.ofFinite V
  have ns : ¬ Function.Surjective b := fun hh => by
    obtain ⟨i,hi⟩ := hh 0
    exact nz i hi
  have n := Fintype.card_lt_of_injective_not_surjective b inj ns
  have dc : finrank F V = 4 := by
    unfold V
    rw [Module.finrank_linearMap_self]
    simp [Vec]
  have size : Fintype.card V = 16 := by
    rw [Fintype.card_congr (Module.finBasis F V).equivFun.toEquiv,
      Fintype.card_fun,Fintype.card_fin, ZMod.card,dc]
    decide
  exact n.trans_eq size

theorem local_bound (h : Vec F →ₗ[F] (I → F)) (J : Submodule F (I → F))
    (act : Active h) (one : OnePer h (allowed h J)) :
    finrank F (pieces h J) < 16 := by
  classical
  let W : Set (I → F) := {v | v ∈ J ∧ v ≠ 0 ∧ ∃ i, Confined h i v}
  have le : pieces h J ≤ Submodule.span F W := by
    apply Submodule.span_le.mpr
    rintro v ⟨hv,i,hi⟩
    by_cases hn : v = 0
    · rw [hn]
      exact Submodule.zero_mem _
    exact Submodule.subset_span ⟨hv,hn,i,hi⟩
  have pick : ∀ w : W, ∃ i, Confined h i w.val := fun w => w.property.2.2
  choose i hi using pick
  let b (w : W) : Vec F →ₗ[F] F := (LinearMap.proj (i w)).comp h
  have nz (w : W) : b w ≠ 0 := by
    obtain ⟨u,hu⟩ := act (i w)
    intro e
    exact hu (DFunLike.congr_fun e u)
  have inj : Function.Injective b := by
    intro v w e
    have rel : Same h (i v) (i w) := fun u => DFunLike.congr_fun e u
    apply Subtype.ext
    exact one (i v) _ _ (local_allowed v.property.1 _ (hi v))
      (local_allowed w.property.1 _ (hi w)) (hi v)
      (fun j hj => hi w j (fun a => hj fun u => (rel u).trans (a u)))
      v.property.2.1 w.property.2.1
  have hdim := finrank_span_le_card (R:=F) W
  rw [Set.toFinset_card] at hdim
  exact lt_of_le_of_lt ((Submodule.finrank_mono le).trans hdim) (label_bound W b inj nz)

theorem allowed_rank (h : Vec F →ₗ[F] (I → F)) (J : Submodule F (I → F))
    (act : Active h) : finrank F (allowed h J) ≤ finrank F J := by
  obtain ⟨_,_,_,_,_,_,eq⟩ := systematic act J
  omega

/-- Against 16 independent dimensions on 27 positions, at most 10
dimensions can be annihilated by every ruling product. -/
theorem unsaturated (h : Vec F →ₗ[F] (I → F)) (x : Mat F →ₗ[F] (I → F))
    (act : Active h) (ix : Function.Injective x) (one : OnePer h x.range)
    (n : Fintype.card I = 27) : finrank F (allowed h (ortho x)) ≤ 10 := by
  let D := allowed h (ortho x)
  let J := ortho D.subtype
  have le : x.range ≤ allowed h J := by
    rintro _ ⟨z,rfl⟩ u w
    change ∑ i, w.val i * (h u i * x z i) = 0
    have hz := w.property u z
    change ∑ i, x z i * (h u i * w.val i) = 0 at hz
    simpa only [mul_comm, mul_left_comm, mul_assoc] using hz
  have f16 : finrank F x.range = 16 := by
    rw [LinearMap.finrank_range_of_inj ix]
    simp [Mat,Vec,finrank_pi_fintype]
  have b := ortho_le D.subtype D.injective_subtype
  have b' : finrank F D + finrank F J ≤ 27 := n ▸ b
  have bd := allowed_rank h J act
  have e := Submodule.finrank_mono le
  change finrank F D ≤ 10
  by_contra! hd
  have eq : x.range = allowed h J := Submodule.eq_of_le_of_finrank_le le (by omega)
  rw [eq] at one
  have ub := local_bound h J act one
  have lb := Submodule.finrank_mono (exact_split act (J:=J) (by omega))
  omega

end Audit43.Binary
end

-- Ruling
/-! Relating the grouped codes on S to the original matrix identity. -/
noncomputable section
namespace Audit43
open Module

variable {K I : Type} [Field K] [Fintype I]

def mv (x : Mat K) (y : Vec K) : Vec K := fun i => ∑ j, x i j * y j

theorem trace_ruling (x : Mat K) (u y : Vec K) (z : Mat K) :
    trABC x (ruling u y) z = ∑ i, mv x y i * rowAction u z i := by
  change (∑ i, ∑ j, x i j * ∑ k, y j * u k * z k i) =
    ∑ i, (∑ j, x i j * y j) * ∑ k, u k * z k i
  simp_rw [Finset.sum_mul,mul_assoc,← Finset.mul_sum]

theorem mv_zero {x : Mat K} {u y : Vec K} (hu : u ≠ 0)
    (zero : ∀ z, trABC x (ruling u y) z = 0) : mv x y = 0 := by
  classical
  obtain ⟨k,hk⟩ : ∃ k, u k ≠ 0 := by
    by_contra! h
    exact hu (funext h)
  funext i
  let z : Mat K := fun p q => if q = i then if p = k then 1 else 0 else 0
  have eq (j) : rowAction u z j = if j = i then u k else 0 := by
    change ∑ p, u p * z p j = _
    by_cases h : j = i <;> simp [z,h]
  have h := zero z
  rw [trace_ruling] at h
  simpa [eq,hk] using h

def IsSupport {A : Type} [AddCommGroup A] [Module K A]
    (r : A →ₗ[K] (I → K)) (s : Finset I) :=
  ∀ i, i ∈ s ↔ ∃ y, r y i ≠ 0

def ruled (b : Mat K →ₗ[K] (I → K)) (u : Vec K) (s : Finset I) :=
  (readAt s).comp (b.comp (ruling u))

theorem on_ruling {a b c : Mat K →ₗ[K] (I → K)} (e : Exact a b c)
    {u : Vec K} {s : Finset I} (supp : IsSupport (b.comp (ruling u)) s)
    (x z : Mat K) (y : Vec K) :
    trABC x (ruling u y) z = tri (ruled b u s y) (readAt s (a x)) (readAt s (c z)) := by
  classical
  let w := ruling u y
  let r (i : I) := a x i * b w i * c z i
  calc
    _ = ∑ i, r i := e x w z
    _ = ∑ i ∈ s, r i := by
      symm
      apply Finset.sum_subset (Finset.subset_univ s)
      intro i _ hi
      have h : b w i = 0 := by
        by_contra hn
        exact hi ((supp i).mpr ⟨y,hn⟩)
      simp [r,h]
    _ = ∑ i : s, r i := Finset.sum_subtype s (fun _ => Iff.rfl) r
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      change a x i * b w i * c z i = b w i * a x i * c z i
      rw [mul_comm (b w i)]

/-- Projection to the support of a full ruling detects the preceding slot. -/
theorem inject_left {a b c : Mat K →ₗ[K] (I → K)} (e : Exact a b c)
    {u : Vec K} (hu : u ≠ 0) {s : Finset I} (supp : IsSupport (b.comp (ruling u)) s) :
    Function.Injective ((readAt s).comp a) := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro x hx
  change readAt s (a x) = 0 at hx
  have h (y : Vec K) : mv x y = 0 := by
    apply mv_zero hu
    intro z
    rw [on_ruling e supp,hx]
    simp [tri]
  ext i j
  simpa [mv] using congrFun (h (fun k => if k = j then 1 else 0)) i

namespace Binary
/-- A geometric plane condition on the A slot. Two independent matrices
that both vanish on a common hyperplane use at least 18 positions. -/
def RowPairs (a : Mat F →ₗ[F] (I → F)) : Prop :=
  ∀ (f : Vec F →ₗ[F] F) (x w : Mat F) (t : Finset I),
  x ≠ 0 → w ≠ 0 → x ≠ w →
  (∀ y, f y = 0 → mv x y = 0) → (∀ y, f y = 0 → mv w y = 0) →
  onSet t (a x) → onSet t (a w) → 18 ≤ t.card

/-- A word on a single group can only come from a matrix vanishing on
the hyperplane given by its label. -/
theorem confined_kills {a b c : Mat F →ₗ[F] (I → F)} (e : Exact a b c)
    {u : Vec F} (hu : u ≠ 0) {s : Finset I} (supp : IsSupport (b.comp (ruling u)) s)
    {x : Mat F} {i : s} (hx : Confined (ruled b u s) i (readAt s (a x)))
    (y : Vec F) (hy : ruled b u s y i = 0) : mv x y = 0 := by
  apply mv_zero hu
  intro z
  rw [on_ruling e supp]
  apply Finset.sum_eq_zero
  intro j _
  by_cases h : Same (ruled b u s) i j
  · rw [← h y,hy,zero_mul,zero_mul]
  · rw [hx j h,mul_zero,zero_mul]

theorem one_from_pairs {a b c : Mat F →ₗ[F] (I → F)} (e : Exact a b c)
    {u : Vec F} (hu : u ≠ 0) {s : Finset I} (supp : IsSupport (b.comp (ruling u)) s)
    (n : Fintype.card I ≤ 42) (cs : s.card = 27)
    (pairs : RowPairs a)
    (width : ∀ i : s, ∃ t : Finset s, t.card ≤ 2 ∧ ∀ j, Same (ruled b u s) i j → j ∈ t) :
    OnePer (ruled b u s) ((readAt s).comp a).range := by
  classical
  rintro i _ _ ⟨x,rfl⟩ ⟨w,rfl⟩ hx hw nx nw
  obtain ⟨t,ct,ht⟩ := width i
  let B := sᶜ ∪ t.image Subtype.val
  have cb : B.card ≤ 17 := by
    have h := Finset.card_union_le sᶜ (t.image Subtype.val)
    have h' : (t.image Subtype.val).card ≤ t.card := Finset.card_image_le
    rw [Finset.card_compl] at h
    unfold B
    omega
  have short (z : Mat F) (hz : Confined (ruled b u s) i (readAt s (a z))) :
      onSet B (a z) := by
    intro j hj
    by_cases js : j ∈ s
    · apply hz ⟨j,js⟩
      intro same
      exact hj (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_,ht _ same,rfl⟩))
    · exact False.elim (hj (Finset.mem_union_left _ (Finset.mem_compl.mpr js)))
  by_contra neq
  have h := pairs ((LinearMap.proj i).comp (ruled b u s)) x w B
    (fun ex => nx (by rw [ex,map_zero])) (fun ew => nw (by rw [ew,map_zero]))
    (fun eq => neq (by rw [eq])) (confined_kills e hu supp hx) (confined_kills e hu supp hw)
    (short x hx) (short w hw)
  omega
end Binary

end Audit43
end

-- Incidence
/-! Support bounds in successive dimensions of a binary code, with the
multiplicity of each nonzero label kept in the estimate. -/
noncomputable section
namespace Audit43.Binary
open Module

variable {I V : Type} [Fintype I] [AddCommGroup V] [Module F V] [FiniteDimensional F V]

/-- Every k-dimensional space uses at least b coordinates. -/
def Lower (r : V →ₗ[F] (I → F)) (k b : ℕ) :=
  ∀ P : Submodule F V, finrank F P = k → ∀ s : Finset I,
    (∀ v : P, onSet s (r v.val)) → b ≤ s.card

def Hyper (r : V →ₗ[F] (I → F)) (b : ℕ) :=
  ∀ f : V →ₗ[F] F, f ≠ 0 → ∀ s : Finset I,
    (∀ v, f v = 0 → onSet s (r v)) → b ≤ s.card

omit [Fintype I] [FiniteDimensional F V] in
theorem on_actual {r : V →ₗ[F] (I → F)} {s : Finset I} (h : IsSupport r s)
    (x : V) : onSet s (r x) := by
  intro i hi
  by_contra hn
  exact hi ((h i).mpr ⟨x,hn⟩)

omit [Fintype I] in
theorem lower_hyper {r : V →ₗ[F] (I → F)} {k b : ℕ}
    (h : Lower r k b) (dim : finrank F V = k+1) : Hyper r b := by
  intro f hf t ht
  exact h f.ker (Nat.add_right_cancel ((Dual.finrank_ker_add_one_of_ne_zero hf).trans dim))
    t (fun v => ht v.val v.property)

omit [Fintype I] in
theorem incidence {r : V →ₗ[F] (I → F)} {s : Finset I} {b : ℕ}
    (h : IsSupport r s) (hp : Hyper r b) (pos : 0 < finrank F V) :
    b ≤ s.card ∧ s.card ≤ (2^finrank F V - 1)*(s.card - b) := by
  classical
  let W := V →ₗ[F] F
  let : Fintype W := Fintype.ofEquiv _ (finBasis F W).equivFun.toEquiv.symm
  let L : Finset W := Finset.univ.erase 0
  have card : L.card = 2^finrank F V - 1 := by
    unfold L
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
        Fintype.card_congr (finBasis F W).equivFun.toEquiv, Fintype.card_fun,
        Fintype.card_fin, ZMod.card]
    unfold W
    rw [Module.finrank_linearMap_self]
  let label (i : I) : W := (LinearMap.proj i).comp r
  let group (f : W) := s.filter (fun i => label i = f)
  have bound (f) (hf : f ∈ L) : (group f).card + b ≤ s.card := by
    have e := hp f (Finset.mem_erase.mp hf).1 (s \ group f) (by
      intro v hv i hi
      by_cases hs : i ∈ s
      · have hi' : i ∈ group f := by
          by_contra hn
          exact hi (Finset.mem_sdiff.mpr ⟨hs,hn⟩)
        have eq := (Finset.mem_filter.mp hi').2
        change label i v = _
        rw [eq,hv]
      exact on_actual h v i hs)
    have u : (s \ group f).card + (group f).card = s.card :=
      Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
    omega
  have le : s ⊆ L.biUnion group := by
    intro i hi
    obtain ⟨y,hy⟩ := (h i).mp hi
    have ne : label i ≠ 0 := fun e => hy (DFunLike.congr_fun e y)
    exact Finset.mem_biUnion.mpr ⟨label i,Finset.mem_erase.mpr ⟨ne,Finset.mem_univ _⟩,
      Finset.mem_filter.mpr ⟨hi,rfl⟩⟩
  have many : 2 ≤ 2 ^ finrank F V := Nat.pow_le_pow_right (by decide : 0 < 2) pos
  obtain ⟨f,hf⟩ := Finset.card_pos.mp (show 0 < L.card by omega)
  have := bound f hf
  refine ⟨by omega,?_⟩
  calc
    _ ≤ (L.biUnion group).card := Finset.card_le_card le
    _ ≤ ∑ g ∈ L, (group g).card := Finset.card_biUnion_le
    _ ≤ ∑ _g ∈ L, (s.card-b) := Finset.sum_le_sum (fun g hg => by
      have := bound g hg
      omega)
    _ = _ := by simp [card]

theorem next_lower {r : V →ₗ[F] (I → F)} {k b b' : ℕ} (h : Lower r k b)
    (step : ∀ m : ℕ, b ≤ m → m ≤ (2^(k+1)-1)*(m-b) → b' ≤ m) :
    Lower r (k+1) b' := by
  classical
  intro P d s hs
  let q := r.domRestrict P
  have hp : Hyper q b := by
    intro f hf t ht
    let u := P.subtype.comp f.ker.subtype
    have inj : Function.Injective u := P.injective_subtype.comp f.ker.injective_subtype
    have dim : finrank F u.range = k := by
      rw [LinearMap.finrank_range_of_inj inj]
      exact Nat.add_right_cancel ((Dual.finrank_ker_add_one_of_ne_zero hf).trans d)
    apply h u.range dim t
    rintro ⟨_,w,rfl⟩
    exact ht w.val w.property
  let t := Finset.univ.filter (fun i => ∃ y, q y i ≠ 0)
  have actual : IsSupport q t := fun i => by simp [t]
  have le : t ⊆ s := by
    intro i hi
    obtain ⟨y,hy⟩ := (actual i).mp hi
    by_contra hn
    exact hy (hs y i hn)
  obtain ⟨m,lim⟩ := incidence actual hp (by omega)
  rw [d] at lim
  exact (step t.card m lim).trans (Finset.card_le_card le)

theorem triples {r : Vec F →ₗ[F] (I → F)} (p : Lower r 2 21) : Lower r 3 25 :=
  next_lower p (by intro m h1 h2; change m ≤ 7*(m-21) at h2; omega)

/-- On an actual support the label class at i can be removed by passing
to the hyperplane perpendicular to that label. -/
theorem ruling_width {r : Vec F →ₗ[F] (I → F)} {s : Finset I}
    (supp : IsSupport r s) (hp : Lower r 2 21) (size : s.card ≤ 27) :
    s.card = 27 ∧ ∀ i : s, ∃ t : Finset s, t.card ≤ 2 ∧
      ∀ j, Same ((readAt s).comp r) i j → j ∈ t := by
  classical
  let g := (readAt s).comp r
  have d : finrank F (Vec F) = 4 := by simp [Vec]
  have act : Active g := fun i => (supp i).mp i.property
  have hl := lower_hyper (triples hp) d
  have base := incidence supp hl (by omega)
  rw [d] at base
  have q : s.card ≤ 15*(s.card-25) := base.2
  have cs : s.card = 27 := by omega
  refine ⟨cs,?_⟩
  intro i
  let t := Finset.univ.filter (fun j => Same g i j)
  let f := (LinearMap.proj i).comp g
  have nz : f ≠ 0 := by
    obtain ⟨v,hv⟩ := act i
    exact fun e => hv (DFunLike.congr_fun e v)
  have lb := hl f nz (tᶜ.image Subtype.val) (by
    intro v hv j hj
    by_cases h : j ∈ s
    · have ht : (⟨j,h⟩ : s) ∈ t := by
        by_contra hn
        exact hj (Finset.mem_image.mpr ⟨⟨j,h⟩,Finset.mem_compl.mpr hn,rfl⟩)
      exact ((Finset.mem_filter.mp ht).2 v).symm.trans hv
    exact on_actual supp v j h)
  have b := lb.trans (Finset.card_image_le (s:=tᶜ))
  rw [Finset.card_compl,Fintype.card_coe] at b
  exact ⟨t,by omega,fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩⟩

end Audit43.Binary
end

-- Cost
/-! Cost means rank of a trilinear restriction.  The two unrestricted slots
are matrices.  Restrict the C slot and pivot away irrelevant variables from
both remaining slots, using the actual support of the restricted list. -/
noncomputable section
namespace Audit43
open Module

variable {K I : Type} [Field K] [Fintype I]

def Cost (H : Submodule K (Mat K)) (n : ℕ) : Prop :=
  ∀ (J : Type) [Fintype J] (h : H →ₗ[K] (J → K))
    (f g : Mat K →ₗ[K] (J → K)),
    (∀ z : H, ∀ x y, trABC x y z.val = tri (h z) (f x) (g y)) → n ≤ Fintype.card J

theorem restricted_identity {a b c : Mat K →ₗ[K] (I → K)} (e : Exact a b c)
    (H : Submodule K (Mat K)) (s : Finset I)
    (supp : IsSupport (c.domRestrict H) s) (z : H) (x y : Mat K) :
    trABC x y z.val = tri (readAt s (c z.val)) (readAt s (a x)) (readAt s (b y)) := by
  classical
  let w (i : I) := a x i * b y i * c z.val i
  calc
    _ = ∑ i, w i := e x y z.val
    _ = ∑ i ∈ s, w i := by
      symm
      apply Finset.sum_subset (Finset.subset_univ s)
      intro i _ hi
      have h : c z.val i = 0 := by
        by_contra hn
        exact hi ((supp i).mpr ⟨z,hn⟩)
      simp [w,h]
    _ = ∑ i : s, w i := Finset.sum_subtype s (fun _ => Iff.rfl) w
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      change a x i * b y i * c z.val i = c z.val i * a x i * b y i
      rw [mul_comm _ (c z.val i),mul_assoc]

/-- General two-sided support inequality, including zero-dimensional
irrelevant spaces. -/
theorem pays {a b c : Mat K →ₗ[K] (I → K)} (e : Exact a b c)
    {H : Submodule K (Mat K)} {n : ℕ} (cost : Cost H n)
    {s : Finset I} (supp : IsSupport (c.domRestrict H) s)
    {X Y : Type} [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]
    (x : X →ₗ[K] Mat K) (y : Y →ₗ[K] Mat K)
    (hx : ∀ z : H, ∀ p w, trABC (x p) w z.val = 0)
    (hy : ∀ z : H, ∀ v q, trABC v (y q) z.val = 0) :
    n + finrank K ((readAt s).comp (a.comp x)).range +
      finrank K ((readAt s).comp (b.comp y)).range ≤ s.card := by
  let h := (readAt s).comp (c.domRestrict H)
  let f := (readAt s).comp a
  let g := (readAt s).comp b
  let xx := (readAt s).comp (a.comp x)
  let yy := (readAt s).comp (b.comp y)
  have act : ∀ i : s, ∃ z, h z i ≠ 0 := fun i => (supp i).mp i.property
  have rep (z : H) (v w : Mat K) : tri (h z) (f v) (g w) = trABC v w z.val :=
    (restricted_identity e H s supp z v w).symm
  obtain ⟨t,f',g',size,del⟩ := two_sided_elimination h f g xx yy act
    (fun z p w => (rep z (x p) w).trans (hx z p w))
    (fun z v q => (rep z v (y q)).trans (hy z v q))
    (fun z p q => (rep z (x p) (y q)).trans (hx z p (y q)))
  have bound := cost t ((readAt t).comp h) ((readAt t).comp f') ((readAt t).comp g')
    (fun z v w => by
      rw [← rep,del]
      exact Finset.sum_subtype t (fun _ => Iff.rfl) (fun i => h z i * f' v i * g' w i))
  rw [Fintype.card_coe] at size bound
  change n + finrank K xx.range + finrank K yy.range ≤ s.card
  omega

/-- The other orientation of a ruling, with image line fixed. -/
def imageRuling (t : Vec K) : Vec K →ₗ[K] Mat K where
  toFun v i j := t i * v j
  map_add' := by intro x y; ext i j; simp [mul_add]
  map_smul' := by intro r x; ext i j; simp [mul_left_comm]

theorem common_kills (t v : Vec K) (y z : Mat K) (ht : mv z t = 0) :
    trABC (imageRuling t v) y z = 0 := by
  have h (k) : ∑ i, z k i * t i = 0 := congrFun ht k
  change ∑ i, ∑ j, t i * v j * ∑ k, y j k * z k i = 0
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro j _
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro k _
  have e (i) : t i * v j * (y j k * z k i) = (v j * y j k) * (z k i * t i) := by
    simp only [mul_comm,mul_left_comm]
  simp_rw [e,← Finset.mul_sum,h,mul_zero]

end Audit43
end

-- Planes
/-! Give all geometric hypotheses in terms of the same plane-support predicate. -/
noncomputable section
namespace Audit43.Binary
open Module

variable {I : Type} [Fintype I]

private theorem planeBit (b : F) : b = 0 ∨ b = 1 := by revert b; decide

omit [Fintype I] in
theorem pair_plane {r : Vec F →ₗ[F] (I → F)} {s : Finset I} {n : ℕ}
    (p : Lower r 2 n) {v w : Vec F} (nv : v ≠ 0) (nw : w ≠ 0) (ne : v ≠ w)
    (sv : onSet s (r v)) (sw : onSet s (r w)) : n ≤ s.card := by
  let V := Submodule.span F {v}
  let W := Submodule.span F {w}
  have lv : finrank F V = 1 := finrank_span_singleton nv
  have lw : finrank F W = 1 := finrank_span_singleton nw
  have lt : V < V ⊔ W := by
    refine lt_of_le_not_ge le_sup_left ?_
    intro h
    have mem : w ∈ V := h ((le_sup_right : W ≤ V ⊔ W) (Submodule.subset_span (by simp)))
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp mem
    rcases planeBit c with rfl | rfl
    · exact nw (by simpa using hc.symm)
    · exact ne (by simpa using hc)
  have d := Submodule.finrank_lt_finrank_of_lt lt
  have b := Submodule.finrank_sup_add_finrank_inf_eq V W
  apply p (V ⊔ W) (by omega) s
  intro z i hi
  obtain ⟨x,hx,y,hy,eq⟩ := Submodule.mem_sup.mp z.property
  obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hx
  obtain ⟨b,rfl⟩ := Submodule.mem_span_singleton.mp hy
  rw [← eq]
  simp [sv i hi,sw i hi]

theorem factor_row (f : Vec F →ₗ[F] F) (y : Vec F) (hy : f y = 1)
    (x : Mat F) (hx : ∀ z, f z = 0 → mv x z = 0) :
    ruling (fun j => f (fun k => if k = j then 1 else 0)) (mv x y) = x := by
  ext i j
  let e : Vec F := fun k => if k = j then 1 else 0
  have a := congrFun (hx (e - f e • y) (by simp [hy])) i
  have m (k) : x i k * (f e * y k) = x i k * y k * f e := by
    rw [mul_comm (f e),mul_assoc]
  change (∑ k, x i k * (e k - f e * y k)) = 0 at a
  simp_rw [mul_sub,m,Finset.sum_sub_distrib,← Finset.sum_mul] at a
  change (∑ k, x i k * y k) * f e = x i j
  rw [← sub_eq_zero.mp a]
  simp [e]

omit [Fintype I] in
theorem row_pairs {a : Mat F →ₗ[F] (I → F)}
    (p : ∀ u : Vec F, u ≠ 0 → Lower (a.comp (ruling u)) 2 18) : RowPairs a := by
  intro f x w t nx nw ne hx hw sx sw
  obtain ⟨y,hy⟩ : ∃ y, f y = 1 := by
    by_contra! h
    apply nx
    ext i j
    let e : Vec F := fun k => if k = j then 1 else 0
    simpa [e,mv] using congrFun (hx e ((planeBit _).resolve_right (h e))) i
  let u : Vec F := fun j => f (fun k => if k = j then 1 else 0)
  have ex : ruling u (mv x y) = x := factor_row f y hy x hx
  have ew : ruling u (mv w y) = w := factor_row f y hy w hw
  have nu : u ≠ 0 := by
    intro z
    apply nx
    rw [← ex,z]
    ext i j
    simp [ruling]
  apply pair_plane (p u nu) (v := mv x y) (w := mv w y)
  · intro h
    exact nx (by rw [← ex,h,map_zero])
  · intro h
    exact nw (by rw [← ew,h,map_zero])
  · intro h
    exact ne (ex.symm.trans ((congrArg (ruling u) h).trans ew))
  · simpa only [LinearMap.comp_apply,ex] using (show onSet t (a x) from sx)
  · simpa only [LinearMap.comp_apply,ew] using (show onSet t (a w) from sw)

/-- Both orientations of the plane bound for a slot. -/
def Planes (a : Mat F →ₗ[F] (I → F)) : Prop :=
  ∀ v : Vec F, v ≠ 0 → Lower (a.comp (ruling v)) 2 21 ∧ Lower (a.comp (imageRuling v)) 2 21

theorem two_pivots {r : Vec F →ₗ[F] (I → F)} (p : Lower r 2 21)
    (n : Fintype.card I ≤ 42) (s : Finset I) (cs : 18 ≤ s.card) :
    2 ≤ finrank F ((readAt s).comp r).range := by
  classical
  let f := (readAt s).comp r
  have df := f.finrank_range_add_finrank_ker
  have dm : finrank F (Vec F) = 4 := by simp [Vec]
  have tr := triples p
  have fu : Lower r 4 27 :=
    next_lower tr (by intro m he hh; change m ≤ 15*(m-25) at hh; omega)
  have h (z : f.ker) : onSet sᶜ (r z.val) := by
    intro i hi
    have mem : i ∈ s := by simpa using hi
    exact congrFun (LinearMap.mem_ker.mp z.property) ⟨i,mem⟩
  have card := Finset.card_compl s
  change 2 ≤ finrank F f.range
  by_contra! bad
  by_cases k : finrank F f.ker = 3
  · have := tr f.ker k _ h
    omega
  · have := fu f.ker (by omega) _ h
    omega

end Audit43.Binary
end

-- Symmetry
/-! Both orientations in all three slots of the trace. -/
noncomputable section
namespace Audit43
variable {I K : Type} [Fintype I] [Field K]

def transpose4 : Mat K →ₗ[K] Mat K where
  toFun x i j := x j i
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

theorem trace_cycle (x y z : Mat K) : trABC x y z = trABC y z x := by
  unfold trABC
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_comm]
  simp only [mul_comm,mul_left_comm]

theorem trace_reverse (x y z : Mat K) :
    trABC x y z = trABC (transpose4 z) (transpose4 y) (transpose4 x) := by
  unfold trABC
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  simp only [transpose4,LinearMap.coe_mk,AddHom.coe_mk,mul_comm,mul_left_comm]

theorem Exact.cycle {a b c : Mat K →ₗ[K] (I → K)} (e : Exact a b c) : Exact b c a := by
  intro x y z
  rw [← trace_cycle z x y,e]
  simp only [tri,mul_comm,mul_left_comm]

theorem Exact.reverse {a b c : Mat K →ₗ[K] (I → K)} (e : Exact a b c) :
    Exact (c.comp transpose4) (b.comp transpose4) (a.comp transpose4) := by
  intro x y z
  rw [trace_reverse x y z,e]
  simp only [tri,LinearMap.comp_apply,mul_comm,mul_left_comm]

namespace Binary

omit [Fintype I] in
theorem flip_row (a : Mat F →ₗ[F] (I → F)) (v : Vec F) :
    (a.comp transpose4).comp (ruling v) = a.comp (imageRuling v) := by
  apply LinearMap.ext
  intro y
  simp only [LinearMap.comp_apply]
  apply congrArg a
  ext i j
  exact mul_comm _ _

omit [Fintype I] in
theorem flip_col (a : Mat F →ₗ[F] (I → F)) (v : Vec F) :
    (a.comp transpose4).comp (imageRuling v) = a.comp (ruling v) := by
  apply LinearMap.ext
  intro y
  simp only [LinearMap.comp_apply]
  apply congrArg a
  ext i j
  exact mul_comm _ _

omit [Fintype I] in
theorem Planes.flip {a : Mat F →ₗ[F] (I → F)} (p : Planes a) : Planes (a.comp transpose4) := by
  intro v hv
  rw [flip_row,flip_col]
  exact ⟨(p v hv).2,(p v hv).1⟩

def FullRulings (a : Mat F →ₗ[F] (I → F)) : Prop :=
  ∀ v : Vec F, v ≠ 0 → Lower (a.comp (ruling v)) 4 28 ∧
    Lower (a.comp (imageRuling v)) 4 28

end Binary
end Audit43
end

noncomputable section
namespace Audit43.Binary
open Module

-- Geometry
/-! Evaluation, projection and dimension of a preimage. -/
section
variable {I : Type} [Fintype I]

def evaluate (U : Submodule F (Mat F)) : Vec F →ₗ[F] (U →ₗ[F] Vec F) where
  toFun v :=
    { toFun := fun x => mv x.val v
      map_add' := by intro x y; ext i; simp [mv,add_mul,Finset.sum_add_distrib]
      map_smul' := by intro r x; ext i; simp [mv,mul_assoc,Finset.mul_sum] }
  map_add' := by intro v w; ext x i; simp [mv,mul_add,Finset.sum_add_distrib]
  map_smul' := by intro r v; ext x i; simp [mv,mul_left_comm,Finset.mul_sum]

def project (c : Mat F →ₗ[F] (I → F)) (U : Submodule F (Mat F)) (s : Finset I) :=
  (readAt s).comp (c.domRestrict U)

theorem original_support {c : Mat F →ₗ[F] (I → F)}
    {U : Submodule F (Mat F)} {s : Finset I} (cs : s.card = 27) (n : Fintype.card I ≤ 42)
    (H : Submodule F U) (t : Finset s)
    (loc : ∀ x ∈ H, onSet t (project c U s x)) :
    H.map U.subtype ≤ U ∧ finrank F (H.map U.subtype) = finrank F H ∧
    ∃ p : Finset I, IsSupport (c.domRestrict (H.map U.subtype)) p ∧
      p.card ≤ 15 + t.card := by
  classical
  let K := H.map U.subtype
  let p := Finset.univ.filter fun i => ∃ z : K, c z.val i ≠ 0
  have actual : IsSupport (c.domRestrict K) p := fun i => by simp [p]
  have sub : p ⊆ sᶜ ∪ t.image Subtype.val := by
    intro i hi
    obtain ⟨⟨_,x,hx,rfl⟩,hn⟩ := (actual i).mp hi
    by_cases h : i ∈ s
    · have mem : (⟨i,h⟩ : s) ∈ t := by
        by_contra bad
        exact hn (loc x hx _ bad)
      exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_,mem,rfl⟩)
    · exact Finset.mem_union_left _ (Finset.mem_compl.mpr h)
  refine ⟨?_,Submodule.finrank_map_subtype_eq U H,p,actual,?_⟩
  · rintro _ ⟨x,_,rfl⟩
    exact x.property
  have b := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
  rw [Finset.card_compl] at b
  have size : (t.image Subtype.val).card ≤ t.card := Finset.card_image_le
  omega

variable {Y : Type} [AddCommGroup Y] [Module F Y] [FiniteDimensional F Y]

theorem preimage_dim (z : Y →ₗ[F] (I → F))
    {P D : Submodule F (I → F)} (zp : z.range ≤ D) (le : P ≤ D) :
    finrank F Y + finrank F P ≤ finrank F (P.comap z) + finrank F D := by
  let g := z.coprod P.subtype
  have sub : g.range ≤ D := by
    rintro _ ⟨⟨x,p⟩,rfl⟩
    exact D.add_mem (zp (LinearMap.mem_range_self z x)) (le p.property)
  have rk := Submodule.finrank_mono sub
  have rel (w : g.ker) : z w.val.1 + w.val.2.val = 0 := w.property
  let j : g.ker →ₗ[F] P.comap z :=
    { toFun := fun w => ⟨w.val.1,show z w.val.1 ∈ P by
        rw [eq_neg_of_add_eq_zero_left (rel w)]
        exact P.neg_mem w.val.2.property⟩
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have inj : Function.Injective j := by
    intro w u e
    have eh : w.val.1 = u.val.1 := congrArg (fun a : P.comap z => a.val) e
    have h := rel w
    rw [eh] at h
    exact Subtype.ext (Prod.ext eh (Subtype.ext (add_left_cancel (h.trans (rel u).symm))))
  have d := LinearMap.finrank_le_finrank_of_injective inj
  have sum := g.finrank_range_add_finrank_ker
  rw [finrank_prod] at sum
  omega
end

-- Checks
/-! A common kernel for a family of rank-one checks. -/
section
variable {Y W : Type} [AddCommGroup Y] [Module F Y] [FiniteDimensional F Y]
  [AddCommGroup W] [Module F W] [FiniteDimensional F W]

theorem common_kernel (S : Set (Y →ₗ[F] W))
    (short : ∀ f ∈ S, finrank F (LinearMap.range f) ≤ 1) :
    ∃ P : Submodule F Y, finrank F Y ≤ finrank F P + finrank F (Submodule.span F S) ∧
      ∀ f ∈ Submodule.span F S, ∀ y : P, f y.val = 0 := by
  let T := Submodule.span F S
  have build (k : ℕ) (hk : k ≤ finrank F T) :
      ∃ (L : Submodule F (Y →ₗ[F] W)) (P : Submodule F Y),
        L ≤ T ∧ k ≤ finrank F L ∧ finrank F Y ≤ finrank F P + k ∧
        ∀ f ∈ L, ∀ y : P, f y.val = 0 := by
    induction k with
    | zero =>
      refine ⟨⊥,⊤,bot_le,Nat.zero_le _,by simp,?_⟩
      intro f hf y
      rw [show f = 0 by simpa using hf]
      rfl
    | succ k ih =>
      obtain ⟨L,P,le,d,c,zero⟩ := ih (by omega)
      by_cases h : k+1 ≤ finrank F L
      · exact ⟨L,P,le,h,by omega,zero⟩
      obtain ⟨f,hf,miss⟩ : ∃ f ∈ S, f ∉ L := by
        by_contra! b
        have sub : T ≤ L := Submodule.span_le.mpr (by exact fun f hf => b f hf)
        have := Submodule.finrank_mono sub
        omega
      let A := Submodule.span F {f}
      have sub : A ≤ T := Submodule.span_le.mpr (by
        intro v hv
        rw [Set.mem_singleton_iff.mp hv]
        exact Submodule.subset_span hf)
      have lt : L < L ⊔ A := by
        apply lt_of_le_not_ge le_sup_left
        exact fun e => miss (e ((le_sup_right : A ≤ L ⊔ A) (Submodule.subset_span (by simp))))
      have r := Submodule.finrank_lt_finrank_of_lt lt
      have hb := Submodule.finrank_sup_add_finrank_inf_eq P f.ker
      have hk' := f.finrank_range_add_finrank_ker
      have lb := Submodule.finrank_le (P ⊔ f.ker)
      have lim := short f hf
      refine ⟨L ⊔ A,P ⊓ f.ker,sup_le le sub,by omega,by omega,?_⟩
      intro u hu y
      obtain ⟨g,hg,w,hw,rfl⟩ := Submodule.mem_sup.mp hu
      obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hw
      have hz := zero g hg ⟨y.val,y.property.1⟩
      have hy := LinearMap.mem_ker.mp y.property.2
      change g y.val = 0 at hz
      simp [hz,hy]
  obtain ⟨L,P,le,d,c,zero⟩ := build _ le_rfl
  have eq := Submodule.eq_of_le_of_finrank_le le d
  rw [eq] at zero
  exact ⟨P,c,zero⟩
end

-- Expansion
/-! A general four-column bound over the binary field. A generator is a
map Y → (X → V) which vanishes in the X slot on a fixed hyperplane. -/
section
namespace Expansion
variable {X Y V I : Type} [AddCommGroup X] [Module F X] [FiniteDimensional F X]
    [AddCommGroup Y] [Module F Y] [FiniteDimensional F Y]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V]

/-- All evaluations vanishing on the indicated input subspace. -/
def blind (E : Submodule F (X →ₗ[F] V)) (L : Submodule F X) : Submodule F (X →ₗ[F] V) where
  carrier := {a | a ∈ E ∧ ∀ x ∈ L, a x = 0}
  zero_mem' := ⟨E.zero_mem,by simp⟩
  add_mem' := by
    rintro a b ⟨ha,aa⟩ ⟨hb,bb⟩
    exact ⟨E.add_mem ha hb,fun x h => by simp [aa x h,bb x h]⟩
  smul_mem' := by
    rintro c a ⟨ha,aa⟩
    exact ⟨E.smul_mem c ha,fun x h => by simp [aa x h]⟩

/-- Losing at most one evaluation on two equations and none on one. -/
structure Expands (E : Submodule F (X →ₗ[F] V)) : Prop where
  single : ∀ l : X →ₗ[F] F, ∀ a ∈ E, (∀ x, l x = 0 → a x = 0) → a = 0
  pair : ∀ l k : X →ₗ[F] F, finrank F (blind E (l.ker ⊓ k.ker)) ≤ 1

def Simple (a : Y →ₗ[F] (X →ₗ[F] V)) :=
  ∃ l : X →ₗ[F] F, ∀ y x, l x = 0 → a y x = 0

/-- Composition in the target variable. -/
def post {U W : Type} [AddCommGroup U] [Module F U] [AddCommGroup W] [Module F W]
    (Y : Type) [AddCommGroup Y] [Module F Y] (f : U →ₗ[F] W) :
    (Y →ₗ[F] U) →ₗ[F] (Y →ₗ[F] W) where
  toFun a := f.comp a
  map_add' := by intro a b; ext; simp
  map_smul' := by intro c a; ext; simp

def mark (Y : Type) [AddCommGroup Y] [Module F Y] (E : Submodule F (X →ₗ[F] V)) :=
  post Y E.mkQ

omit [FiniteDimensional F X] [FiniteDimensional F Y] [FiniteDimensional F V] in
theorem mark_zero (E : Submodule F (X →ₗ[F] V)) (a : Y →ₗ[F] (X →ₗ[F] V)) (y : Y) :
    mark Y E a y = 0 ↔ a y ∈ E := by
  change E.mkQ (a y) = 0 ↔ _
  rw [← LinearMap.mem_ker,Submodule.ker_mkQ]

omit [FiniteDimensional F X] [FiniteDimensional F Y] [FiniteDimensional F V] in
theorem seen {E : Submodule F (X →ₗ[F] V)} (h : Expands E)
    {a : Y →ₗ[F] (X →ₗ[F] V)} (simple : Simple a) (y : Y)
    (zero : mark Y E a y = 0) : a y = 0 := by
  obtain ⟨l,hl⟩ := simple
  exact h.single l _ ((mark_zero E a y).mp zero) (hl y)

theorem repeated {E : Submodule F (X →ₗ[F] V)} (h : Expands E)
    {a b : Y →ₗ[F] (X →ₗ[F] V)} (sa : Simple a) (sb : Simple b)
    (ne : a ≠ b) (same : mark Y E a = mark Y E b) :
    finrank F (mark Y E a).range ≤ 1 := by
  obtain ⟨l,hl⟩ := sa
  obtain ⟨k,hk⟩ := sb
  let d := a - b
  have dm (y) : d y ∈ E := (mark_zero E d y).mp (by
    simp only [d,map_sub,same,sub_self,LinearMap.zero_apply])
  have le : d.range ≤ blind E (l.ker ⊓ k.ker) := by
    rintro _ ⟨y,rfl⟩
    refine ⟨dm y,?_⟩
    intro x hx
    change a y x - b y x = 0
    rw [hl y x hx.1,hk y x hx.2,sub_zero]
  have one := (Submodule.finrank_mono le).trans (h.pair l k)
  obtain ⟨x,hx,nx⟩ : ∃ x, k x = 0 ∧ l x ≠ 0 := by
    by_contra! no
    apply ne
    apply sub_eq_zero.mp
    apply LinearMap.ext
    intro y
    apply h.single k _ (dm y)
    intro x he
    change a y x - b y x = 0
    rw [hl y x (no x he),hk y x he,sub_zero]
  have sub : d.ker ≤ (mark Y E a).ker := by
    intro y hy
    have eq : a y = b y := sub_eq_zero.mp (LinearMap.mem_ker.mp hy)
    have van : a y x = 0 := by rw [eq,hk y x hx]
    have zy : a y = 0 := by
      apply LinearMap.ext
      intro z
      have e := hl y (z - (l z / l x) • x) (by
        rw [map_sub,map_smul,smul_eq_mul,div_mul_cancel₀ _ nx,sub_self])
      simpa [van] using e
    exact LinearMap.mem_ker.mpr ((mark_zero E a y).mpr (by rw [zy]; exact E.zero_mem))
  have m := Submodule.finrank_mono sub
  have s := (mark Y E a).finrank_range_add_finrank_ker
  have t := d.finrank_range_add_finrank_ker
  omega

end Expansion
end

end Audit43.Binary
end

noncomputable section
namespace Audit43.Binary.Expansion
open Module

-- Cover
/-! Span of simple generators covering every map into a fixed space. -/
section
variable {X Y V I : Type} [AddCommGroup X] [Module F X] [FiniteDimensional F X]
    [AddCommGroup Y] [Module F Y] [FiniteDimensional F Y]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] [Fintype I]

def Covers (E : Submodule F (X →ₗ[F] V)) (g : I → (Y →ₗ[F] X →ₗ[F] V)) :=
  ∀ l : Y →ₗ[F] E, E.subtype.comp l ∈ Submodule.span F (Set.range g)

omit [FiniteDimensional F X] [FiniteDimensional F V] in
theorem core_dim (Y : Type) [AddCommGroup Y] [Module F Y] [FiniteDimensional F Y]
    (E : Submodule F (X →ₗ[F] V)) :
    finrank F (post Y E.subtype).range = finrank F Y * finrank F E := by
  have inj : Function.Injective (post Y E.subtype) := by
    intro a b e
    apply LinearMap.ext
    intro y
    exact Subtype.ext (DFunLike.congr_fun e y)
  rw [LinearMap.finrank_range_of_inj inj,finrank_linearMap]

theorem span_budget (E : Submodule F (X →ₗ[F] V)) (g : I → (Y →ₗ[F] X →ₗ[F] V))
    (cov : Covers E g) :
    finrank F Y * finrank F E + finrank F (Submodule.span F (Set.range (fun i => mark Y E (g i))))
      ≤ Fintype.card I := by
  let S := Submodule.span F (Set.range g)
  let p := (mark Y E).domRestrict S
  have le : Submodule.span F (Set.range (fun i => mark Y E (g i))) ≤ p.range := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact ⟨⟨g i,Submodule.subset_span ⟨i,rfl⟩⟩,rfl⟩
  have sub : (post Y E.subtype).range ≤ p.ker.map S.subtype := by
    rintro _ ⟨l,rfl⟩
    refine ⟨⟨E.subtype.comp l,cov l⟩,?_,rfl⟩
    apply LinearMap.mem_ker.mpr
    apply LinearMap.ext
    exact fun y => (mark_zero _ _ _).mpr (l y).property
  have one := Submodule.finrank_mono le
  have two := Submodule.finrank_mono sub
  rw [core_dim,Submodule.finrank_map_subtype_eq] at two
  have total := LinearMap.finrank_range_add_finrank_ker (K:=F) (V:=↥S) (V₂:=(Y →ₗ[F] ((X →ₗ[F] V) ⧸ E))) p
  have size : finrank F S ≤ Fintype.card I := finrank_range_le_card g
  omega

omit [Fintype I] [FiniteDimensional F X] [FiniteDimensional F V] [FiniteDimensional F Y] in
theorem restrict_cover (E : Submodule F (X →ₗ[F] V)) (g : I → (Y →ₗ[F] X →ₗ[F] V))
    (cov : Covers E g) (P : Submodule F Y) (t : Finset I)
    (van : ∀ i, i ∉ t → ∀ y : P, g i y.val = 0) :
    Covers E (fun i : t => (g i.val).domRestrict P) := by
  let r : (Y →ₗ[F] X →ₗ[F] V) →ₗ[F] (P →ₗ[F] X →ₗ[F] V) :=
    { toFun := fun a => a.domRestrict P
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  let S := Submodule.span F (Set.range fun i : t => (g i.val).domRestrict P)
  have le : Submodule.span F (Set.range g) ≤ S.comap r := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    change (g i).domRestrict P ∈ S
    by_cases hi : i ∈ t
    · exact Submodule.subset_span ⟨⟨i,hi⟩,rfl⟩
    have z : (g i).domRestrict P = 0 := LinearMap.ext (van i hi)
    rw [z]
    exact S.zero_mem
  intro l
  obtain ⟨k,hk⟩ := l.exists_extend
  rw [← hk]
  exact le (cov k)
end

-- ColumnStep
/-! A single column descent proves the four-column lower bound and
produces a short column in the equality case. -/
section
variable {X Y V I : Type} [AddCommGroup X] [Module F X] [FiniteDimensional F X]
    [AddCommGroup Y] [Module F Y] [FiniteDimensional F Y]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] [Fintype I]

def checks (E : Submodule F (X →ₗ[F] V)) (g : I → (Y →ₗ[F] X →ₗ[F] V)) :=
  Submodule.span F (Set.range fun i => mark Y E (g i))

private theorem count_gap {n d w : ℕ} (hn : 1 ≤ n) (hn' : n ≤ 4) (hd : d ≤ n)
    (wide : 2 ≤ w) (extra : d < n ∨ 3 ≤ w) : 2^d ≤ n * w + d := by
  rcases extra with lt|big
  · have bd : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by omega
    have := Nat.mul_le_mul_left n wide
    rcases bd with h|h|h|h <;> rw [h] <;> simp <;> omega
  have bd : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 := by omega
  have := Nat.mul_le_mul_left n big
  rcases bd with h|h|h|h|h <;> rw [h] <;> simp <;> omega

/-- The strict gap comes from the missing zero check. We count a basis of
generators, so repeated and redundant terms in the input cause no problem. -/
theorem small_check (E : Submodule F (X →ₗ[F] V)) (g : I → (Y →ₗ[F] X →ₗ[F] V))
    (h : Expands E) (cov : Covers E g) (sim : ∀ i, Simple (g i))
    (wide : 2 ≤ finrank F E) (lo : 1 ≤ finrank F Y) (hi : finrank F Y ≤ 4)
    (lim : finrank F (checks E g) ≤ finrank F Y)
    (extra : finrank F (checks E g) < finrank F Y ∨ 3 ≤ finrank F E) :
    ∃ q ∈ checks E g, q ≠ 0 ∧ finrank F q.range ≤ 1 := by
  classical
  by_contra! no
  obtain ⟨J,a,ia,span,lin⟩ := exists_linearIndependent' F g
  let : Fintype J := Fintype.ofInjective a ia
  let G := g ∘ a
  let Q := checks E G
  let : Module.Free F Q := Module.Free.of_divisionRing F Q
  let : Fintype Q := Fintype.ofEquiv _ (finBasis F Q).equivFun.toEquiv.symm
  let f : J → Q := fun i => ⟨mark Y E (G i),Submodule.subset_span ⟨i,rfl⟩⟩
  have nz (i : J) : (f i).val ≠ 0 := by
    intro eq
    apply lin.ne_zero i
    exact LinearMap.ext (fun y => seen h (sim (a i)) y (DFunLike.congr_fun eq y))
  have inj : Function.Injective f := by
    intro i j eq
    by_contra ne
    have small := repeated h (sim (a i)) (sim (a j))
      (fun e => ne (lin.injective e)) (congrArg Subtype.val eq)
    exact (no (f i).val (Submodule.subset_span ⟨a i,rfl⟩) (nz i)).not_ge small
  have notOnto : ¬Function.Surjective f := by
    intro onto
    obtain ⟨i,hi⟩ := onto 0
    exact nz i (congrArg Subtype.val hi)
  have cnt := Fintype.card_lt_of_injective_not_surjective f inj notOnto
  rw [Fintype.card_congr (finBasis F Q).equivFun.toEquiv,
    Fintype.card_fun,Fintype.card_fin,ZMod.card] at cnt
  have le : Q ≤ checks E g := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact Submodule.subset_span ⟨a i,rfl⟩
  have gap := count_gap lo hi ((Submodule.finrank_mono le).trans lim) wide
    (extra.imp_left fun lt => lt_of_le_of_lt (Submodule.finrank_mono le) lt)
  have sub : Covers E G := by intro l; unfold G; rw [span]; exact cov l
  have bud : finrank F Y * finrank F E + finrank F Q ≤ Fintype.card J := span_budget E G sub
  omega

variable {D : Type} [AddCommGroup D] [Module F D] [FiniteDimensional F D]

omit [Fintype I] in
/-- Restriction to the kernel loses a dimension of the checks. -/
theorem lose_check (q : I → (Y →ₗ[F] D)) (v : Y →ₗ[F] D)
    (mem : v ∈ Submodule.span F (Set.range q)) (ne : v ≠ 0) :
    finrank F (Submodule.span F (Set.range fun i => (q i).domRestrict v.ker)) <
      finrank F (Submodule.span F (Set.range q)) := by
  let W := Submodule.span F (Set.range q)
  let r : W →ₗ[F] (v.ker →ₗ[F] D) :=
    { toFun := fun x => x.val.domRestrict v.ker
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have sub : Submodule.span F (Set.range fun i => (q i).domRestrict v.ker) ≤ r.range := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact ⟨⟨q i,Submodule.subset_span ⟨i,rfl⟩⟩,rfl⟩
  have z : (⟨v,mem⟩ : W) ∈ r.ker :=
    LinearMap.mem_ker.mpr (LinearMap.ext fun y => (LinearMap.mem_ker.mp y.property))
  have pos : finrank F r.ker ≠ 0 := by
    intro d
    rw [Submodule.finrank_eq_zero.mp d] at z
    exact ne (congrArg Subtype.val (show (⟨v,mem⟩ : W) = 0 from z))
  have f := r.finrank_range_add_finrank_ker
  exact lt_of_le_of_lt (Submodule.finrank_mono sub) (show finrank F r.range < finrank F W by omega)

omit [Fintype I] in
/-- A one-dimensional span of checks adds at most one dimension to the
ordinary evaluation space on any column. -/
theorem at_column (E : Submodule F (X →ₗ[F] V)) (g : I → (Y →ₗ[F] X →ₗ[F] V))
    (small : finrank F (checks E g) ≤ 1) (y : Y) :
    finrank F (Submodule.span F (Set.range fun i => g i y)) ≤ finrank F E + 1 := by
  let B := Submodule.span F (Set.range fun i => g i y)
  let r := E.mkQ.domRestrict B
  let f : checks E g →ₗ[F] ((X →ₗ[F] V) ⧸ E) :=
    { toFun := fun x => x.val y
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have le : r.range ≤ f.range := by
    rw [show r = E.mkQ.domRestrict B by rfl, LinearMap.range_domRestrict, Submodule.map_le_iff_le_comap]
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact ⟨⟨mark Y E (g i),Submodule.subset_span ⟨i,rfl⟩⟩,rfl⟩
  have ker : r.ker.map B.subtype ≤ E := by
    rintro _ ⟨x,hx,rfl⟩
    rw [← Submodule.ker_mkQ E]
    exact hx
  have a := (Submodule.finrank_mono le).trans f.finrank_range_le
  have b := Submodule.finrank_mono ker
  rw [Submodule.finrank_map_subtype_eq] at b
  have eq := r.finrank_range_add_finrank_ker
  change finrank F B ≤ _
  omega

/-- In the strict case, width two suffices. At equality, width three
suffices to obtain a nonzero column with at most one extra dimension. -/
theorem descent (E : Submodule F (X →ₗ[F] V)) (h : Expands E)
    (wide : 2 ≤ finrank F E) (g : I → (Y →ₗ[F] X →ₗ[F] V))
    (cov : Covers E g) (sim : ∀ i, Simple (g i))
    (lo : 1 ≤ finrank F Y) (hi : finrank F Y ≤ 4)
    (lim : finrank F (checks E g) ≤ finrank F Y)
    (extra : finrank F (checks E g) < finrank F Y ∨ 3 ≤ finrank F E) :
    finrank F Y ≤ finrank F (checks E g) ∧
      ∃ y : Y, y ≠ 0 ∧
        finrank F (Submodule.span F (Set.range fun i => g i y)) ≤ finrank F E + 1 := by
  generalize bound : finrank F Y = n at *
  induction n using Nat.strong_induction_on generalizing Y with
  | ind n ih =>
    obtain ⟨q,hq,ne,d⟩ := small_check E g h cov sim wide (by omega) (by omega) (by omega) (by omega)
    by_cases last : n = 1
    · have nz : finrank F (checks E g) ≠ 0 := by
        intro zero
        rw [Submodule.finrank_eq_zero.mp zero] at hq
        exact ne (Submodule.mem_bot F |>.mp hq)
      have : Nontrivial Y := Module.finrank_pos_iff.mp (show 0 < finrank F Y by omega)
      obtain ⟨y,hy⟩ := exists_ne (0 : Y)
      exact ⟨by omega,y,hy,at_column E g (by omega) y⟩
    have pos : finrank F q.range ≠ 0 :=
      fun z => ne (LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp z))
    let G := fun i => (g i).domRestrict q.ker
    have loss : finrank F (checks E G) < finrank F (checks E g) :=
      lose_check (fun i => mark Y E (g i)) q hq ne
    have red : Covers E G := by
      have r : Covers E (fun i : (Finset.univ : Finset I) => (g i.val).domRestrict q.ker) :=
        restrict_cover E g cov q.ker _ (by simp)
      intro l
      exact (Submodule.span_mono (show Set.range (fun i : (Finset.univ : Finset I) =>
        (g i.val).domRestrict q.ker) ⊆ Set.range G from by
          rintro _ ⟨i,rfl⟩; exact ⟨i.val,rfl⟩)) (r l)
    have simple (i : I) : Simple (G i) := by
      obtain ⟨l,z⟩ := sim i
      exact ⟨l,fun y => z y.val⟩
    have eq := q.finrank_range_add_finrank_ker
    obtain ⟨ge,y,hy,b⟩ := ih (finrank F q.ker) (by omega) G red simple
      (by omega) (by omega) (by omega) (by omega) (by omega)
    exact ⟨by omega,y.val,fun e => hy (Subtype.ext e),b⟩

theorem one_column (E : Submodule F (X →ₗ[F] V)) (h : Expands E)
    (wide : 3 ≤ finrank F E) (g : I → (Y →ₗ[F] X →ₗ[F] V))
    (cov : Covers E g) (sim : ∀ i, Simple (g i))
    (lo : 1 ≤ finrank F Y) (hi : finrank F Y ≤ 4)
    (lim : finrank F (checks E g) ≤ finrank F Y) :
    ∃ y : Y, y ≠ 0 ∧
      finrank F (Submodule.span F (Set.range fun i => g i y)) ≤ finrank F E + 1 := by
  exact (descent E h (by omega) g cov sim lo hi lim (Or.inr wide)).2

theorem four_more (E : Submodule F (X →ₗ[F] V)) (h : Expands E)
    (g : I → (Y →ₗ[F] X →ₗ[F] V)) (cov : Covers E g) (sim : ∀ i, Simple (g i))
    (dy : finrank F Y = 4) (de : 2 ≤ finrank F E) :
    4 * finrank F E + 4 ≤ Fintype.card I := by
  have budget : finrank F Y * finrank F E + finrank F (checks E g) ≤ Fintype.card I :=
    span_budget E g cov
  by_contra! bad
  rw [dy] at budget
  have low := (descent E h de g cov sim (by omega) dy.le (by omega)
    (Or.inl (by omega))).1
  omega
end

end Audit43.Binary.Expansion
end

-- Frame
/-! From the coordinate trace identity to a span of generators. -/
noncomputable section
namespace Audit43.Binary.Costing
open Module Expansion

abbrev V := Vec F
abbrev M := Mat F
abbrev Space := Submodule F M
def width (H : Space) := finrank F (evaluate H).range
def orth (H : Space) := (evaluate H).ker

def unit (i : Fin 4) : V := fun j => if j = i then 1 else 0

theorem vdim : finrank F V = 4 := by simp [V,Vec]

theorem dims (H : Space) : width H + finrank F (orth H) = 4 :=
  (evaluate H).finrank_range_add_finrank_ker.trans vdim

theorem mem_orth {H : Space} {v : V} : v ∈ orth H ↔ ∀ x ∈ H, mv x v = 0 := by
  constructor
  · intro h x hx
    exact DFunLike.congr_fun (LinearMap.mem_ker.mp h) ⟨x,hx⟩
  · intro h
    exact LinearMap.mem_ker.mpr (LinearMap.ext fun x => h _ x.property)

theorem orth_anti {H K : Space} (sub : K ≤ H) : orth H ≤ orth K :=
  fun _ h => mem_orth.mpr (fun x hx => mem_orth.mp h x (sub hx))

theorem width_mono {H K : Space} (sub : K ≤ H) : width K ≤ width H := by
  have := Submodule.finrank_mono (orth_anti sub)
  have a := dims H
  have b := dims K
  omega

theorem on_units {Z : Type} [AddCommGroup Z] [Module F Z] {f g : V →ₗ[F] Z}
    (eq : ∀ i, f (unit i) = g (unit i)) : f = g := by
  apply LinearMap.ext
  intro x
  have e : (∑ i, x i • unit i) = x := by
    ext j
    simp [Finset.sum_apply,unit]
  rw [← e,map_sum,map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul,map_smul,eq]

theorem entry (x : M) (j : Fin 4) : mv x (unit j) = fun i => x i j := by
  ext i
  simp [mv,unit]

theorem probe (x z : M) (j k : Fin 4) :
    trABC x (ruling (unit k) (unit j)) z = mv z (fun i => x i j) k := by
  rw [trace_ruling,entry]
  have eq (i) : rowAction (unit k) z i = z k i := by
    change ∑ l, unit k l * z l i = _
    simp [unit]
  simp_rw [eq]
  exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)

variable {I : Type} [Fintype I]

/-- Slice of the exact multiplication identity. -/
def Formula (H : Space) (h : H →ₗ[F] (I → F)) (a b : M →ₗ[F] (I → F)) :=
  ∀ z : H, ∀ x y, trABC x y z.val = tri (h z) (a x) (b y)

def generator {H : Space} (h : H →ₗ[F] (I → F)) (b : M →ₗ[F] (I → F)) (i : I) :
    V →ₗ[F] (H →ₗ[F] V) where
  toFun y :=
    { toFun := fun z k => h z i * b (ruling (unit k) y) i
      map_add' := by intro x z; ext k; simp [add_mul]
      map_smul' := by intro r x; ext k; simp [mul_assoc] }
  map_add' := by intro v w; ext z k; simp [mul_add]
  map_smul' := by intro r v; ext z k; simp [mul_left_comm]

omit [Fintype I] in
theorem simple_gen {H : Space} (h : H →ₗ[F] (I → F)) (b : M →ₗ[F] (I → F)) (i : I) :
    Simple (generator h b i) := by
  refine ⟨(LinearMap.proj i).comp h,?_⟩
  intro y x hx
  ext k
  exact show h x i * _ = 0 by rw [show h x i = 0 from hx,zero_mul]

theorem covers_trace {H : Space} {h : H →ₗ[F] (I → F)} {a b : M →ₗ[F] (I → F)}
    (rep : Formula H h a b) : Covers (evaluate H).range (generator h b) := by
  intro l
  have pre (j : Fin 4) : ∃ t, evaluate H t = (l (unit j)).val := (l (unit j)).property
  choose t ht using pre
  let x : M := fun i j => t j i
  have eq : (evaluate H).range.subtype.comp l = ∑ i, a x i • generator h b i := by
    apply on_units
    intro j
    apply LinearMap.ext
    intro z
    ext k
    have hv : (l (unit j)).val z k = mv z.val (fun i => x i j) k := by rw [← ht]; rfl
    change (l (unit j)).val z k = _
    rw [hv,← probe,rep]
    simp only [tri,LinearMap.sum_apply,LinearMap.smul_apply,Finset.sum_apply,Pi.smul_apply,
      smul_eq_mul]
    apply Finset.sum_congr rfl
    intro i _
    change h z i * a x i * _ = a x i * (h z i * _)
    rw [mul_comm (h z i),mul_assoc]
  rw [eq]
  apply Submodule.sum_mem
  intro i _
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,rfl⟩)

theorem flat (H : Space) : Cost H (4 * width H) := by
  intro I inst h a b rep
  have bd := span_budget _ _ (covers_trace (show Formula H h a b from rep))
  rw [vdim] at bd
  exact (Nat.le_add_right _ _).trans bd

theorem expanded (H : Space) (de : 2 ≤ width H) (ok : Expands (evaluate H).range) :
    Cost H (4 * width H + 4) := by
  intro I inst h a b rep
  exact four_more _ ok _ (covers_trace (show Formula H h a b from rep)) (simple_gen h b) vdim de

end Audit43.Binary.Costing
end

noncomputable section
namespace Audit43.Binary.Costing
open Module

-- Restriction
/-! Restriction inequalities with a charge for every direction no longer seen. -/
section
def pack (K : Space) : (Fin 4 → orth K) →ₗ[F] M where
  toFun t i j := (t j).val i
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

theorem vanish (K : Space) (z : K) (t : Fin 4 → orth K) (y : M) :
    trABC (pack K t) y z.val = 0 := by
  rw [trace_cycle]
  have eq (i j) : ∑ k, z.val j k * pack K t k i = 0 :=
    congrFun (mem_orth.mp (t i).property z.val z.property) j
  unfold trABC
  simp [eq]

variable {I : Type} [Fintype I]

theorem directions {K H : Space} {h : H →ₗ[F] (I → F)} {a b : M →ₗ[F] (I → F)}
    (rep : Formula H h a b) :
    4 * width H ≤ finrank F (a.comp (pack K)).range + 4 * width K := by
  let r := a.comp (pack K)
  have seen (x : r.ker) (j : Fin 4) : (x.val j).val ∈ orth H := by
    apply mem_orth.mpr
    intro z hz
    ext k
    change mv z (fun i => pack K x.val i j) k = 0
    have e : a (pack K x.val) = 0 := x.property
    rw [← probe]
    have q := rep ⟨z,hz⟩ (pack K x.val) (ruling (unit k) (unit j))
    simpa [tri,e] using q
  let inc : r.ker →ₗ[F] (Fin 4 → orth H) :=
    { toFun := fun x j => ⟨_,seen x j⟩
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have inj : Function.Injective inc := by
    intro x y eq
    exact Subtype.ext (funext fun j => Subtype.ext (congrArg (fun u : orth H => u.val) (congrFun eq j)))
  have low := LinearMap.finrank_le_finrank_of_injective inj
  have total := r.finrank_range_add_finrank_ker
  simp only [finrank_pi_fintype,Fintype.card_fin,Finset.sum_const,Finset.card_univ,
    smul_eq_mul] at total low
  have dh := dims H
  have dk := dims K
  change 4 * width H ≤ finrank F r.range + 4 * width K
  omega

/-- Keep the labels and outputs of the surviving positions. Only the
input forms need to be changed. -/
theorem shorten {K H : Space} (le : K ≤ H) {h : H →ₗ[F] (I → F)}
    {a b : M →ₗ[F] (I → F)} (rep : Formula H h a b) :
    ∃ (t : Finset I) (f : M →ₗ[F] (t → F)),
      Formula K ((readAt t).comp (h.comp (Submodule.inclusion le))) f ((readAt t).comp b) ∧
        t.card + 4 * width H ≤ Fintype.card I + 4 * width K := by
  classical
  let r := a.comp (pack K)
  have rank : 4 * width H ≤ finrank F r.range + 4 * width K :=
    directions (K:=K) (show Formula H h a b from rep)
  obtain ⟨s,_,cs,bij⟩ :=
    information r.range.subtype _ (all_detect r.range.injective_subtype)
  obtain ⟨d,hd⟩ := solve_on a r.range.subtype s bij
  let f := a - r.range.subtype.comp d
  let k := h.comp (Submodule.inclusion le)
  have eq (z : K) (x y : M) :
      trABC x y z.val = tri (k z) (f x) (b y) := by
    obtain ⟨t,he⟩ := (d x).property
    have hz : tri (k z) (r t) (b y) = 0 :=
      (rep (Submodule.inclusion le z) (pack K t) y).symm.trans (vanish K z t y)
    change trABC x y (Submodule.inclusion le z).val = _
    rw [rep]
    change tri (k z) (a x) (b y) = tri (k z) (a x - (d x).val) (b y)
    rw [← he]
    unfold tri at hz ⊢
    simp only [Pi.sub_apply,mul_sub,sub_mul,Finset.sum_sub_distrib,hz,sub_zero]
  have restricted (z : K) (x y : M) : trABC x y z.val =
      tri (readAt sᶜ (k z)) (readAt sᶜ (f x)) (readAt sᶜ (b y)) := by
    rw [eq]
    let w (i : I) := k z i * f x i * b y i
    change ∑ i, w i = ∑ i : ↥(sᶜ), w i.val
    rw [← Finset.sum_subtype sᶜ (fun _ => Iff.rfl) w]
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro i _ miss
    have hi : i ∈ s := by simpa using miss
    have zero : f x i = 0 := sub_eq_zero.mpr (hd x i hi)
    simp [w,zero]
  refine ⟨sᶜ,(readAt sᶜ).comp f,restricted,?_⟩
  rw [Finset.card_compl]
  have top := Finset.card_le_univ s
  omega

/-- Eliminate the redundant variables before restricting the test matrices.
This works even when some positions vanish identically on the smaller space. -/
theorem cut {K H : Space} (le : K ≤ H) {m n : ℕ} (paid : Cost K m)
    (fit : n + 4 * width K ≤ m + 4 * width H) : Cost H n := by
  classical
  intro I inst h a b rep
  obtain ⟨t,f,form,bd⟩ := shorten le (show Formula H h a b from rep)
  have bound := paid t _ f _ form
  rw [Fintype.card_coe] at bound
  omega
end

-- Rectangle
/-! Intrinsic dimensions of the row and image spaces and the elementary
geometry of setting one column to zero. -/
section
def rev (H : Space) : Space := H.map transpose4
def height (H : Space) := width (rev H)

theorem rev_mem {x : M} {H : Space} (hx : x ∈ H) : transpose4 x ∈ rev H :=
  ⟨x,hx,rfl⟩

theorem rev_mono {K H : Space} (le : K ≤ H) : rev K ≤ rev H := Submodule.map_mono le

theorem height_mono {K H : Space} (le : K ≤ H) : height K ≤ height H :=
  width_mono (rev_mono le)

@[simp] theorem rev_rev (H : Space) : rev (rev H) = H := by
  apply le_antisymm
  · rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
    exact hx
  · exact fun _ hx => rev_mem (rev_mem hx)

theorem dim_rev (H : Space) : finrank F (rev H) = finrank F H := by
  have h : finrank F (rev H) ≤ finrank F H := Submodule.finrank_map_le _ _
  have k : finrank F (rev (rev H)) ≤ finrank F (rev H) := Submodule.finrank_map_le _ _
  rw [rev_rev] at k
  omega

theorem cost_rev {H : Space} {n : ℕ} (c : Cost (rev H) n) : Cost H n := by
  intro I inst h a b rep
  let t : rev H →ₗ[F] H :=
    { toFun := fun z => ⟨transpose4 z.val,by simpa only [rev_rev] using rev_mem z.property⟩
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  apply c I (h.comp t) (b.comp transpose4) (a.comp transpose4)
  intro z x y
  rw [trace_reverse,trace_cycle]
  change trABC (transpose4 y) (transpose4 x) (t z).val = _
  rw [rep]
  apply Finset.sum_congr rfl
  intro i _
  exact mul_right_comm _ _ _

def dot : V →ₗ[F] (V →ₗ[F] F) where
  toFun x :=
    { toFun := fun y => ∑ i, x i * y i
      map_add' := by intro y z; simp [mul_add,Finset.sum_add_distrib]
      map_smul' := by intro r y; simp [Finset.mul_sum,mul_left_comm] }
  map_add' := by intro x y; ext z; simp [add_mul,Finset.sum_add_distrib]
  map_smul' := by intro r x; ext y; simp [mul_assoc,Finset.mul_sum]

theorem dot_inj : Function.Injective dot := by
  intro x y e
  ext i
  simpa [dot,unit] using DFunLike.congr_fun e (unit i)

theorem annihilates {H : Space} {x : M} (hx : x ∈ H) (v : V) :
    dot (mv x v) ∈ (orth (rev H)).dualAnnihilator := by
  apply (Submodule.mem_dualAnnihilator _).mpr
  intro u hu
  have h := mem_orth.mp hu _ (rev_mem hx)
  change ∑ i, (∑ j, x i j * v j) * u i = 0
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro j _
  have e : ∑ i, x i j * u i = 0 := congrFun h j
  simp_rw [mul_right_comm (x _ j) (v j),← Finset.sum_mul,e,zero_mul]

theorem image_bound (H : Space) (v : V) : finrank F (evaluate H v).range ≤ height H := by
  let R := (evaluate H v).range
  let f : R →ₗ[F] (orth (rev H)).dualAnnihilator :=
    (dot.comp R.subtype).codRestrict _ (by rintro ⟨_,x,rfl⟩; exact annihilates x.property v)
  have inj : Function.Injective f :=
    fun _ _ e => Subtype.ext (dot_inj (congrArg (fun z : (orth (rev H)).dualAnnihilator => z.val) e))
  have d := LinearMap.finrank_le_finrank_of_injective inj
  have k := Subspace.finrank_add_finrank_dualAnnihilator_eq (orth (rev H))
  have h := dims (rev H)
  change finrank F R ≤ width (rev H)
  have : finrank F (Vec F) = 4 := vdim
  omega

def slice (H : Space) (v : V) : Space := (evaluate H v).ker.map H.subtype

theorem mem_slice {H : Space} {v : V} {x : M} :
    x ∈ slice H v ↔ x ∈ H ∧ mv x v = 0 := by
  constructor
  · rintro ⟨z,hz,rfl⟩
    exact ⟨z.property,hz⟩
  · rintro ⟨hx,h⟩
    exact ⟨⟨x,hx⟩,h,rfl⟩

theorem slice_le (H : Space) (v : V) : slice H v ≤ H := fun _ h => (mem_slice.mp h).1

theorem slice_rank (H : Space) (v : V) :
    finrank F (evaluate H v).range + finrank F (slice H v) = finrank F H := by
  unfold slice
  rw [Submodule.finrank_map_subtype_eq]
  exact (evaluate H v).finrank_range_add_finrank_ker

theorem slice_dim (H : Space) (v : V) :
    finrank F H ≤ height H + finrank F (slice H v) := by
  have := slice_rank H v
  have a := image_bound H v
  omega

theorem in_slice_orth (H : Space) (v : V) : v ∈ orth (slice H v) :=
  mem_orth.mpr fun _ h => (mem_slice.mp h).2

theorem slice_width {H : Space} {v : V} (hv : v ∉ orth H) : width (slice H v) < width H := by
  have lt : orth H < orth (slice H v) :=
    lt_of_le_not_ge (orth_anti (slice_le H v)) (fun h => hv (h (in_slice_orth H v)))
  have := Submodule.finrank_lt_finrank_of_lt lt
  have d := dims H
  have e := dims (slice H v)
  omega

theorem active {H : Space} (pos : 0 < finrank F H) : ∃ v, v ∉ orth H := by
  by_contra! all
  have z : H = ⊥ := by
    apply le_bot_iff.mp
    intro x hx
    suffices x = 0 by rw [this]; exact Submodule.zero_mem _
    ext i j
    have eq := mem_orth.mp (all (unit j)) x hx
    rw [entry] at eq
    exact congrFun eq i
  rw [z,finrank_bot] at pos
  omega

theorem rectangle (H : Space) : finrank F H ≤ width H * height H := by
  suffices aux : ∀ n, ∀ K : Space, width K ≤ n → finrank F K ≤ n * height K from
    aux (width H) H le_rfl
  intro n
  induction n with
  | zero =>
    intro K w
    by_contra! bad
    obtain ⟨v,hv⟩ := active (H:=K) (by omega)
    have := slice_width hv
    omega
  | succ n ih =>
    intro K w
    by_cases pos : 0 < finrank F K
    · obtain ⟨v,hv⟩ := active pos
      have lim := slice_width hv
      have low := (ih (slice K v) (by omega)).trans
        (Nat.mul_le_mul_left n (height_mono (slice_le K v)))
      have h := slice_dim K v
      rw [Nat.succ_mul]
      omega
    omega
end

end Audit43.Binary.Costing
end

-- Surplus
/-! Four extra terms when the matrix space dimension exceeds its row span. -/
noncomputable section
namespace Audit43.Binary.Costing
open Module Expansion

theorem weak {K : Space} {a b : ℕ} (c : Cost K a) (le : b ≤ a) : Cost K b :=
  fun I _ h f g e => le.trans (c I h f g e)

theorem blind_dim (H : Space) (L : Submodule F H) :
    finrank F (blind (evaluate H).range L) + width (L.map H.subtype) ≤ width H := by
  let K := L.map H.subtype
  have sub : K ≤ H := by rintro _ ⟨x,_,rfl⟩; exact x.property
  let r := (evaluate H).domRestrict (orth K)
  have le : blind (evaluate H).range L ≤ r.range := by
    rintro _ ⟨⟨v,rfl⟩,hv⟩
    have mem : v ∈ orth K := by
      apply mem_orth.mpr
      rintro _ ⟨x,hx,rfl⟩
      exact hv x hx
    exact ⟨⟨v,mem⟩,rfl⟩
  have inc : orth H ≤ r.ker.map (orth K).subtype :=
    fun v hv => ⟨⟨v,orth_anti sub hv⟩,hv,rfl⟩
  have a := Submodule.finrank_mono le
  have b := Submodule.finrank_mono inc
  rw [Submodule.finrank_map_subtype_eq] at b
  have c := r.finrank_range_add_finrank_ker
  have dh := dims H
  have dk := dims K
  change finrank F (blind (evaluate H).range L) + width K ≤ width H
  omega

theorem scalar_cut {X : Type} [AddCommGroup X] [Module F X] [FiniteDimensional F X]
    (f : X →ₗ[F] F) : finrank F X ≤ finrank F f.ker + 1 := by
  have h := f.finrank_range_add_finrank_ker
  have d := Submodule.finrank_le f.range
  rw [finrank_self] at d
  omega

theorem two_cuts {X : Type} [AddCommGroup X] [Module F X] [FiniteDimensional F X]
    (l k : X →ₗ[F] F) :
    finrank F X ≤ finrank F (l.ker ⊓ k.ker : Submodule F X) + 2 := by
  have a := scalar_cut l
  have b := scalar_cut k
  have d := Submodule.finrank_sup_add_finrank_inf_eq l.ker k.ker
  have u := Submodule.finrank_le (l.ker ⊔ k.ker)
  omega

/-- If no smaller width still has excess dimension, one or two equations
on the tests lose at most zero or one evaluation directions respectively. -/
theorem expansion_of_minimal {H : Space} (more : width H < finrank F H)
    (least : ∀ K : Space, K ≤ H → width K < width H → finrank F K ≤ width K) :
    Expands (evaluate H).range := by
  have use (L : Submodule F H) (k : ℕ) (enough : width H ≤ finrank F L + k) :
      finrank F (blind (evaluate H).range L) ≤ k := by
    let K := L.map H.subtype
    have sub : K ≤ H := by rintro _ ⟨x,_,rfl⟩; exact x.property
    have d : finrank F K = finrank F L := Submodule.finrank_map_subtype_eq H L
    have gap : finrank F (blind (evaluate H).range L) + width K ≤ width H :=
      blind_dim H L
    by_cases lt : width K < width H
    · have := least K sub lt
      omega
    omega
  constructor
  · intro l a ha van
    have drop := scalar_cut l
    have bd := use l.ker 0 (Nat.le_of_succ_le_succ (Nat.le_trans more drop))
    have mem : a ∈ blind (evaluate H).range l.ker := ⟨ha,van⟩
    rw [Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero bd)] at mem
    simpa using mem
  · intro l k
    exact use _ _ (Nat.le_of_succ_le_succ (Nat.le_trans more (two_cuts l k)))

/-- No restriction on the collective image or its orientation is needed.
The statement is uniform in all matrix spaces inside 4 by 4. -/
theorem surplus (H : Space) (more : width H < finrank F H) : Cost H (4 * width H + 4) := by
  suffices aux : ∀ n, ∀ K : Space, width K ≤ n → width K < finrank F K →
      Cost K (4 * width K + 4) from aux _ H le_rfl more
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro K cap d
    by_cases small : width K ≤ 1
    · have b := rectangle K
      have lo : 2 ≤ height K := by
        have q := Nat.mul_le_mul_right (height K) small
        by_cases z : width K = 0
        · rw [z,zero_mul] at b
          omega
        omega
      exact cost_rev (weak (flat (rev K)) (by change 4 * width K + 4 ≤ 4 * height K; omega))
    by_cases least : ∀ P : Space, P ≤ K → width P < width K → finrank F P ≤ width P
    · exact expanded K (by omega) (expansion_of_minimal d least)
    push Not at least
    obtain ⟨P,le,lt,big⟩ := least
    exact cut le (ih (width P) (by omega) P le_rfl big) (by omega)

theorem width_three {H : Space} (dim : 4 ≤ finrank F H) (w : 3 ≤ width H) :
    Cost H 16 := by
  by_cases big : 4 ≤ width H
  · exact weak (flat H) (by omega)
  exact weak (surplus H (by omega)) (by omega)

theorem height_three {H : Space} (dim : 4 ≤ finrank F H) (h : 3 ≤ height H) :
    Cost H 16 := cost_rev (width_three (by rw [dim_rev]; exact dim) h)

end Audit43.Binary.Costing
end

-- LocalCosts
/-! The width-one case, the order-two exception, and the square with
seven dimensions. -/
noncomputable section
namespace Audit43.Binary.Costing
open Module

private theorem fbit (b : F) : b = 0 ∨ b = 1 := by revert b; decide

theorem row_plane (K : Space) (w : width K ≤ 1) (d : finrank F K = 2) :
    ∃ v : V, v ≠ 0 ∧ ∃ P : Submodule F V,
      finrank F P = 2 ∧ ∀ x : P, ruling v x.val ∈ K := by
  obtain ⟨y,hy⟩ := active (H:=K) (by omega)
  have hn : ¬ ∀ z ∈ K, mv z y = 0 := mt mem_orth.mpr hy
  push Not at hn
  obtain ⟨z,hz,nz⟩ := hn
  obtain ⟨i,hi⟩ : ∃ i, mv z y i ≠ 0 := by
    by_contra! bad
    exact nz (funext bad)
  let l : V →ₗ[F] F := (LinearMap.proj i).comp ((evaluate K).flip ⟨z,hz⟩)
  have ly : l y = 1 := (fbit _).resolve_left hi
  have nl : l ≠ 0 := fun e => hi (DFunLike.congr_fun e y)
  have sub : orth K ≤ l.ker :=
    fun _ hx => LinearMap.mem_ker.mpr (congrFun (mem_orth.mp hx z hz) i)
  have dl : finrank F l.ker + 1 = 4 := (Dual.finrank_ker_add_one_of_ne_zero nl).trans vdim
  have dk := dims K
  have eq := Submodule.eq_of_le_of_finrank_le sub ((Nat.le_of_succ_le_succ dl.le).trans (show 3 ≤ finrank F (orth K) by omega))
  let v : V := fun j => l (unit j)
  have fac (x : K) : ruling v (evaluate K y x) = x.val := by
    apply factor_row l y ly
    intro t ht
    have m : t ∈ orth K := by rw [eq]; exact LinearMap.mem_ker.mpr ht
    exact mem_orth.mp m x x.property
  have inj : Function.Injective (evaluate K y) := by
    intro a b he
    exact Subtype.ext ((fac a).symm.trans ((congrArg (ruling v) he).trans (fac b)))
  have nv : v ≠ 0 := by
    intro e
    have zz : z = 0 := by
      change (⟨z,hz⟩ : K).val = 0
      rw [← fac ⟨z,hz⟩,e]
      ext j k
      simp [ruling]
    exact hi (by simp [zz,mv])
  refine ⟨v,nv,(evaluate K y).range,(LinearMap.finrank_range_of_inj inj).trans d,?_⟩
  rintro ⟨_,x,rfl⟩
  exact (fac x).symm ▸ x.property

theorem four_cost (H : Space) (big : 4 ≤ finrank F H) :
    Cost H 16 ∨ ∃ v : V, v ≠ 0 ∧ ∃ P : Submodule F V,
      finrank F P = 2 ∧ ∀ x : P, ruling v x.val ∈ H := by
  by_cases w : 3 ≤ width H
  · exact Or.inl (width_three big w)
  by_cases h : 3 ≤ height H
  · exact Or.inl (height_three big h)
  obtain ⟨t,ht⟩ := active (H:=H) (by omega)
  have wh := slice_width ht
  have dh := slice_dim H t
  have hh := height_mono (slice_le H t)
  have b := (rectangle (slice H t)).trans (Nat.mul_le_mul (show width (slice H t) ≤ 1 by omega)
    (show height (slice H t) ≤ 2 by omega))
  obtain ⟨v,nv,P,d,inside⟩ := row_plane (slice H t) (by omega) (by omega)
  exact Or.inr ⟨v,nv,P,d,fun x => slice_le H t (inside x)⟩

theorem five_cost (H : Space) (big : 5 ≤ finrank F H)
    (full : ∀ t, (∀ x ∈ H, mv x t = 0) → t = 0) : Cost H 20 := by
  have zero : orth H = ⊥ := le_bot_iff.mp fun t ht => by
    rw [full t (mem_orth.mp ht)]
    exact Submodule.zero_mem _
  have d := dims H
  rw [zero,finrank_bot] at d
  exact weak (surplus H (by omega)) (by omega)

theorem same_orth {K H : Space} (le : K ≤ H) (eq : height K = height H) :
    orth (rev K) = orth (rev H) := by
  have d := dims (rev H)
  have e := dims (rev K)
  unfold height at eq
  exact (Submodule.eq_of_le_of_finrank_le (orth_anti (rev_mono le)) (by omega)).symm

theorem sum_height {J K : Space} (h : orth (rev J) = orth (rev K)) :
    height (J ⊔ K) ≤ height K := by
  have sub : orth (rev K) ≤ orth (rev (J ⊔ K)) := by
    intro t ht
    apply mem_orth.mpr
    unfold rev
    rw [Submodule.map_sup]
    intro x hx
    obtain ⟨y,hy,z,hz,rfl⟩ := Submodule.mem_sup.mp hx
    have a := mem_orth.mp (show t ∈ orth (rev J) from h.symm ▸ ht) y hy
    have b := mem_orth.mp ht z hz
    change evaluate ⊤ t ⟨y+z,Submodule.mem_top⟩ = 0
    have sy : evaluate ⊤ t ⟨y,Submodule.mem_top⟩ = 0 := a
    have sz : evaluate ⊤ t ⟨z,Submodule.mem_top⟩ = 0 := b
    exact (map_add (evaluate ⊤ t) ⟨y,Submodule.mem_top⟩ ⟨z,Submodule.mem_top⟩).trans
      (by rw [sy,sz,add_zero])
  have u := Submodule.finrank_mono sub
  have d := dims (rev K)
  have e := dims (rev (J ⊔ K))
  unfold height
  omega

end Audit43.Binary.Costing
end

-- ShortSpace
/-! Support bounds in one three-by-four block. In particular at 21
coordinates a possible five-space has no repeated coordinate labels. -/
noncomputable section
namespace Audit43.Binary
open Module Costing

variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)} {u : V}

theorem one_pivot {r : V →ₗ[F] (I → F)} (p : Lower r 2 21)
    (n : Fintype.card I ≤ 42) (s : Finset I) (cs : 16 ≤ s.card) :
    1 ≤ finrank F ((readAt s).comp r).range := by
  classical
  let f := (readAt s).comp r
  have df := f.finrank_range_add_finrank_ker
  have dm : finrank F V = 4 := vdim
  have h (z : f.ker) : onSet sᶜ (r z.val) := by
    intro i hi
    exact congrFun (LinearMap.mem_ker.mp z.property) ⟨i,by simpa using hi⟩
  have fu : Lower r 4 27 :=
    next_lower (triples p) (by intro m he hh; change m ≤ 15*(m-25) at hh; omega)
  change 1 ≤ finrank F f.range
  by_contra! bad
  have q := fu f.ker (by omega) _ h
  rw [Finset.card_compl] at q
  omega

def Fits (c : M →ₗ[F] (I → F)) (H : Space) (s : Finset I) :=
  ∀ x ∈ H, onSet s (c x)

theorem trim {H : Space} {s : Finset I} (fit : Fits c H s) :
    ∃ p : Finset I, IsSupport (c.domRestrict H) p ∧ p ⊆ s := by
  classical
  let p := Finset.univ.filter (fun i => ∃ z : H, c z.val i ≠ 0)
  have hp : IsSupport (c.domRestrict H) p := fun i => by simp [p]
  refine ⟨p,hp,?_⟩
  intro i hi
  obtain ⟨x,hx⟩ := (hp i).mp hi
  by_contra hn
  exact hx (fit x x.property i hn)

theorem four_fit (e : Exact a b c) (pc : Planes c) {H : Space} {s : Finset I}
    (d : 4 ≤ finrank F H) (fit : Fits c H s) : 16 ≤ s.card := by
  obtain ⟨p,hp,ps⟩ := trim fit
  have k := Finset.card_le_card ps
  rcases four_cost H d with low | ⟨v,hv,P,dp,inH⟩
  · have := pays e low hp (0 : M →ₗ[F] M) (0 : M →ₗ[F] M)
      (by intro z x y; simp [trABC]) (by intro z x y; simp [trABC])
    omega
  have := (pc v hv).1 P dp s (fun x => fit _ (inH x))
  omega

theorem four_square (e : Exact a b c) (n : Fintype.card I ≤ 42)
    (pa : Planes a) (pb : Planes b) (pc : Planes c) (hu : u ≠ 0)
    {H : Space} (le : H ≤ (rowAction u).ker) (d : 4 ≤ finrank F H)
    {t : V} (ht : t ≠ 0) (ker : ∀ x ∈ H, mv x t = 0)
    {s : Finset I} (fit : Fits c H s) : 20 ≤ s.card := by
  obtain ⟨p,hp,ps⟩ := trim fit
  have k := Finset.card_le_card ps
  rcases four_cost H d with low | ⟨v,hv,P,dp,inH⟩
  · have pay := pays e low hp (imageRuling t) (ruling u)
      (fun y r w => common_kills t r w y.val (ker _ y.property))
      (fun z v q => kills v u q ⟨z.val,le z.property⟩)
    have a1 := one_pivot (pa t ht).2 n p (by omega)
    have b1 := one_pivot (pb u hu).1 n p (by omega)
    have a2 := two_pivots (pa t ht).2 n p (by omega)
    have b2 := two_pivots (pb u hu).1 n p (by omega)
    omega
  have := (pc v hv).1 P dp s (fun x => fit _ (inH x))
  omega

theorem five_kernel (e : Exact a b c) (n : Fintype.card I ≤ 42)
    (pb : Planes b) (hu : u ≠ 0) {H : Space} (le : H ≤ (rowAction u).ker)
    (d : 5 ≤ finrank F H) {s : Finset I} (fit : Fits c H s) (cs : s.card ≤ 21) :
    ∃ t, t ≠ 0 ∧ ∀ x ∈ H, mv x t = 0 := by
  obtain ⟨p,hp,ps⟩ := trim fit
  have k := Finset.card_le_card ps
  by_contra! bad
  have low := five_cost H d (by
    intro t he
    by_contra ne
    obtain ⟨x,hx,neq⟩ := bad t ne
    exact neq (he x hx))
  have pay := pays e low hp (0 : M →ₗ[F] M) (ruling u)
    (by intro z x y; simp [trABC]) (fun z v q => kills v u q ⟨z.val,le z.property⟩)
  have b2 := two_pivots (pb u hu).1 n p (by omega)
  omega

/-- A nested four-space on at most 19 makes a five-space on 21 impossible. -/
theorem nested (e : Exact a b c) (n : Fintype.card I ≤ 42)
    (pa : Planes a) (pb : Planes b) (pc : Planes c) (hu : u ≠ 0)
    {K H : Space} (le : H ≤ (rowAction u).ker) (sub : K ≤ H)
    (dk : 4 ≤ finrank F K) (dh : 5 ≤ finrank F H)
    {s t : Finset I} (fk : Fits c K s) (cs : s.card ≤ 19)
    (fh : Fits c H t) (ct : t.card ≤ 21) : False := by
  obtain ⟨v,hv,h⟩ := five_kernel e n pb hu le dh fh ct
  have := four_square e n pa pb pc hu (sub.trans le) dk hv (fun x hx => h x (sub hx)) fk
  omega

end Audit43.Binary
end

-- Direct
/-! A shorter proof with two nested subspaces. -/
noncomputable section
namespace Audit43.Binary
open Module

variable {I : Type} [Fintype I]

theorem add_short (D : Submodule F (I → F)) (G : Set (I → F))
    (sm : ∀ x ∈ G, ∃ t : Finset I, t.card ≤ 2 ∧ onSet t x)
    (many : 3 ≤ finrank F (Submodule.span F G)) (sub : G ⊆ D)
    (P : Submodule F (I → F)) (s : Finset I) (le : P ≤ D)
    (lo : ∀ x ∈ P, onSet s x) (small : finrank F P < 3) :
    ∃ (Q : Submodule F (I → F)) (t : Finset I), P ≤ Q ∧ Q ≤ D ∧
      finrank F Q = finrank F P + 1 ∧ t.card ≤ s.card + 2 ∧ ∀ x ∈ Q, onSet t x := by
  classical
  obtain ⟨v,hv,miss⟩ : ∃ v ∈ G, v ∉ P := by
    by_contra! all
    have := Submodule.finrank_mono (show Submodule.span F G ≤ P from
      Submodule.span_le.mpr (fun _ h => all _ h))
    omega
  obtain ⟨t,ct,ht⟩ := sm v hv
  let L := Submodule.span F {v}
  have ll : L ≤ D := Submodule.span_le.mpr (by
    intro x hx
    rw [Set.mem_singleton_iff.mp hx]
    exact sub hv)
  have lt : P < P ⊔ L := by
    apply lt_of_le_not_ge le_sup_left
    exact fun h => miss (h ((le_sup_right : L ≤ P ⊔ L) (Submodule.subset_span (by simp))))
  have d : finrank F L = 1 := finrank_span_singleton (fun e => miss (e ▸ P.zero_mem))
  have b := Submodule.finrank_lt_finrank_of_lt lt
  have h := Submodule.finrank_sup_add_finrank_inf_eq P L
  have c := Finset.card_union_le s t
  refine ⟨P ⊔ L,s ∪ t,le_sup_left,sup_le le ll,by omega,by omega,?_⟩
  intro x hsum i hi
  obtain ⟨x,hx,y,hy,rfl⟩ := Submodule.mem_sup.mp hsum
  obtain ⟨r,rfl⟩ := Submodule.mem_span_singleton.mp hy
  simp [lo x hx i (fun h => hi (Finset.mem_union_left _ h)),
    ht i (fun h => hi (Finset.mem_union_right _ h))]

theorem small_pair (D : Submodule F (I → F)) (G : Set (I → F))
    (sm : ∀ x ∈ G, ∃ t : Finset I, t.card ≤ 2 ∧ onSet t x)
    (many : 3 ≤ finrank F (Submodule.span F G)) (sub : G ⊆ D) :
    ∃ (P Q : Submodule F (I → F)) (s t : Finset I), P ≤ Q ∧ Q ≤ D ∧
      finrank F P = 2 ∧ finrank F Q = 3 ∧ s.card ≤ 4 ∧ t.card ≤ 6 ∧
      (∀ x ∈ P, onSet s x) ∧ (∀ x ∈ Q, onSet t x) := by
  have init : ∀ x ∈ (⊥ : Submodule F (I → F)), onSet ∅ x := by
    intro x hx i _
    rw [show x = 0 by simpa using hx]; rfl
  obtain ⟨R,r,_,rd,dr,cr,hr⟩ := add_short D G sm many sub ⊥ ∅ bot_le init (by simp)
  rw [finrank_bot] at dr
  rw [Finset.card_empty] at cr
  obtain ⟨P,s,_,pd,dp,cs,hs⟩ := add_short D G sm many sub R r rd hr (by omega)
  obtain ⟨Q,t,pq,qd,dq,ct,ht⟩ := add_short D G sm many sub P s pd hs (by omega)
  exact ⟨P,Q,s,t,pq,qd,by omega,by omega,by omega,by omega,hs,ht⟩

theorem fits_lift {c : Mat F →ₗ[F] (I → F)}
    {U : Submodule F (Mat F)} {s : Finset I} (cs : s.card = 27) (n : Fintype.card I ≤ 42)
    {P : Submodule F (s → F)} {t : Finset s} (loc : ∀ x ∈ P, onSet t x) :
    ∃ r : Finset I, r.card ≤ 15 + t.card ∧
      Fits c ((P.comap (project c U s)).map U.subtype) r := by
  obtain ⟨_,_,r,hr,cr⟩ := original_support (c:=c) (U:=U) cs n
    (P.comap (project c U s)) t (fun _ hx => loc _ hx)
  exact ⟨r,cr,fun x hx => on_actual hr ⟨x,hx⟩⟩

theorem no_twenty_seven {a b c : Mat F →ₗ[F] (I → F)}
    (e : Exact a b c) (n : Fintype.card I ≤ 42) {u : Vec F} (hu : u ≠ 0)
    (pa : Planes a) (pb : Planes b) (pc : Planes c)
    {s : Finset I} (supp : IsSupport (b.comp (ruling u)) s) (cs : s.card = 27) : False := by
  have bp := (pb u hu).1
  let U := (rowAction u).ker
  let h := ruled b u s
  let x := (readAt s).comp a
  let z := project c U s
  let J := ortho x
  let D := allowed h J
  let G : Set (s → F) := {v | v ∈ J ∧ ∃ i, ∀ j, ¬ Same h i j → v j = 0}
  have dm : finrank F (Mat F) = 16 := by simp [Mat,Vec,finrank_pi_fintype]
  have du : 12 ≤ finrank F U := by
    have bnd := Submodule.finrank_le (rowAction u).range
    have eq := (rowAction u).finrank_range_add_finrank_ker
    have dv : finrank F (Vec F) = 4 := by simp [Vec]
    unfold U
    omega
  have rows := row_pairs (a:=a) fun v hv Q dim t he =>
    le_trans (by decide : 18 ≤ 21) ((pa v hv).1 Q dim t he)
  have width := (ruling_width supp bp cs.le).2
  have one := one_from_pairs e hu supp n cs rows width
  have act : Active h := fun i => (supp i).mp i.property
  have sz : Fintype.card s = 27 := (Fintype.card_coe s).trans cs
  have ix : Function.Injective x := inject_left e hu supp
  have cap : finrank F D ≤ 10 := unsaturated h x act ix one sz
  have le : z.range ≤ D := by
    rintro _ ⟨w,rfl⟩ y v
    have orth : tri (h y) (x v) (z w) = 0 :=
      (on_ruling e supp v w.val y).symm.trans (kills v u y w)
    change ∑ i, x v i * (h y i * z w i) = 0
    simpa only [tri,mul_comm,mul_left_comm,mul_assoc] using orth
  have base : 9 ≤ finrank F z.range := by
    by_contra! small
    have sum := z.finrank_range_add_finrank_ker
    obtain ⟨_,d,p,hp,sz'⟩ := original_support (c:=c) (U:=U) cs n z.ker ∅
      (fun x hx i _ => congrFun (LinearMap.mem_ker.mp hx) i)
    rw [Finset.card_empty] at sz'
    have fit : Fits c (z.ker.map U.subtype) p := fun v hv => on_actual hp ⟨v,hv⟩
    have := four_fit e pc (le_trans (show 4 ≤ finrank F z.ker by omega) d.ge) fit
    omega
  have dim : 9 ≤ finrank F D := base.trans (Submodule.finrank_mono le)
  have hj : finrank F (Mat F) + finrank F J ≤ Fintype.card s := ortho_le x ix
  have many : 3 ≤ finrank F (pieces h J) := by
    have gap : finrank F J ≤ finrank F D + 2 := by omega
    have q : finrank F D ≤ finrank F (pieces h J) + 4 := near_split act gap
    omega
  have sm : ∀ g ∈ G, ∃ t : Finset s, t.card ≤ 2 ∧ onSet t g := by
    rintro g ⟨_,i,hi⟩
    obtain ⟨t,ct,ht⟩ := width i
    exact ⟨t,ct,fun j hj => hi j (fun eq => hj (ht j eq))⟩
  have sub : G ⊆ D := by
    rintro g ⟨hg,i,hi⟩
    exact local_allowed hg i hi
  obtain ⟨P,Q,r,t,pq,qd,dp,dq,cr,ct,pr,qt⟩ := small_pair D G sm many sub
  obtain ⟨p₄,c₄,f₄⟩ := fits_lift (c:=c) (U:=U) cs n pr
  obtain ⟨p₅,c₅,f₅⟩ := fits_lift (c:=c) (U:=U) cs n qt
  have a₄ := preimage_dim z le (pq.trans qd)
  have a₅ := preimage_dim z le qd
  let K := (P.comap z).map U.subtype
  let H := (Q.comap z).map U.subtype
  have dimK : 4 ≤ finrank F K := by
    unfold K
    rw [Submodule.finrank_map_subtype_eq]
    omega
  have dimH : 5 ≤ finrank F H := by
    unfold H
    rw [Submodule.finrank_map_subtype_eq]
    omega
  have inU : H ≤ U := by rintro _ ⟨y,_,rfl⟩; exact y.property
  have inside : K ≤ H := Submodule.map_mono (Submodule.comap_mono pq)
  exact nested e n pa pb pc hu inU inside dimK dimH f₄ (by omega) f₅ (by omega)

theorem direct_row {a b c : Mat F →ₗ[F] (I → F)}
    (e : Exact a b c) (n : Fintype.card I ≤ 42)
    (pa : Planes a) (pb : Planes b) (pc : Planes c)
    {u : Vec F} (hu : u ≠ 0) :
    Lower (b.comp (ruling u)) 4 28 := by
  classical
  intro P d t ht
  have top : P = ⊤ := Submodule.eq_top_of_finrank_eq (by simp [Vec] at d ⊢; exact d)
  let r := b.comp (ruling u)
  let s := Finset.univ.filter fun i => ∃ v, r v i ≠ 0
  have hs : IsSupport r s := fun i => by simp [s]
  have sub : s ⊆ t := by
    intro i hi
    obtain ⟨v,hv⟩ := (hs i).mp hi
    by_contra hn
    exact hv (ht ⟨v,by rw [top]; trivial⟩ i hn)
  by_contra! bad
  have lb := Finset.card_le_card sub
  have cs := (ruling_width hs (pb u hu).1 (by omega)).1
  exact no_twenty_seven e n hu pa pb pc hs cs

theorem direct_both {a b c : Mat F →ₗ[F] (I → F)}
    (e : Exact a b c) (n : Fintype.card I ≤ 42)
    (pa : Planes a) (pb : Planes b) (pc : Planes c) : FullRulings b := by
  intro u hu
  refine ⟨direct_row e n pa pb pc hu,?_⟩
  rw [← flip_row]
  exact direct_row e.reverse n pc.flip pb.flip pa.flip hu

/-- The full support implication, with neither cost assumptions nor a
minimality assumption. Both orientations of every slot are covered. -/
theorem planes_force_full {a b c : Mat F →ₗ[F] (I → F)}
    (e : Exact a b c) (n : Fintype.card I ≤ 42)
    (pa : Planes a) (pb : Planes b) (pc : Planes c) :
    FullRulings a ∧ FullRulings b ∧ FullRulings c :=
  ⟨direct_both e.cycle.cycle n pc pa pb, direct_both e n pa pb pc,
    direct_both e.cycle n pb pc pa⟩

end Audit43.Binary
end

noncomputable section
namespace Audit43.Binary
open Module Costing

-- Heavy
/-! Positions on which a binary word is one. -/
section
variable {I X : Type} [AddCommGroup X] [Module F X] [FiniteDimensional F X]

/-- Positions of a binary word which equal one. -/
def ones (r : X →ₗ[F] I → F) (s : Finset I) (v : X) := s.filter (fun i => r v i = 1)
end

-- PlaneCount
/-! Erasing one position lowers the available dimension by at most one. -/
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)} {u : V}

omit [Fintype I] in
theorem erase_one [DecidableEq I] {H : Space} {s : Finset I} (fit : Fits c H s) (i : I) :
    ∃ K : Space, K ≤ H ∧ finrank F H ≤ finrank F K + 1 ∧ Fits c K (s.erase i) ∧
      ∀ x ∈ K, c x i = 0 := by
  let f := (LinearMap.proj i).comp (c.domRestrict H)
  let K := f.ker.map H.subtype
  have sub : K ≤ H := by rintro _ ⟨x,_,rfl⟩; exact x.property
  have zero : ∀ x ∈ K, c x i = 0 := by rintro _ ⟨x,hx,rfl⟩; exact hx
  have size : finrank F K = finrank F f.ker := Submodule.finrank_map_subtype_eq H f.ker
  refine ⟨K,sub,?_,?_,zero⟩
  · rw [size]
    exact scalar_cut f
  intro x hx j hj
  by_cases eq : j = i
  · rw [eq,zero x hx]
  exact fit x (sub hx) j (fun he => hj (Finset.mem_erase.mpr ⟨eq,he⟩))
end

-- ThroughPoint
/-! Disjoint supports force a vanishing row action. -/
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)} {u y : V}

/-- The two evaluations never use the same term. -/
def Miss (b c : M →ₗ[F] (I → F)) (u : V) (x : M) (v : V) :=
  ∀ i, b (ruling u v) i ≠ 0 → c x i = 0

theorem miss_row (e : Exact a b c) (hy : y ≠ 0) {x : M} (h : Miss b c u x y) :
    rowAction u x = 0 := by
  have vanish (z : M) : trABC z (ruling u y) x = 0 := by
    rw [e]
    apply Finset.sum_eq_zero
    intro i _
    by_cases hi : b (ruling u y) i = 0
    · rw [hi,mul_zero,zero_mul]
    · rw [h i hi,mul_zero]
  obtain ⟨j,nj⟩ : ∃ i, y i ≠ 0 := by
    by_contra! no
    exact hy (funext no)
  ext i
  have q := vanish (imageRuling (unit i) (unit j))
  rw [trace_ruling] at q
  have eq (k) : mv (imageRuling (unit i) (unit j)) y k =
      if k = i then y j else 0 := by
    by_cases hk : k = i <;> simp [unit,mv,imageRuling,hk]
  simpa [eq,nj] using q
end

end Audit43.Binary
end

-- ScalarBasis
/-! Spanning after evaluation at a nonzero vector. -/
noncomputable section
namespace Audit43.Binary
open Module

namespace Expansion
variable {X Y V I : Type} [AddCommGroup X] [Module F X] [AddCommGroup V] [Module F V]
    [AddCommGroup Y] [Module F Y] [FiniteDimensional F Y]

omit [FiniteDimensional F Y] in
theorem scalar_span (E : Submodule F (X →ₗ[F] V))
    (g : I → (Y →ₗ[F] X →ₗ[F] V)) (cov : Covers E g) {y : Y} (ne : y ≠ 0)
    [Module.Projective F Y] : E ≤ Submodule.span F (Set.range fun i => g i y) := by
  obtain ⟨f,hf⟩ := Projective.exists_dual_eq_one F ne
  let e : (Y →ₗ[F] X →ₗ[F] V) →ₗ[F] X →ₗ[F] V := LinearMap.applyₗ y
  have le : Submodule.span F (Set.range g) ≤
      (Submodule.span F (Set.range fun i => g i y)).comap e := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact Submodule.subset_span ⟨i,rfl⟩
  intro x hx
  have mem := le (cov (f.smulRight (⟨x,hx⟩ : E)))
  change (f y) • x ∈ Submodule.span F (Set.range fun i => g i y) at mem
  rwa [hf,one_smul] at mem
end Expansion

end Audit43.Binary
end

-- Twenty
/-! Shortening at a plane using twenty positions. The two external
estimates are BlockFour and SquareFloor. Both are explicit premises. -/
noncomputable section
namespace Audit43.Binary.Twenty
open Module Costing

variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)} {u : V}

/-- The two support inputs can be used in different slots. -/
def BlockFour (r : M →ₗ[F] (I → F)) :=
  ∀ (H : Space) (s : Finset I), Fits r H s → s.card ≤ 22 → 4 ≤ finrank F H →
    3 ≤ width H ∧ 3 ≤ height H

theorem pivots {r : V →ₗ[F] (I → F)} (p : Lower r 2 20)
    (n : Fintype.card I ≤ 42) (s : Finset I) (cs : 19 ≤ s.card) :
    2 ≤ finrank F ((readAt s).comp r).range := by
  classical
  let f := (readAt s).comp r
  have df := f.finrank_range_add_finrank_ker
  have dm : finrank F V = 4 := vdim
  have tr : Lower r 3 24 :=
    next_lower p (by intro m he hh; change m ≤ 7*(m-20) at hh; omega)
  have fu : Lower r 4 26 :=
    next_lower tr (by intro m he hh; change m ≤ 15*(m-24) at hh; omega)
  have h (z : f.ker) : onSet sᶜ (r z.val) := by
    intro i hi
    have mem : i ∈ s := by simpa using hi
    exact congrFun (LinearMap.mem_ker.mp z.property) ⟨i,mem⟩
  have card := Finset.card_compl s
  change 2 ≤ finrank F f.range
  by_contra! bad
  by_cases k : finrank F f.ker = 3
  · have := tr f.ker k _ h
    omega
  · have := fu f.ker (by omega) _ h
    omega

theorem narrow {H : Space} {t : V} (nt : t ≠ 0) (van : ∀ x ∈ H, mv x t = 0) :
    width H ≤ 3 := by
  have ht : t ∈ orth H := mem_orth.mpr van
  have d := dims H
  have p : finrank F (orth H) ≠ 0 := by
    intro z
    rw [Submodule.finrank_eq_zero.mp z] at ht
    exact nt ht
  omega

theorem into_three {H : Space} (hu : u ≠ 0) (sub : H ≤ (rowAction u).ker) :
    height H ≤ 3 := by
  apply narrow hu
  rintro _ ⟨x,hx,rfl⟩
  have r := LinearMap.mem_ker.mp (sub hx)
  ext i
  simpa [mv,transpose4,rowAction,mul_comm] using congrFun r i

/-- The left neighbour is in a plane block. -/
theorem left_small [DecidableEq I] (e : Exact a b c) (hu : u ≠ 0)
    (da : BlockFour a) {P : Submodule F V} (dp : finrank F P = 2)
    {s : Finset I} (cs : sᶜ.card ≤ 22)
    (loc : ∀ i, i ∈ s ↔ ∃ y : P, b (ruling u y.val) i ≠ 0) :
    finrank F ((readAt s).comp a).ker ≤ 3 := by
  classical
  let G := ((readAt s).comp a).ker
  have fit : Fits a G sᶜ := by
    intro x hx i hi
    have mem : i ∈ s := by simpa using hi
    exact congrFun (LinearMap.mem_ker.mp hx) ⟨i,mem⟩
  have le : P ≤ orth G := by
    intro t ht
    apply mem_orth.mpr
    intro x hx
    apply mv_zero hu
    intro z
    rw [e]
    apply Finset.sum_eq_zero
    intro i _
    by_cases f : b (ruling u t) i = 0
    · rw [f,mul_zero,zero_mul]
    · have hi := (loc i).mpr ⟨⟨t,ht⟩,f⟩
      have hz : a x i = 0 := congrFun (LinearMap.mem_ker.mp hx) ⟨i,hi⟩
      rw [hz,zero_mul,zero_mul]
  have l := Submodule.finrank_mono le
  have d := dims G
  change finrank F G ≤ 3
  by_contra! bad
  have w := (da G sᶜ fit cs (by omega)).1
  exact (by decide : ¬5 ≤ 4) ((Nat.add_le_add w (dp.symm.le.trans l)).trans d.le)

/-- Two positions are deleted from an actual support of size 22.
Only the B list is changed on the twenty surviving positions. -/
def Reduced (a c : M →ₗ[F] (I → F)) (Z : Space) (p : Finset I) : Prop :=
  IsSupport (c.domRestrict Z) p ∧ p.card = 22 ∧
  ∃ (t : Finset p) (b' : M →ₗ[F] (t → F)), t.card = 20 ∧
    Formula Z ((readAt t).comp ((readAt p).comp (c.domRestrict Z)))
      ((readAt t).comp ((readAt p).comp a)) b'

theorem reduce (e : Exact a b c) (n : Fintype.card I ≤ 42)
    (pb : Lower (b.comp (ruling u)) 2 20)
    {Z : Space} (sub : Z ≤ (rowAction u).ker) (low : Cost Z 20)
    {p : Finset I} (hp : IsSupport (c.domRestrict Z) p) (cp : p.card ≤ 22) :
    Reduced a c Z p := by
  classical
  let h := (readAt p).comp (c.domRestrict Z)
  let f := (readAt p).comp a
  let g := (readAt p).comp b
  let r := g.comp (ruling u)
  have rep (z : Z) (v w : M) : trABC v w z.val = tri (h z) (f v) (g w) :=
    restricted_identity e Z p hp z v w
  have meet : 20 ≤ p.card := by
    have := low p h f g rep
    rwa [Fintype.card_coe] at this
  have pay := pays e low hp (0 : M →ₗ[F] M) (ruling u)
    (by intro z x y; simp [trABC]) (fun z v q => kills v u q ⟨z.val,sub z.property⟩)
  have ue : 20 + finrank F r.range ≤ p.card :=
    le_trans (Nat.add_le_add_right (Nat.le_add_right _ _) _) pay
  have le : 2 ≤ finrank F r.range := pivots pb n p (by omega)
  obtain ⟨s,_,cs,bij⟩ := information r.range.subtype _ (all_detect r.range.injective_subtype)
  obtain ⟨d,hd⟩ := solve_on g r.range.subtype s bij
  let g' := g - r.range.subtype.comp d
  have full : p.card = 22 := by omega
  refine ⟨hp,full,sᶜ,(readAt sᶜ).comp g',?_,?_⟩
  · rw [Finset.card_compl,Fintype.card_coe]
    omega
  intro x v w
  have zero : tri (h x) (f v) (d w).val = 0 := by
    obtain ⟨y,hy⟩ := (d w).property
    rw [← hy]
    exact (rep x v (ruling u y)).symm.trans (kills v u y ⟨x.val,sub x.property⟩)
  calc
    trABC v w x.val = tri (h x) (f v) (g' w) := by
      rw [rep]
      change _ = tri _ _ (g w - (d w).val)
      unfold tri at zero ⊢
      simp only [Pi.sub_apply,mul_sub,Finset.sum_sub_distrib,zero,sub_zero]
    _ = ∑ i ∈ sᶜ, h x i * f v i * g' w i := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro i _ hi
      have mem : i ∈ s := by simpa using hi
      change _ * (g w i - (d w).val i) = _
      rw [show g w i = (d w).val i from hd w i mem, sub_self, mul_zero]
    _ = _ := Finset.sum_subtype sᶜ (fun _ => Iff.rfl) (fun i => h x i * f v i * g' w i)

end Audit43.Binary.Twenty
end

-- MinimalWidth
/-! Selecting a subspace of minimum width. -/
noncomputable section
namespace Audit43.Binary.Costing
open Module

def MinimalWidth (K : Space) :=
  width K < finrank F K ∧
  ∀ H : Space, H ≤ K → width H < width K → finrank F H ≤ width H

theorem minimal_width {Z : Space} (more : width Z < finrank F Z) :
    ∃ K : Space, K ≤ Z ∧ MinimalWidth K := by
  suffices aux : ∀ n, ∀ L : Space, width L ≤ n → width L < finrank F L →
      ∃ K : Space, K ≤ L ∧ MinimalWidth K from aux _ Z le_rfl more
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro L lim dim
    by_cases good : ∀ H : Space, H ≤ L → width H < width L → finrank F H ≤ width H
    · exact ⟨L,le_rfl,dim,good⟩
    push Not at good
    obtain ⟨J,sub,lt,big⟩ := good
    obtain ⟨K,kj,m⟩ := ih (width J) (by omega) J le_rfl big
    exact ⟨K,kj.trans sub,m⟩

end Audit43.Binary.Costing
end

noncomputable section
namespace Audit43.Binary.Expansion
open Module

-- ShortColumn
/-! The nonzero values on a short column are independent once repetitions
are removed. Every test with image in a line misses one of these values. -/
section
variable {X V I : Type} [AddCommGroup X] [Module F X] [FiniteDimensional F X]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V]

theorem binary_scalar (b : F) : b = 0 ∨ b = 1 := by revert b; decide

omit [FiniteDimensional F V] in
theorem on_line {v u : V} (h : u ∈ Submodule.span F {v}) : u = 0 ∨ u = v := by
  obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp h
  rcases binary_scalar c with e|e <;> simp [e]

omit [FiniteDimensional F X] [FiniteDimensional F V] in
theorem at_active {a : X →ₗ[F] V} {l : X →ₗ[F] F} (hl : ∀ z, l z = 0 → a z = 0)
    {x : X} (nx : a x ≠ 0) (z : X) : a z = l z • a x := by
  have hx := (binary_scalar (l x)).resolve_left (mt (hl x) nx)
  have h := hl (z - l z • x) (by simp [hx])
  rwa [map_sub,map_smul,sub_eq_zero] at h

omit [FiniteDimensional F X] [FiniteDimensional F V] in
theorem no_line {E : Submodule F (X →ₗ[F] V)} (h : Expands E)
    {a : X →ₗ[F] V} (ha : a ∈ E) {v : V}
    (line : ∀ x, a x ∈ Submodule.span F {v}) : a = 0 := by
  by_cases z : v = 0
  · exact LinearMap.ext fun x => by simpa [z] using line x
  obtain ⟨l,hl⟩ := Projective.exists_dual_eq_one F z
  apply h.single (l.comp a) _ ha
  intro x hx
  rcases on_line (line x) with e|e
  · exact e
  change l (a x) = 0 at hx
  rw [e,hl] at hx
  exact absurd hx one_ne_zero

/-- A binary hyperplane has a single outside coset. -/
theorem outside_coset {E D : Submodule F (X →ₗ[F] V)} (le : E ≤ D)
    (lim : finrank F D ≤ finrank F E + 1)
    {a b : X →ₗ[F] V} (ad : a ∈ D) (bd : b ∈ D) (ae : a ∉ E) (be : b ∉ E) :
    a - b ∈ E := by
  let L := E ⊔ Submodule.span F {b}
  have up : E < L := lt_of_le_not_ge le_sup_left
    (fun s => be (s ((le_sup_right : Submodule.span F {b} ≤ L) (Submodule.subset_span (Set.mem_singleton b)))))
  have sub : L ≤ D := sup_le le (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr bd))
  have less := Submodule.finrank_lt_finrank_of_lt up
  have eq : L = D := Submodule.eq_of_le_of_finrank_le sub (by omega)
  obtain ⟨u,hu,t,ht,rfl⟩ := Submodule.mem_sup.mp (show a ∈ L from eq.symm ▸ ad)
  rcases on_line ht with e|e
  · exact False.elim (ae (by simpa [e] using hu))
  simpa [e] using hu

omit [FiniteDimensional F X] [FiniteDimensional F V] in
/-- On a fixed test, any repeated nonzero value forces equal maps. -/
theorem equal_at_point {E : Submodule F (X →ₗ[F] V)} (h : Expands E)
    {a b : X →ₗ[F] V} {l k : X →ₗ[F] F} (ha : ∀ z, l z = 0 → a z = 0)
    (hb : ∀ z, k z = 0 → b z = 0) (sub : a - b ∈ E)
    {x : X} (ne : a x ≠ 0) (eq : a x = b x) : a = b := by
  apply sub_eq_zero.mp
  apply no_line h sub (v:=b x)
  intro z
  rw [LinearMap.sub_apply,at_active ha ne z,at_active hb (eq ▸ ne : b x ≠ 0) z,eq]
  exact Submodule.sub_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _)))
    (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _)))

def Separates (E : Submodule F (X →ₗ[F] V)) :=
  ∀ x, (∀ e ∈ E, e x = 0) → x = 0

/-- A short column spans D. Its simple values on any single test are
either zero or distinct representatives of different maps. -/
structure Short (E : Submodule F (X →ₗ[F] V)) (a : I → (X →ₗ[F] V)) : Prop where
  expands : Expands E
  separates : Separates E
  large : finrank F E < finrank F X
  wide : 3 ≤ finrank F E
  covers : E ≤ Submodule.span F (Set.range a)
  bound : finrank F (Submodule.span F (Set.range a)) ≤ finrank F E + 1
  labels : ∀ i, ∃ l : X →ₗ[F] F, ∀ z, l z = 0 → a i z = 0

namespace Short
variable {E : Submodule F (X →ₗ[F] V)} {a : I → (X →ₗ[F] V)} (s : Short E a)
include s

theorem diff {i j : I} (hi : a i ≠ 0) (hj : a j ≠ 0) : a i - a j ∈ E := by
  have miss (p : I) (hp : a p ≠ 0) : a p ∉ E := by
    obtain ⟨l,hl⟩ := s.labels p
    exact fun m => hp (s.expands.single l _ m hl)
  exact outside_coset s.covers s.bound (Submodule.subset_span ⟨i,rfl⟩)
    (Submodule.subset_span ⟨j,rfl⟩) (miss _ hi) (miss _ hj)

theorem same {i j : I} {x : X} (hx : a i x ≠ 0) (eq : a i x = a j x) : a i = a j := by
  obtain ⟨l,hl⟩ := s.labels i
  obtain ⟨k,hk⟩ := s.labels j
  exact equal_at_point s.expands hl hk
    (s.diff (fun e => hx (DFunLike.congr_fun e x)) (fun e => hx (eq.trans (DFunLike.congr_fun e x)))) hx eq

variable [Fintype I]

/-- A test whose evaluation image is a line misses a nonzero value.
Otherwise that value at the test determines the map, but the values
all lie in an affine line of size two. -/
theorem missed (x : X) (v : V)
    (line : ∀ e ∈ E, e x ∈ Submodule.span F {v}) :
    ∃ i, a i ≠ 0 ∧ a i x = 0 := by
  classical
  obtain ⟨J,f,inj,span,li⟩ := exists_linearIndependent' F a
  let : Fintype J := Fintype.ofInjective f inj
  have big := s.wide.trans (Submodule.finrank_mono s.covers)
  rw [← span,finrank_span_eq_card li] at big
  have nn : Nonempty J := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨j⟩ := nn
  by_contra! no
  have value (k : J) : ∃ c : F, c • v = a (f k) x - a (f j) x :=
    Submodule.mem_span_singleton.mp (line _ (s.diff (li.ne_zero k) (li.ne_zero j)))
  choose c hc using value
  have ci : Function.Injective c := by
    intro k t e
    apply li.injective
    apply s.same (no (f k) (li.ne_zero k))
    exact sub_left_inj.mp (by rw [← hc k,← hc t,e] : a (f k) x - a (f j) x =
      a (f t) x - a (f j) x)
  have h := Fintype.card_le_of_injective _ ci
  change Fintype.card J ≤ Fintype.card (ZMod 2) at h
  rw [ZMod.card] at h
  omega

omit [FiniteDimensional F V] [Fintype I] in
/-- A basis of scalar values gives dual tests. On each such test all
evaluations are in the indicated line. -/
theorem dual_tests {J : Type} [Fintype J] (f : J → I)
    (sp : Submodule.span F (Set.range (a ∘ f)) = Submodule.span F (Set.range a))
    (li : LinearIndependent F (a ∘ f)) :
    ∃ b : Basis J F X, ∀ j, ∀ r ∈ Submodule.span F (Set.range a),
      r (b j) ∈ Submodule.span F {a (f j) (b j)} := by
  classical
  choose l hl using s.labels
  let m : X →ₗ[F] (J → F) := LinearMap.pi (l ∘ f)
  have inj : Function.Injective m := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro x hx
    let ev : (X →ₗ[F] V) →ₗ[F] V := LinearMap.applyₗ x
    have sub : Submodule.span F (Set.range a) ≤ ev.ker := by
      rw [← sp]
      apply Submodule.span_le.mpr
      rintro _ ⟨j,rfl⟩
      exact LinearMap.mem_ker.mpr (hl (f j) x (congrFun hx j))
    exact s.separates x (fun e he => LinearMap.mem_ker.mp (sub (s.covers he)))
  have lim := s.bound
  rw [← sp,finrank_span_eq_card li] at lim
  have big := s.large
  have bd := LinearMap.finrank_le_finrank_of_injective inj
  have dim : finrank F X = finrank F (J → F) := by rw [finrank_pi] at bd ⊢; omega
  have sur := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank dim).mp inj
  let b := Basis.ofEquivFun (LinearEquiv.ofBijective m ⟨inj,sur⟩)
  refine ⟨b,?_⟩
  intro j
  let ev : (X →ₗ[F] V) →ₗ[F] V := LinearMap.applyₗ (b j)
  have sub : Submodule.span F (Set.range a) ≤ (Submodule.span F {a (f j) (b j)}).comap ev := by
    rw [← sp]
    apply Submodule.span_le.mpr
    rintro _ ⟨k,rfl⟩
    change a (f k) (b j) ∈ Submodule.span F {a (f j) (b j)}
    by_cases e : j = k
    · subst k; exact Submodule.subset_span (Set.mem_singleton _)
    have r := b.equivFun_self j k
    unfold b at r
    rw [Basis.equivFun_ofEquivFun,ite_eq_right e] at r
    rw [hl (f k) (b j) r]
    exact Submodule.zero_mem _
  exact fun _ h => sub h

/-- A linear lift chooses an original representative for each nonzero
scalar value, simultaneously. -/
theorem lift_values {W : Type} [AddCommGroup W] [Module F W] (g : I → W) :
    ∃ T : (X →ₗ[F] V) →ₗ[F] W, ∀ i, a i ≠ 0 → ∃ j, a i = a j ∧ T (a i) = g j := by
  classical
  obtain ⟨J,f,inj,sp,li⟩ := exists_linearIndependent' F a
  let : Fintype J := Fintype.ofInjective f inj
  obtain ⟨b,hb⟩ := s.dual_tests f sp li
  let f₀ := (Finsupp.linearCombination F (g ∘ f)).comp li.repr
  obtain ⟨T,hT⟩ := f₀.exists_extend
  refine ⟨T,?_⟩
  intro i hi
  obtain ⟨j,nz⟩ : ∃ j, a i (b j) ≠ 0 := by
    by_contra! no
    exact hi (b.ext no)
  have eq := s.same nz ((on_line (hb j _ (Submodule.subset_span ⟨i,rfl⟩))).resolve_left nz)
  refine ⟨f j,eq,?_⟩
  rw [eq]
  let u : Submodule.span F (Set.range (a ∘ f)) := ⟨a (f j),Submodule.subset_span ⟨j,rfl⟩⟩
  change (T.comp (Submodule.span F (Set.range (a ∘ f))).subtype) u = g (f j)
  rw [hT]
  unfold f₀
  rw [LinearMap.comp_apply,li.repr_eq_single j u rfl]
  simp
end Short
end

-- ColumnKernel
/-! Removing one column with a linear section. The projected family still
consists of simple generators and covers all evaluations. -/
section
variable {X Y V I : Type} [AddCommGroup X] [Module F X]
    [AddCommGroup Y] [Module F Y] [AddCommGroup V] [Module F V]

def strip (y : Y) (T : (X →ₗ[F] V) →ₗ[F] (Y →ₗ[F] X →ₗ[F] V)) :
    (Y →ₗ[F] X →ₗ[F] V) →ₗ[F] Y →ₗ[F] X →ₗ[F] V :=
  LinearMap.id - T.comp (LinearMap.applyₗ y)

def restrictY (P : Submodule F Y) :
    (Y →ₗ[F] X →ₗ[F] V) →ₗ[F] P →ₗ[F] X →ₗ[F] V where
  toFun a := a.domRestrict P
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

theorem send_span {A B : Type} [AddCommGroup A] [Module F A] [AddCommGroup B] [Module F B]
    (f : A →ₗ[F] B) (a : I → A) {r : A} (m : r ∈ Submodule.span F (Set.range a)) :
    f r ∈ Submodule.span F (Set.range fun i => f (a i)) := by
  have sub : Submodule.span F (Set.range a) ≤
      (Submodule.span F (Set.range fun i => f (a i))).comap f := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact Submodule.subset_span ⟨i,rfl⟩
  exact sub m

variable {E : Submodule F (X →ₗ[F] V)}
    {g : I → (Y →ₗ[F] X →ₗ[F] V)} {y : Y}
    {T : (X →ₗ[F] V) →ₗ[F] (Y →ₗ[F] X →ₗ[F] V)}
    {p : Y →ₗ[F] F}

theorem stripped_mem (p : Y →ₗ[F] F) (T : (X →ₗ[F] V) →ₗ[F] (Y →ₗ[F] X →ₗ[F] V))
    {r : Y →ₗ[F] X →ₗ[F] V} (m : r ∈ Submodule.span F (Set.range g)) (z : r y = 0) :
    r.domRestrict p.ker ∈ Submodule.span F (Set.range fun i =>
      (strip y T (g i)).domRestrict p.ker) := by
  have e : strip y T r = r := by change r - T (r y) = r; rw [z,map_zero,sub_zero]
  have h := send_span ((restrictY p.ker).comp (strip y T)) g m
  rw [LinearMap.comp_apply,e] at h
  exact h

theorem strip_covers (cov : Covers E g) (py : p y = 1)
    (T : (X →ₗ[F] V) →ₗ[F] (Y →ₗ[F] X →ₗ[F] V)) :
    Covers E (fun i => (strip y T (g i)).domRestrict p.ker) := by
  intro l
  obtain ⟨k,hk⟩ := l.exists_extend
  let a := k - p.smulRight (k y)
  have z : (E.subtype.comp a) y = 0 := by
    have hy : a y = 0 := by simp [a,py]
    rw [LinearMap.comp_apply,hy,map_zero]
  have eq : E.subtype.comp l = (E.subtype.comp a).domRestrict p.ker := by
    apply LinearMap.ext
    intro t
    change E.subtype (l t) = E.subtype (k t.val - p t.val • k y)
    rw [LinearMap.mem_ker.mp t.property,zero_smul,sub_zero,← hk]
    rfl
  rw [eq]
  exact stripped_mem p T (cov a) z

/-- A common nonzero value on one column identifies the label. -/
theorem same_label {a b : Y →ₗ[F] X →ₗ[F] V}
    (sa : Simple a) (sb : Simple b) (ne : a y ≠ 0) (eq : a y = b y) :
    Simple (a-b) := by
  obtain ⟨l,hl⟩ := sa
  obtain ⟨k,hk⟩ := sb
  obtain ⟨t,nt⟩ : ∃ t, b y t ≠ 0 := by
    by_contra! all
    exact ne (eq.trans (LinearMap.ext all))
  refine ⟨l,?_⟩
  intro z x hx
  have kz : k x = 0 := by
    rcases binary_scalar (k x) with e|e
    · exact e
    have z0 := hl y x hx
    rw [eq,at_active (hk y) nt x,e,one_smul] at z0
    exact absurd z0 nt
  change a z x - b z x = 0
  rw [hl z x hx,hk z x kz,sub_zero]

theorem strip_props (sim : ∀ i, Simple (g i))
    (pick : ∀ i, g i y ≠ 0 → ∃ j, g i y = g j y ∧ T (g i y) = g j) (i : I) :
    Simple (strip y T (g i)) ∧ (strip y T (g i)) y = 0 ∧
      strip y T (g i) ∈ Submodule.span F (Set.range g) := by
  change Simple (g i - T (g i y)) ∧ (g i - T (g i y)) y = 0 ∧ g i - T (g i y) ∈ _
  have m (j) : g j ∈ Submodule.span F (Set.range g) := Submodule.subset_span ⟨j,rfl⟩
  by_cases h : g i y = 0
  · rw [h,map_zero,sub_zero]
    exact ⟨sim i,h,m i⟩
  obtain ⟨j,eq,r⟩ := pick i h
  rw [r]
  exact ⟨same_label (sim i) (sim j) h eq, sub_eq_zero.mpr eq,Submodule.sub_mem _ (m i) (m j)⟩

variable [FiniteDimensional F X] [FiniteDimensional F V] [FiniteDimensional F Y]

/-- Restrict the generators that vanish on y. Their checks are in a
proper subspace of the original check space, even before restriction. -/
theorem kernel_checks (P : Submodule F Y) (h : Expands E) (sim : ∀ i, Simple (g i))
    (hit : ∃ i, g i y ≠ 0) {u : I → (Y →ₗ[F] X →ₗ[F] V)}
    (van : ∀ i, u i y = 0) (mem : ∀ i, u i ∈ Submodule.span F (Set.range g)) :
    finrank F (checks E (fun i => (u i).domRestrict P)) < finrank F (checks E g) := by
  let W := checks E g
  let ev : (Y →ₗ[F] ((X →ₗ[F] V) ⧸ E)) →ₗ[F] ((X →ₗ[F] V) ⧸ E) := LinearMap.applyₗ y
  let L := W ⊓ ev.ker
  have lt : L < W := by
    obtain ⟨i,ne⟩ := hit
    refine lt_of_le_not_ge inf_le_left ?_
    intro le
    have v : mark Y E (g i) ∈ L := le (Submodule.subset_span ⟨i,rfl⟩)
    exact ne (seen h (sim i) y (LinearMap.mem_ker.mp v.2))
  let r : (Y →ₗ[F] ((X →ₗ[F] V) ⧸ E)) →ₗ[F] P →ₗ[F] ((X →ₗ[F] V) ⧸ E) :=
    { toFun := fun z => z.domRestrict P
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have le : checks E (fun i => (u i).domRestrict P) ≤ L.map r := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    refine ⟨mark Y E (u i),⟨send_span (mark Y E) g (mem i),?_⟩,rfl⟩
    exact LinearMap.mem_ker.mpr ((mark_zero _ _ _).mpr (by rw [van]; exact E.zero_mem))
  exact lt_of_le_of_lt ((Submodule.finrank_mono le).trans (Submodule.finrank_map_le _ _))
    (Submodule.finrank_lt_finrank_of_lt lt)
end

-- Preserve
/-! A generator in an optimal cover takes each rank-one test to its
own image line. The proof never compares two unordered bases. -/
section
variable {X Y V I : Type} [AddCommGroup X] [Module F X] [FiniteDimensional F X]
    [AddCommGroup Y] [Module F Y] [FiniteDimensional F Y]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] [Fintype I]
    {E : Submodule F (X →ₗ[F] V)} {g : I → (Y →ₗ[F] X →ₗ[F] V)}

theorem short_exists (ex : Expands E) (sep : Separates E)
    (wide : 3 ≤ finrank F E) (big : finrank F E < finrank F X)
    (cov : Covers E g) (sim : ∀ i, Simple (g i))
    (lo : 1 ≤ finrank F Y) (hi : finrank F Y ≤ 4)
    (lim : finrank F (checks E g) ≤ finrank F Y) :
    ∃ y : Y, y ≠ 0 ∧ Short E (fun i => g i y) := by
  obtain ⟨y,ny,s⟩ := one_column E ex wide g cov sim lo hi lim
  refine ⟨y,ny,ex,sep,big,wide,scalar_span E g cov ny,s,?_⟩
  intro i
  obtain ⟨l,h⟩ := sim i
  exact ⟨l,h y⟩

omit [FiniteDimensional F Y] in
/-- Restore the missing column by comparing with a scalar value that
vanishes at the specified test. -/
theorem restore {x : X} {v : V} (line : ∀ e ∈ E, e x ∈ Submodule.span F {v})
    (cov : Covers E g) (sim : ∀ i, Simple (g i)) {y : Y} (s : Short E (fun i => g i y))
    {p : Y →ₗ[F] F} (py : p y = 1)
    (step : ∀ r ∈ Submodule.span F (Set.range g), r y = 0 →
      ∀ z : p.ker, r z.val x ∈ Submodule.span F {v}) :
    ∀ r ∈ Submodule.span F (Set.range g), ∀ z, r z x ∈ Submodule.span F {v} := by
  let L := Submodule.span F {v}
  let S := Submodule.span F (Set.range g)
  have all (r : Y →ₗ[F] X →ₗ[F] V) (mr : r ∈ S) (h : r y ∈ E) (z : Y) :
      r z x ∈ L := by
    let e := p.smulRight (⟨r y,h⟩ : E)
    let k := E.subtype.comp e
    have mk : k ∈ S := cov e
    have rz : (r-k) y = 0 := by
      change r y - p y • r y = 0
      rw [py,one_smul,sub_self]
    let t : p.ker := ⟨z - p z • y,LinearMap.mem_ker.mpr (by simp [py])⟩
    have a := step _ (S.sub_mem mr mk) rz t
    change (r - k) (z - p z • y) x ∈ L at a
    rw [map_sub,map_smul,rz,smul_zero,sub_zero] at a
    have b : k z x ∈ L := line _ (e z).property
    simpa using L.add_mem (show r z x - k z x ∈ L from a) b
  obtain ⟨j,nj,zj⟩ := s.missed x v line
  obtain ⟨l,hl⟩ := sim j
  have miss (z) : g j z x = 0 := by
    apply hl z
    rcases binary_scalar (l x) with e|e
    · exact e
    apply False.elim
    apply nj
    apply LinearMap.ext
    intro t
    have eq := hl y (t - l t • x) (by simp [e])
    change g j y x = 0 at zj
    simpa [zj] using eq
  have live (i) : g i ∈ S := Submodule.subset_span ⟨i,rfl⟩
  have good (i) (z) : g i z x ∈ L := by
    by_cases hit : g i y = 0
    · exact all _ (live i) (hit.symm ▸ E.zero_mem) z
    have a := all (g i - g j) (S.sub_mem (live i) (live j)) (s.diff (i:=i) hit nj) z
    simpa only [LinearMap.sub_apply,miss,sub_zero] using a
  intro r mr z
  let ev : (Y →ₗ[F] X →ₗ[F] V) →ₗ[F] V := (LinearMap.applyₗ x).comp (LinearMap.applyₗ z)
  have le : S ≤ L.comap ev := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact good i z
  exact le mr

/-- Equality preserves each image line on all columns. -/
theorem preserves_lines (ex : Expands E) (sep : Separates E)
    (wide : 3 ≤ finrank F E) (big : finrank F E < finrank F X)
    (cov : Covers E g) (sim : ∀ i, Simple (g i)) (hi : finrank F Y ≤ 4)
    (lim : finrank F (checks E g) ≤ finrank F Y)
    (x : X) (v : V) (line : ∀ e ∈ E, e x ∈ Submodule.span F {v}) :
    ∀ r ∈ Submodule.span F (Set.range g), ∀ z, r z x ∈ Submodule.span F {v} := by
  generalize bound : finrank F Y = n at *
  induction n using Nat.strong_induction_on generalizing Y with
  | ind n ih =>
    by_cases lo : 1 ≤ finrank F Y
    · obtain ⟨y,ny,s⟩ := short_exists ex sep wide big cov sim lo (by omega) (by omega)
      obtain ⟨p,py⟩ := Projective.exists_dual_eq_one F ny
      have pn : p ≠ 0 := fun e => zero_ne_one ((DFunLike.congr_fun e y).symm.trans py)
      have dim := Dual.finrank_ker_add_one_of_ne_zero pn
      obtain ⟨T,pick⟩ := s.lift_values g
      let u := fun i => strip y T (g i)
      let a := fun i => (u i).domRestrict p.ker
      have facts := strip_props sim (y:=y) (T:=T) pick
      have simple (i) : Simple (a i) := by
        obtain ⟨l,h⟩ := (facts i).1
        exact ⟨l,fun z => h z.val⟩
      obtain ⟨j,nj,_⟩ := s.missed x v line
      have drop : finrank F (checks E a) < finrank F (checks E g) :=
        kernel_checks p.ker ex sim (y:=y) ⟨j,nj⟩ (u:=u)
          (fun i => (facts i).2.1) (fun i => (facts i).2.2)
      have red := ih (finrank F p.ker) (by omega) (g:=a) (strip_covers cov py T)
        simple (by omega) (by omega) (by omega)
      apply restore line cov sim s py
      intro r hr zr
      exact red _ (stripped_mem p T hr zr)
    have zero : finrank F Y = 0 := by omega
    have : Subsingleton Y := finrank_zero_iff.mp zero
    intro r _ z
    simp [Subsingleton.elim z (0 : Y)]
end

end Audit43.Binary.Expansion
end
