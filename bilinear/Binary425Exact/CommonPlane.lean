import Binary425
import Mathlib.Data.Finset.SymmDiff

/-!
# From the local three-group argument to a common plane

Every minimal dependency extends to a minimal set with two dependencies.
The geometric hypotheses are local constancy of the label on such a set
and the existence of a common nonzero subset sum for disjoint circuits.
In Section 13 the label is the column plane, and the common sum comes
from intersecting two subspaces of dimension at least two in Γ.
-/

set_option autoImplicit false
namespace CommonPlane425
open Finset
open scoped symmDiff

abbrev F := ZMod 2
variable {J E L : Type} [AddCommGroup E] [Module F E]
variable (T : J → E)

def dep (A : Finset J) : Prop := A.Nonempty ∧ ∑ j ∈ A, T j = 0

def circuit (A : Finset J) : Prop :=
  dep T A ∧ ∀ B, B ⊆ A → dep T B → B = A

def two (U : Finset J) : Prop :=
  ∃ A B, A ⊆ U ∧ B ⊆ U ∧ dep T A ∧ dep T B ∧ A ≠ B

def minimalTwo (U : Finset J) : Prop :=
  two T U ∧ ∀ V, V ⊆ U → two T V → V = U

theorem minimum {U : Finset J} (p : Finset J → Prop) (h : p U) :
    ∃ A, A ⊆ U ∧ p A ∧ ∀ B, B ⊆ A → p B → B = A := by
  classical
  let choices := U.powerset.filter p
  have on : U ∈ choices := mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),h⟩
  obtain ⟨A,ha,le⟩ := exists_min_image choices Finset.card ⟨U,on⟩
  obtain ⟨ain,pa⟩ := mem_filter.mp ha
  have sub := mem_powerset.mp ain
  refine ⟨A,sub,pa,?_⟩
  intro B b hb
  exact eq_of_subset_of_card_le b (le B (mem_filter.mpr ⟨mem_powerset.mpr (b.trans sub),hb⟩))

theorem twice (x : E) : x + x = 0 := by
  have z : (1 : F) + 1 = 0 := by decide
  simpa only [add_smul,one_smul,zero_smul] using congrArg (fun t : F => t • x) z

variable {T}

theorem cancel [DecidableEq J] {A B : Finset J}
    (a : dep T A) (b : dep T B) (ne : A ≠ B) : dep T (A ∆ B) := by
  have eq : A ∆ B = (A ∪ B) \ (A ∩ B) := by
    ext i
    simp only [mem_symmDiff,mem_sdiff,mem_union,mem_inter]
    tauto
  have le : A ∩ B ⊆ A ∪ B := inter_subset_left.trans subset_union_left
  have h := sum_union_inter (s₁:=A) (s₂:=B) (f:=T)
  rw [a.2,b.2,add_zero,← sum_sdiff le,add_assoc,twice,add_zero] at h
  exact ⟨ne_empty_iff_nonempty.mp (mt symmDiff_eq_empty.mp ne),by rw [eq]; exact h⟩

/-- Deleting a single index can destroy at most one independent relation. -/
theorem avoid {U : Finset J} (u : two T U) (i : J) :
    ∃ A, A ⊆ U ∧ dep T A ∧ i ∉ A := by
  classical
  obtain ⟨A,B,au,bu,a,b,ne⟩ := u
  by_cases ia : i ∈ A
  · by_cases ib : i ∈ B
    · refine ⟨A ∆ B,symmDiff_subset_union.trans (union_subset au bu),cancel a b ne,?_⟩
      simp [mem_symmDiff,ia,ib]
    · exact ⟨B,bu,b,ib⟩
  · exact ⟨A,au,a,ia⟩

theorem circuit_through {A : Finset J} (h : dep T A) {i : J} (hi : i ∈ A) :
    ∃ B, B ⊆ A ∧ circuit T B ∧ i ∈ B := by
  classical
  obtain ⟨B,ba,⟨b,ib⟩,minB⟩ := minimum (U:=A) (fun C => dep T C ∧ i ∈ C) ⟨h,hi⟩
  refine ⟨B,ba,⟨b,?_⟩,ib⟩
  intro C cb c
  by_cases ic : i ∈ C
  · exact minB _ cb ⟨c,ic⟩
  have ne : B ≠ C := fun e => ic (e ▸ ib)
  have sub : B ∆ C ⊆ B := symmDiff_subset_union.trans (union_subset (Subset.refl _) cb)
  have eq := minB (B ∆ C) sub ⟨cancel b c ne,mem_symmDiff.mpr (.inl ⟨ib,ic⟩)⟩
  obtain ⟨j,hj⟩ := c.1
  have both := cb hj
  have bad : j ∈ B ∆ C := by rw [eq]; exact both
  simp [mem_symmDiff,hj,both] at bad

theorem extends_to_two {U A : Finset J} (h : two T U) (a : circuit T A) (au : A ⊆ U) :
    ∃ W, A ⊆ W ∧ W ⊆ U ∧ minimalTwo T W := by
  classical
  obtain ⟨W,wu,⟨aw,w⟩,minW⟩ :=
    minimum (U:=U) (fun W => A ⊆ W ∧ two T W) ⟨au,h⟩
  obtain ⟨i,ia⟩ := a.1.1
  obtain ⟨C,cw,c,ic⟩ := avoid w i
  have out : ¬ C ⊆ A := by
    intro ca
    exact ic ((a.2 C ca c).symm ▸ ia)
  obtain ⟨j,jc,ja⟩ := not_subset.mp out
  refine ⟨W,aw,wu,w,?_⟩
  intro V vw v
  by_cases av : A ⊆ V
  · exact minW _ vw ⟨av,v⟩
  obtain ⟨k,ka,kv⟩ := not_subset.mp av
  obtain ⟨B,bv,b,jb⟩ := avoid v j
  have ne : A ≠ B := by intro eq; exact kv (bv (eq ▸ ka))
  have eq := minW (A ∪ B) (union_subset aw (bv.trans vw))
    ⟨subset_union_left,A,B,subset_union_left,subset_union_right,a.1,b,ne⟩
  have bad := cw jc
  rw [← eq,mem_union] at bad
  exact False.elim (bad.elim ja jb)

/-- A common nonzero subset sum guarantees a third circuit meeting both
disjoint circuits. No choice of independent presentations is needed. -/
theorem bridge [DecidableEq J] {A B : Finset J}
    (a : circuit T A) (_b : circuit T B) (dis : Disjoint A B)
    (cross : ∃ V W, V ⊆ A ∧ W ⊆ B ∧ ∑ i ∈ V, T i ≠ 0 ∧ ∑ i ∈ V, T i = ∑ i ∈ W, T i) :
    ∃ C, C ⊆ A ∪ B ∧ circuit T C ∧ (∃ j ∈ A, j ∈ C) ∧ (∃ j ∈ B, j ∈ C) := by
  obtain ⟨V,W,va,wb,nz,eq⟩ := cross
  have dis' := Disjoint.mono va wb dis
  have someV : V.Nonempty := by
    by_contra! emp
    simp [emp] at nz
  obtain ⟨i,iv⟩ := someV
  have dep' : dep T (V ∪ W) := by
    refine ⟨⟨i,mem_union_left _ iv⟩,?_⟩
    rw [sum_union dis',← eq,twice]
  obtain ⟨C,sub,c,ic⟩ := circuit_through dep' (mem_union_left _ iv)
  refine ⟨C,sub.trans (union_subset_union va wb),c,⟨i,va iv,ic⟩,?_⟩
  have ncv : ¬ C ⊆ V := by
    intro cv
    have e := a.2 C (cv.trans va) c.1
    have ve : V = A := Subset.antisymm va (e ▸ cv)
    exact nz (by rw [ve]; exact a.1.2)
  obtain ⟨j,jc,jv⟩ := not_subset.mp ncv
  exact ⟨j,wb ((mem_union.mp (sub jc)).resolve_left jv),jc⟩

/-- Local constancy on minimal sets of nullity two propagates to
all positions occurring in dependencies. -/
theorem common {U : Finset J} (h : two T U) (plane : J → L)
    (localTwo : ∀ W, W ⊆ U → minimalTwo T W → ∀ i ∈ W, ∀ j ∈ W, plane i = plane j)
    (meet : ∀ A B, A ⊆ U → B ⊆ U → circuit T A → circuit T B → Disjoint A B →
      ∃ V W, V ⊆ A ∧ W ⊆ B ∧ ∑ i ∈ V, T i ≠ 0 ∧ ∑ i ∈ V, T i = ∑ i ∈ W, T i) :
    ∀ S S', S ⊆ U → S' ⊆ U → dep T S → dep T S' →
      ∀ i ∈ S, ∀ j ∈ S', plane i = plane j := by
  classical
  have same (A : Finset J) (au : A ⊆ U) (a : circuit T A) :
      ∀ i ∈ A, ∀ j ∈ A, plane i = plane j := by
    obtain ⟨W,aw,wu,w⟩ := extends_to_two h a au
    exact fun i hi j hj => localTwo W wu w i (aw hi) j (aw hj)
  intro S S' su su' s s' i hi j hj
  obtain ⟨A,asub,a,ia⟩ := circuit_through s hi
  obtain ⟨B,bsub,b,jb⟩ := circuit_through s' hj
  have au := asub.trans su
  have bu := bsub.trans su'
  by_cases dis : Disjoint A B
  · obtain ⟨C,sub,c,⟨r,ra,rc⟩,⟨t,tb,tc⟩⟩ := bridge a b dis (meet A B au bu a b dis)
    have cu := sub.trans (union_subset au bu)
    exact (same A au a i ia r ra).trans
      ((same C cu c r rc t tc).trans (same B bu b t tb j jb))
  · obtain ⟨r,ra,rb⟩ := not_disjoint_iff.mp dis
    exact (same A au a i ia r ra).trans (same B bu b r rb j jb)

open Module

/-- Binary span membership can be witnessed by an actual subset. -/
theorem subset_sum {A : Finset J} {x : E}
    (hx : x ∈ Submodule.span F (Set.range fun i : A => T i)) :
    ∃ B, B ⊆ A ∧ ∑ i ∈ B, T i = x := by
  classical
  obtain ⟨c,h⟩ := (Submodule.mem_span_range_iff_exists_fun F).mp hx
  let B := (univ : Finset A).filter (fun i => c i = 1)
  refine ⟨B.image Subtype.val,?_,?_⟩
  · intro i hi
    obtain ⟨j,_,rfl⟩ := mem_image.mp hi
    exact j.property
  · rw [sum_image Subtype.val_injective.injOn,← h]
    unfold B
    rw [sum_filter]
    refine sum_congr rfl ?_
    intro j _
    have bit : ∀ r : F, r = 0 ∨ r = 1 := by decide
    rcases bit (c j) with h|h <;> simp [h]

/-- The dimension condition supplies a common nonzero binary sum. -/
theorem intersect [FiniteDimensional F E] {A B : Finset J}
    {Γ V W : Submodule F E} (size : finrank F Γ ≤ 3)
    (dv : 2 ≤ finrank F V) (vg : V ≤ Γ)
    (va : V ≤ Submodule.span F (Set.range fun i : A => T i))
    (dw : 2 ≤ finrank F W) (wg : W ≤ Γ)
    (wb : W ≤ Submodule.span F (Set.range fun i : B => T i)) :
    ∃ S D, S ⊆ A ∧ D ⊆ B ∧ ∑ i ∈ S, T i ≠ 0 ∧ ∑ i ∈ S, T i = ∑ i ∈ D, T i := by
  have upper := Submodule.finrank_mono (sup_le vg wg)
  have dim := Submodule.finrank_sup_add_finrank_inf_eq V W
  have pos : 0 < finrank F (V ⊓ W : Submodule F E) := by omega
  have := Module.finrank_pos_iff.mp pos
  obtain ⟨x,nx⟩ := exists_ne (0 : ↥(V ⊓ W : Submodule F E))
  obtain ⟨S,sa,es⟩ := subset_sum (va x.property.1)
  obtain ⟨D,db,ed⟩ := subset_sum (wb x.property.2)
  refine ⟨S,D,sa,db,?_,es.trans ed.symm⟩
  intro z
  exact nx (Subtype.ext (es.symm.trans z))

omit [Module F E] in
theorem exhaustive [DecidableEq J] {U A B : Finset J} (h : minimalTwo T U)
    (au : A ⊆ U) (bu : B ⊆ U) (a : dep T A) (b : dep T B) (ne : A ≠ B) : A ∪ B = U :=
  h.2 _ (union_subset au bu) ⟨A,B,subset_union_left,subset_union_right,a,b,ne⟩

omit [Module F E] in
theorem proper {U A : Finset J} (h : minimalTwo T U) (au : A ⊆ U)
    (ne : A ≠ U) (a : dep T A) : circuit T A := by
  refine ⟨a,?_⟩
  intro B ba b
  by_contra n
  exact ne (h.2 _ au ⟨B,A,ba,Subset.refl _,b,a,n⟩)

/-- A minimal set of nullity two cannot have disjoint dependencies when
the circuit spaces have dimension at least two inside a three-space. -/
theorem overlap [FiniteDimensional F E] {U A B : Finset J} (h : minimalTwo T U)
    (Γ : Submodule F E) (size : finrank F Γ ≤ 3)
    (space : ∀ S, S ⊆ U → circuit T S → ∃ V : Submodule F E,
      2 ≤ finrank F V ∧ V ≤ Γ ∧ V ≤ Submodule.span F (Set.range fun i : S => T i))
    (au : A ⊆ U) (bu : B ⊆ U) (a : dep T A) (b : dep T B) : ¬ Disjoint A B := by
  classical
  intro dis
  obtain ⟨i,ia⟩ := a.1
  obtain ⟨j,jb⟩ := b.1
  have ac := proper h au (fun e => disjoint_left.mp dis (e.symm ▸ bu jb) jb) a
  have bc := proper h bu (fun e => disjoint_left.mp dis ia (e.symm ▸ au ia)) b
  obtain ⟨V,dv,vg,va⟩ := space A au ac
  obtain ⟨W,dw,wg,wb⟩ := space B bu bc
  obtain ⟨C,sub,c,⟨r,ra,rc⟩,⟨k,kb,kc⟩⟩ :=
    bridge ac bc dis (intersect size dv vg va dw wg wb)
  have cu := sub.trans (union_subset au bu)
  have ne : A ≠ C := fun e => disjoint_left.mp dis (e.symm ▸ kc) kb
  have cover := exhaustive h au cu a c.1 ne
  have bsub : B ⊆ C := by
    intro z hz
    have hzu := bu hz
    rw [← cover,mem_union] at hzu
    exact hzu.resolve_left (disjoint_left.mp dis.symm hz)
  have eq := c.2 B bsub b
  exact disjoint_left.mp dis ra (eq.symm ▸ rc)

/-- Two distinct binary dependencies produce exactly the three circuit
supports. Their complements in U are the three nonempty groups. -/
theorem three [FiniteDimensional F E] [DecidableEq J] {U A B : Finset J}
    (h : minimalTwo T U)
    (Γ : Submodule F E) (size : finrank F Γ ≤ 3)
    (space : ∀ S, S ⊆ U → circuit T S → ∃ V : Submodule F E,
      2 ≤ finrank F V ∧ V ≤ Γ ∧ V ≤ Submodule.span F (Set.range fun i : S => T i))
    (au : A ⊆ U) (bu : B ⊆ U) (a : dep T A) (b : dep T B) (ne : A ≠ B) :
    A ∪ B = U ∧ circuit T A ∧ circuit T B ∧ circuit T (A ∆ B) ∧
      (A ∩ B).Nonempty ∧ (A \ B).Nonempty ∧ (B \ A).Nonempty ∧
      ∀ D, D ⊆ U → dep T D → D = A ∨ D = B ∨ D = A ∆ B := by
  have eq := exhaustive h au bu a b ne
  have ab := cancel a b ne
  have sub : A ∆ B ⊆ U := symmDiff_subset_union.trans (union_subset au bu)
  obtain ⟨x,xa,xb⟩ := not_disjoint_iff.mp (overlap h Γ size space au bu a b)
  obtain ⟨y,ya,yab⟩ := not_disjoint_iff.mp (overlap h Γ size space au sub a ab)
  obtain ⟨z,zb,zab⟩ := not_disjoint_iff.mp (overlap h Γ size space bu sub b ab)
  have yb : y ∉ B := by simpa [mem_symmDiff,ya] using yab
  have za : z ∉ A := by simpa [mem_symmDiff,zb] using zab
  have xa' : x ∉ A ∆ B := by simp [mem_symmDiff,xa,xb]
  refine ⟨eq,proper h au (fun e => za (e.symm ▸ bu zb)) a,
    proper h bu (fun e => yb (e.symm ▸ au ya)) b,
    proper h sub (fun e => xa' (e.symm ▸ au xa)) ab,
    ⟨x,mem_inter.mpr ⟨xa,xb⟩⟩,⟨y,mem_sdiff.mpr ⟨ya,yb⟩⟩,⟨z,mem_sdiff.mpr ⟨zb,za⟩⟩,?_⟩
  intro D du d
  by_contra! bad
  have da := exhaustive h du au d a bad.1
  have db := exhaustive h du bu d b bad.2.1
  have dc := exhaustive h du sub d ab bad.2.2
  have inc : U ⊆ D := by
    intro j ju
    have h₁ := ju
    have h₂ := ju
    rw [← da,mem_union] at ju
    rw [← db,mem_union] at h₁
    rw [← dc,mem_union,mem_symmDiff] at h₂
    tauto
  have f := cancel d a bad.1
  have fa : D ∆ A ⊆ U := symmDiff_subset_union.trans (union_subset du au)
  apply overlap h Γ size space fa au f a
  apply disjoint_left.mpr
  intro j hj hja
  have jd := inc (au hja)
  simp [mem_symmDiff,jd,hja] at hj

/-- With the geometric hypotheses in the draft, the common-sum condition
follows from dimension alone. The conclusion concerns every relation,
including unions of several circuits. -/
theorem common_of_dimensions [FiniteDimensional F E] {U : Finset J}
    (h : two T U) (plane : J → L)
    (localTwo : ∀ W, W ⊆ U → minimalTwo T W → ∀ i ∈ W, ∀ j ∈ W, plane i = plane j)
    (Γ : Submodule F E) (size : finrank F Γ ≤ 3)
    (space : ∀ A, A ⊆ U → circuit T A → ∃ V : Submodule F E,
      2 ≤ finrank F V ∧ V ≤ Γ ∧ V ≤ Submodule.span F (Set.range fun i : A => T i)) :
    ∀ S S', S ⊆ U → S' ⊆ U → dep T S → dep T S' →
      ∀ i ∈ S, ∀ j ∈ S', plane i = plane j := by
  apply common h plane localTwo
  intro A B au bu a b _
  obtain ⟨V,dv,vg,va⟩ := space A au a
  obtain ⟨W,dw,wg,wb⟩ := space B bu b
  exact intersect size dv vg va dw wg wb

end CommonPlane425
