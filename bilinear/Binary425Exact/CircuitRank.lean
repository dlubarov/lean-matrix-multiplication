import Binary425Exact.Moments

/-!
# Reading the number of labels from sums on a circuit

A linear projection retaining the differences of all label coordinates
on a group must have image dimension at least two if that group has
three labels. Apply this first to the identity and then to the quotient
by the span of a second circuit.
-/

set_option autoImplicit false
noncomputable section
namespace CircuitRank425
open Binary425 BinaryGrowth425 CrossRows425 Labels425 Moments425 Module Finset
open CommonPlane425 hiding F
open scoped Classical symmDiff

variable {J : Type} {a : J → Left} {b : J → Right} {S U D G : Finset J}

def rows (a : J → Left) (b : J → Right) (S : Finset J) : Submodule F Row :=
  Submodule.span F (Set.range fun j : S => T a b j)

def V (a : J → Left) (b : J → Right) (S : Finset J) : Submodule F Row :=
  Submodule.span F (Set.range fun z : Fin 2 × Fin 4 => weighted a b S z.1 z.2)

theorem coord (a : J → Left) (b : J → Right) (S : Finset J) (k i) :
    weighted a b S k i ∈ V a b S :=
  Submodule.subset_span ⟨(k,i),rfl⟩

theorem V_le {W : Submodule F Row} :
    V a b S ≤ W ↔ ∀ k i, weighted a b S k i ∈ W := by
  refine ⟨fun h k i => h (coord a b S k i),fun h => Submodule.span_le.mpr ?_⟩
  rintro _ ⟨⟨k,i⟩,rfl⟩
  exact h k i

theorem inside (a : J → Left) (b : J → Right) (S : Finset J) :
    V a b S ≤ rows a b S := by
  apply V_le.mpr
  intro k i
  exact Submodule.sum_mem _ fun j hj =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨j,hj⟩,rfl⟩)

theorem ext {u v : Left} (e : ∀ k i, x u k i = x v k i) : u = v := by
  apply sub_eq_zero.mp
  apply LinearMap.ext
  apply Projection425.linear_zero
  intro i k
  exact sub_eq_zero.mpr (e k i)

theorem sum_filter (S : Finset J) (u : J → Row) (w : J → F) :
    ∑ j ∈ S.filter (fun j => w j = 1), u j = ∑ j ∈ S, w j • u j := by
  rw [Finset.sum_filter]
  apply sum_congr rfl
  intro j _
  rcases TwoLabels425.binary (w j) with h|h <;> simp [h]

theorem constant (c : circuit (T a b) S) (w : J → F)
    (e : ∑ j ∈ S, w j • T a b j = 0) :
    ∀ i ∈ S, ∀ j ∈ S, w i = w j := by
  intro i hi j hj
  have eq := c.2 _ (filter_subset (fun j => w j = w i) S)
    ⟨⟨i,mem_filter.mpr ⟨hi,rfl⟩⟩,TwoLabels425.fiber S _ w c.1.2 e (w i)⟩
  exact (mem_filter.mp (eq.symm ▸ hj : j ∈ S.filter (fun j => w j = w i))).2.symm

theorem diff (m : minimalTwo (T a b) U) (su : S ⊆ U) (du : D ⊆ U)
    (d : dep (T a b) D) (w : J → F)
    (e : ∑ j ∈ S, w j • T a b j ∈ rows a b D) :
    ∀ i ∈ S \ D, ∀ j ∈ S \ D, w i = w j := by
  obtain ⟨B,bd,be⟩ := subset_sum e
  let A := S.filter fun j => w j = 1
  have au : A ⊆ U := (filter_subset _ _).trans su
  have eq : ∑ j ∈ A, T a b j = ∑ j ∈ B, T a b j := (sum_filter S _ _).trans be.symm
  have z : ∑ j ∈ A ∆ B, T a b j = 0 := by
    have ha := sum_sdiff (f:=T a b) (inter_subset_left : A ∩ B ⊆ A)
    have hb := sum_sdiff (f:=T a b) (inter_subset_right : A ∩ B ⊆ B)
    have sub : A ∆ B = A \ (A ∩ B) ∪ (B \ (A ∩ B)) := by
      ext i
      simp only [mem_symmDiff,mem_sdiff,mem_union,mem_inter]
      tauto
    have dis : Disjoint (A \ (A ∩ B)) (B \ (A ∩ B)) := by
      apply disjoint_left.mpr
      simp only [mem_sdiff,mem_inter]
      tauto
    rw [sub,sum_union dis,add_right_cancel (ha.trans (eq.trans hb.symm)),twice]
  have imp (i j) (hi : i ∈ S \ D) (hj : j ∈ S \ D) (one : w i = 1) : w j = 1 := by
    obtain ⟨is,id⟩ := mem_sdiff.mp hi
    obtain ⟨js,jd⟩ := mem_sdiff.mp hj
    have mem : i ∈ A ∆ B := mem_symmDiff.mpr (.inl ⟨mem_filter.mpr ⟨is,one⟩,fun h => id (bd h)⟩)
    have cov := exhaustive m (symmDiff_subset_union.trans (union_subset au (bd.trans du)))
      du ⟨⟨i,mem⟩,z⟩ d (fun h => id (h ▸ mem))
    have hj' := mem_union.mp (cov.symm ▸ su js : j ∈ A ∆ B ∪ D)
    exact (mem_filter.mp ((mem_symmDiff.mp (hj'.resolve_right jd)).resolve_right
      (fun h => jd (bd h.1))).1).2
  intro i hi j hj
  rcases TwoLabels425.binary (w i) with zi|zi <;> rcases TwoLabels425.binary (w j) with zj|zj
  · exact zi.trans zj.symm
  · exact (imp j i hj hi zj).trans zj.symm
  · exact zi.trans (imp i j hi hj zi).symm
  · exact zi.trans zj.symm

section
variable {E : Type} [AddCommGroup E] [Module F E]

theorem thin {W : Submodule F E} (dim : finrank F W ≤ 1) [FiniteDimensional F W]
    {u v : E} (hu : u ∈ W) (hv : v ∈ W) (ne : u ≠ 0) : v = 0 ∨ v = u := by
  have nz : (⟨u,hu⟩ : W) ≠ 0 := fun h => ne (congrArg Subtype.val h)
  have pos : 0 < finrank F W := finrank_pos_iff.mpr (show Nontrivial W from ⟨_,_,nz⟩)
  have top := (finrank_eq_one_iff_of_ne_zero _ nz).mp (show finrank F W = 1 from le_antisymm dim pos)
  obtain ⟨k,h⟩ := Submodule.mem_span_singleton.mp
    (show (⟨v,hv⟩ : W) ∈ F ∙ (⟨u,hu⟩ : W) by rw [top]; exact Submodule.mem_top)
  have e : k • u = v := congrArg Subtype.val h
  rcases TwoLabels425.binary k with h|h
  · left; simpa [h] using e.symm
  · right; simpa [h] using e.symm

theorem few_of (π : Row →ₗ[F] E) (dim : finrank F ((V a b S).map π) ≤ 1)
    (read : ∀ w : J → F, π (∑ j ∈ S, w j • T a b j) = 0 →
      ∀ i ∈ G, ∀ j ∈ G, w i = w j) : few a G := by
  by_cases vary : ∃ k i, π (weighted a b S k i) ≠ 0
  · obtain ⟨k,i,ne⟩ := vary
    have split (j l) (hj : j ∈ G) (hl : l ∈ G) (same : A a k i j = A a k i l) :
        a j = a l := by
      apply ext
      intro r s
      rcases thin dim (Submodule.mem_map_of_mem (coord a b S k i))
        (Submodule.mem_map_of_mem (coord a b S r s)) ne with z|eq
      · exact read (A a r s) z j hj l hl
      have z : π (∑ j ∈ S, (A a r s j + A a k i j) • T a b j) = 0 := by
        simp only [add_smul,sum_add_distrib]
        change π (weighted a b S r s + weighted a b S k i) = 0
        rw [map_add,eq,twice]
      have h := read _ z j hj l hl
      rw [same] at h
      exact add_right_cancel h
    have pick (c : F) : ∃ u, ∀ j ∈ G, A a k i j = c → a j = u := by
      by_cases h : ∃ j ∈ G, A a k i j = c
      · obtain ⟨j,hj,e⟩ := h
        exact ⟨a j,fun l hl f => split l j hl hj (f.trans e.symm)⟩
      exact ⟨0,fun j hj e => False.elim (h ⟨j,hj,e⟩)⟩
    obtain ⟨u,hu⟩ := pick 0
    obtain ⟨v,hv⟩ := pick 1
    exact ⟨u,v,fun j hj => (TwoLabels425.binary _).imp (hu j hj) (hv j hj)⟩
  · push Not at vary
    by_cases n : G.Nonempty
    · obtain ⟨l,hl⟩ := n
      exact ⟨a l,a l,fun j hj => .inl (ext fun k i => read (A a k i) (vary k i) j hj l hl)⟩
    exact ⟨0,0,fun j hj => False.elim (n ⟨j,hj⟩)⟩
end

theorem lower (ok : Good a b U) (su : S ⊆ U) (c : circuit (T a b) S) :
    2 ≤ finrank F (V a b S) := by
  by_contra! bad
  apply ok.many su c.1
  apply few_of (S:=S) (b:=b) LinearMap.id _ (constant c)
  rw [Submodule.map_id]
  omega

theorem group (m : minimalTwo (T a b) U) (su : S ⊆ U) (du : D ⊆ U)
    (d : dep (T a b) D) {Γ : Submodule F Row} (dim : finrank F Γ ≤ 3)
    (vs : V a b S ≤ Γ) (vd : V a b D ≤ Γ) (large : 2 ≤ finrank F (V a b D)) :
    few a (S \ D) := by
  have bounds := Generators425.dim_image Γ (V a b D).mkQ
  rw [Submodule.ker_mkQ,inf_eq_right.mpr vd] at bounds
  apply few_of (S:=S) (b:=b) (V a b D).mkQ ((Submodule.finrank_mono
    (Submodule.map_mono vs)).trans (by omega))
  intro w e
  exact diff m su du d w (inside a b D ((Submodule.Quotient.mk_eq_zero _).mp e))

end CircuitRank425
end
