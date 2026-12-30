import Binary425Exact.SingleCircuit

/-!
# A constant residual generator allows at most one relation

The two moments X and Y on a circuit are independent, since a common
direction would give the triangular form excluded by SingleCircuit425.
Thus each circuit spans all four coefficient rows. In a minimal set with
two relations the labels on the difference of any two supports would be
constant. Applying this also to the symmetric difference leaves only two
labels on the first support.
-/

set_option autoImplicit false
noncomputable section
namespace ConstantCase425
open Binary425 BinaryGrowth425 CrossRows425 Labels425 Moments425 CircuitRank425 Module Finset
open CommonPlane425 hiding F
open scoped Classical symmDiff

variable {J : Type} {a : J → Left} {b : J → Right} {S U D : Finset J}
variable {g : J → F} {r s v w : Row}

theorem formulas (e : Equations a b g 0 r s v w) (rel : dep (T a b) S) :
    (∀ i, weighted a b S 0 i = moment a g S 0 i • v + moment a g S 1 i • r) ∧
    (∀ i, weighted a b S 1 i = moment a g S 0 i • w + moment a g S 1 i • s) := by
  have z (k i) : moment a 0 S k i = 0 := by simp [moment]
  constructor
  · intro i
    rw [e.first S rel.2,z,zero_smul,add_zero]
  · intro i
    rw [e.second S rel.2,z,z,zero_smul,zero_smul,add_zero,add_zero,add_comm]

theorem independent (e : Equations a b g 0 r s v w) (ok : Good a b S)
    (c : circuit (T a b) S) :
    ∃ i k, moment a g S 0 i = 1 ∧
      moment a g S 1 k ≠ moment a g S 0 k * moment a g S 1 i := by
  let X := moment a g S 0
  let Y := moment a g S 1
  obtain ⟨hx,hy⟩ := formulas e c.1
  have pos : ∃ i, X i = 1 := by
    by_contra! no
    have z (i) : moment a g S 0 i = 0 := (TwoLabels425.binary _).resolve_right (no i)
    apply SingleCircuit425.exclude ok c Y 0 r s
    · intro i
      rw [hx,z,zero_smul,zero_add]
    · intro i
      rw [hy,z,zero_smul,zero_add,Pi.zero_apply,zero_smul,add_zero]
  obtain ⟨i,hi⟩ := pos
  have sep : ∃ k, Y k ≠ X k * Y i := by
    by_contra! eq
    apply SingleCircuit425.exclude ok c X 0 (v + Y i • r) (w + Y i • s)
    · intro j
      rw [hx,smul_add,← mul_smul,← eq]
    · intro j
      rw [hy,Pi.zero_apply,zero_smul,add_zero,smul_add,← mul_smul,← eq]
  obtain ⟨k,hk⟩ := sep
  exact ⟨i,k,hi,hk⟩

theorem both {W : Submodule F Row} {x y : Fin 4 → F} {i k : Fin 4}
    (one : x i = 1) (diff : y k ≠ x k * y i)
    (h : ∀ j, x j • v + y j • r ∈ W) : v ∈ W ∧ r ∈ W := by
  have p := h i
  rw [one,one_smul] at p
  have q := W.sub_mem (h k) (W.smul_mem (x k) p)
  rw [smul_add,← mul_smul,add_sub_add_left_eq_sub,← sub_smul,
    (TwoLabels425.binary _).resolve_left (sub_ne_zero.mpr diff),one_smul] at q
  exact ⟨(W.add_mem_iff_left (W.smul_mem _ q)).mp p,q⟩

theorem contains (e : Equations a b g 0 r s v w) (ok : Good a b S)
    (c : circuit (T a b) S) (d : dep (T a b) D) : V a b D ≤ rows a b S := by
  obtain ⟨i,k,one,sep⟩ := independent e ok c
  obtain ⟨hx,hy⟩ := formulas e c.1
  have h0 (j) : moment a g S 0 j • v + moment a g S 1 j • r ∈ rows a b S := by
    rw [← hx]
    exact inside a b S (coord a b S 0 j)
  have h1 (j) : moment a g S 0 j • w + moment a g S 1 j • s ∈ rows a b S := by
    rw [← hy]
    exact inside a b S (coord a b S 1 j)
  obtain ⟨mv,mr⟩ := both one sep h0
  obtain ⟨mw,ms⟩ := both one sep h1
  obtain ⟨fx,fy⟩ := formulas e d
  apply V_le.mpr
  intro l j
  fin_cases l
  · exact (fx j).symm ▸ (rows a b S).add_mem ((rows a b S).smul_mem _ mv)
      ((rows a b S).smul_mem _ mr)
  · exact (fy j).symm ▸ (rows a b S).add_mem ((rows a b S).smul_mem _ mw)
      ((rows a b S).smul_mem _ ms)

theorem difference (e : Equations a b g 0 r s v w) (ok : Good a b U)
    (m : minimalTwo (T a b) U) (su : S ⊆ U) (du : D ⊆ U)
    (sdep : dep (T a b) S) (d : dep (T a b) D) : mono a (S \ D) := by
  obtain ⟨P,pd,p,min⟩ := minimum (dep (T a b)) d
  have h := contains e (ok.sub (pd.trans du)) ⟨p,min⟩ sdep
  by_cases ns : (S \ D).Nonempty
  · obtain ⟨l,hl⟩ := ns
    refine ⟨a l,fun j hj => ?_⟩
    have sub : S \ D ⊆ S \ P := sdiff_subset_sdiff (Subset.refl _) pd
    apply CircuitRank425.ext
    intro k i
    exact diff m su (pd.trans du) p (A a k i) (h (coord a b S k i)) j (sub hj) l (sub hl)
  exact ⟨0,fun j hj => False.elim (ns ⟨j,hj⟩)⟩

theorem at_most_one (e : Equations a b g 0 r s v w) (ok : Good a b U) :
    ¬ two (T a b) U := by
  intro two
  obtain ⟨W,wu,h,least⟩ := minimum (CommonPlane425.two (T a b)) two
  have m : minimalTwo (T a b) W := ⟨h,least⟩
  obtain ⟨P,Q,pu,qu,p,q,ne⟩ := h
  obtain ⟨u,hu⟩ := difference e (ok.sub wu) m pu qu p q
  obtain ⟨v,hv⟩ := difference e (ok.sub wu) m pu
    (symmDiff_subset_union.trans (union_subset pu qu)) p (cancel p q ne)
  apply ok.many (pu.trans wu) p
  refine ⟨u,v,fun j hj => ?_⟩
  by_cases jq : j ∈ Q
  · exact .inr (hv j (by simp [hj,jq]))
  exact .inl (hu j (mem_sdiff.mpr ⟨hj,jq⟩))

end ConstantCase425
end
