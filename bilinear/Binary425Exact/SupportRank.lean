import Binary425Exact.FinalSearch

/-!
# A rank certificate from supports of equations

Record a linear form on the defects by its truth table on the product
list. If a complete space exists, any form whose support contains a
certified obstruction must be nonzero on that space. Checking this
condition for every nonempty sum proves linear independence after
restriction, even without computing a basis of the ambient defect span.
-/

set_option autoImplicit false
namespace SupportRank425
open Module Projection425 TruthBits425 ProductSpan425
open Truth425 (Case)
open Catalog425 (Pair)
open Products425 (products)

def contains (x y : ℕ) := (x &&& y) == y

def coset (forbidden : List ℕ) : List ℕ → ℕ → Bool
  | [],x => forbidden.any (contains x)
  | y::l,x => coset forbidden l x && coset forbidden l (x ^^^ y)

def verify (forbidden : List ℕ) : List ℕ → Bool
  | [] => true
  | y::l => coset forbidden l y && verify forbidden l

noncomputable section

variable {V : Type} [AddCommGroup V] [Module F V] [FiniteDimensional F V]

/-- A mask may have more than one realization. Only additivity and
nonvanishing above a forbidden support are needed. -/
theorem independent (R : ℕ → V → Prop) (forbidden : List ℕ)
    (add : ∀ x y u v, R x u → R y v → R (x ^^^ y) (u+v))
    (nz : ∀ x u, R x u → ∀ y ∈ forbidden, contains x y = true → u ≠ 0)
    (l : List ℕ) (realized : ∀ x ∈ l, ∃ u, R x u) (ok : verify forbidden l = true) :
    l.length ≤ finrank F V := by
  suffices ∃ U : Submodule F V, l.length ≤ finrank F U ∧
      ∀ x v, R x v → coset forbidden l x = true → v ∉ U by
    obtain ⟨U,a,_⟩ := this
    exact a.trans (Submodule.finrank_le _)
  induction l with
  | nil =>
    refine ⟨⊥,by simp,?_⟩
    intro x v h t
    obtain ⟨y,m,u⟩ := List.any_eq_true.mp t
    exact fun z => nz x v h y m u (by simpa using z)
  | cons y l ih =>
    rw [verify,Bool.and_eq_true] at ok
    obtain ⟨v,r⟩ := realized y (List.mem_cons_self ..)
    obtain ⟨U,k,h⟩ := ih (fun z m => realized z (List.mem_cons_of_mem _ m)) ok.2
    let T := Submodule.span F (insert v (U : Set V))
    refine ⟨T,?_,?_⟩
    · have le : U ≤ T := fun t m => Submodule.subset_span (Set.mem_insert_of_mem _ m)
      have lt : finrank F U < finrank F T := by
        by_contra! rev
        have e := Submodule.eq_of_le_of_finrank_le le rev
        exact h y v r ok.1 (e.symm ▸ (show v ∈ T from
          Submodule.subset_span (Set.mem_insert _ _)))
      rw [List.length_cons]
      omega
    intro x u g c m
    rw [coset,Bool.and_eq_true] at c
    obtain ⟨a,j⟩ := Submodule.mem_span_insert'.mp m
    rw [Submodule.span_eq] at j
    rcases (show ∀ a : F, a = 0 ∨ a = 1 by decide) a with rfl|rfl
    · rw [zero_smul,add_zero] at j
      exact h _ _ g c.1 j
    rw [one_smul] at j
    exact h _ _ (add _ _ _ _ g r) c.2 j

def Carries (P : List Pair) (W : Space) (x : ℕ) (g : Dual F W) :=
  ∀ i : Fin P.length, ∀ h : (product (P.get i)).2 ∈ W,
    get i.val x = g ⟨_,h⟩

def Obstruction (P : List Pair) (x : ℕ) :=
  ∃ L : Dual F (Z × D), (∃ M, L (M,0) ≠ 0) ∧
    ∀ i : Fin P.length, L (product (P.get i)) = get i.val x

theorem rank {z : Case} {W : Space} (h : ProductSpan425.complete z W)
    {P : List Pair} (e : products z = P) (l forbidden : List ℕ)
    (defects : ∀ x ∈ l, ∃ G : Dual F D, ∀ i : Fin P.length, G (product (P.get i)).2 = get i.val x)
    (cert : ∀ y ∈ forbidden, Obstruction P y)
    (ok : verify forbidden l = true) : l.length ≤ finrank F W := by
  rw [← Subspace.dual_finrank_eq]
  refine independent (Carries P W) forbidden ?_ ?_ l ?_ ok
  · intro x y a b r s i m
    rw [TruthBits425.xor,r i m,s i m]
    rfl
  · rintro x u r y m a rfl
    obtain ⟨L,⟨M,v⟩,k⟩ := cert y m
    have le : Submodule.span F (active z W) ≤ L.ker := by
      apply Submodule.span_le.mpr
      rintro _ ⟨⟨p,u,rfl⟩,t⟩
      rw [e] at u
      obtain ⟨i,rfl⟩ := List.mem_iff_get.mp u
      apply LinearMap.mem_ker.mpr
      rw [k,← (show x &&& y = y from beq_iff_eq.mp a)]
      have b : get i.val x = 0 := r i t
      have q : x.testBit i.val = false := by
        unfold TruthBits425.get bit at b
        split at b
        · exact (one_ne_zero b).elim
        exact Bool.eq_false_iff.mpr (by assumption)
      simp [TruthBits425.get,bit,Nat.testBit_and,q]
    rw [h] at le
    exact v (LinearMap.mem_ker.mp (le ⟨Submodule.mem_top,W.zero_mem⟩))
  · intro x m
    obtain ⟨G,h⟩ := defects x m
    exact ⟨G.domRestrict W,fun i _ => (h i).symm⟩

end
end SupportRank425
