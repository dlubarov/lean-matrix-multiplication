import Binary425Exact.TwentySupport

/-!
# The two reduced product lists

Deleting the twenty indicated entries cannot create a new complete
space. Conversely, a complete space missing all deleted products is
still complete on the shorter list. For the two remaining systems,
the support certificates therefore give an equivalence with ordinary
completeness tests on the two shorter lists.
-/

set_option autoImplicit false
namespace Restricted425
open Module Projection425 ProductSpan425 SupportTree425 Support425
open Truth425 (Case)
open Products425 (products)
open Catalog425 (Pair)

def select (P : List Pair) (x : ℕ) :=
  ((List.finRange P.length).filter fun j => !(x.testBit j.val)).map P.get

def live (P : List Pair) (W : Space) : Set (Z × D) :=
  {a | (∃ p ∈ P, a = product p) ∧ a.2 ∈ W}

def Excluded (P : List Pair) : Prop :=
  ∀ W : Space, finrank F W = 12 →
    Submodule.span F (live P W) ≠ (⊤ : Submodule F Z).prod W

variable {z : Case} {P : List Pair} {x : ℕ} {W : Space}

theorem subset (e : products z = P) : live (select P x) W ⊆ active z W := by
  rintro _ ⟨⟨p,h,rfl⟩,m⟩
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
  exact ⟨⟨_,by rw [e]; exact List.get_mem _ _,rfl⟩,m⟩

theorem same (e : products z = P) (miss : ¬ Hits P W x) :
    live (select P x) W = active z W := by
  refine Set.Subset.antisymm (subset e) ?_
  rintro _ ⟨⟨p,h,rfl⟩,m⟩
  rw [e] at h
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp h
  have b : x.testBit i.val = false := Bool.eq_false_iff.mpr (fun v => miss ⟨i,m,v⟩)
  exact ⟨⟨_,List.mem_map.mpr ⟨i,by simp [b],rfl⟩,rfl⟩,m⟩

theorem iff_forced (e : products z = P)
    (test : Forced z P x → ∀ {V : Space}, ProductSpan425.complete z V → 13 ≤ finrank F V) :
    Forced z P x ↔ Excluded (select P x) := by
  constructor
  · intro f V d c
    have h : ProductSpan425.complete z V := by
      apply le_antisymm
      · exact Submodule.span_le.mpr fun _ r => ⟨Submodule.mem_top,r.2⟩
      rw [← c]
      exact Submodule.span_mono (subset e)
    exact Nat.not_succ_le_self 12 ((test f h).trans_eq d)
  intro no V h d
  by_contra miss
  apply no V (le_antisymm d (SupportAction425.dimension h))
  rw [same e miss]
  exact h

def ninety := select Case1.points Case1.first
def ninetyTwo := select Case4.points Case4.first

theorem sizes : ninety.length = 90 ∧ ninetyTwo.length = 92 := by decide +kernel

theorem remaining_iff :
    TwentySupport425.Remaining ↔ Excluded ninety ∧ Excluded ninetyTwo :=
  and_congr (iff_forced Case1.enumeration Case1.lower) (iff_forced Case4.enumeration Case4.lower)

end Restricted425
