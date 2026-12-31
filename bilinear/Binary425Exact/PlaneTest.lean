import Binary425Exact.PlaneParity
import Binary425Exact.PlaneDouble

/-!
# Testing a prefix of dimension at least fifteen

Each pattern selects four linear combinations among the five supplied
forms. If all four combinations belong to the private span, then some
further rectangle has to pass the corresponding determinant and
restriction tests. A single empty list of candidates closes a pattern.
A nonempty list can be treated recursively.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace PlanePairs425
open Projection425 Rectangles425

def Supports {s : List Code} (v : Extra s) (l : List ℕ) (c : ℕ) : Prop :=
  ∀ x, odd 5 c x = false → linear (reduce l x) ∈ v.core

def supported (c w : ℕ) : Bool :=
  !odd 5 c (field 5 w 0) && !odd 5 c (field 5 w 1) &&
  !odd 5 c (field 5 w 2) && !odd 5 c (field 5 w 3)

def selection (l : List ℕ) (w : ℕ) : Hint :=
  ⟨reduce l (field 5 w 0),field 5 w 4,
   [reduce l (field 5 w 1),reduce l (field 5 w 2),reduce l (field 5 w 3)]⟩

def selectCheck (l : List ℕ) (c w : ℕ) (xs : List Code) :=
  supported c w && checkCore (selection l w) xs

theorem Supports.hit {s : List Code} {v : Extra s} {l : List ℕ} {c w : ℕ} {xs : List Code}
    (h : Supports v l c) (k : selectCheck l c w xs = true) : ∃ i, v.p i ∈ xs := by
  simp only [selectCheck,supported,Bool.and_eq_true,Bool.not_eq_true'] at k
  obtain ⟨⟨⟨⟨a,b⟩,d⟩,e⟩,t⟩ := k
  refine v.hit_core (k := selection l w) (h _ a) ?_ t
  intro x m
  simp only [selection,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl
  · exact h _ b
  · exact h _ d
  · exact h _ e

structure PatternTest where
  extra : List ℕ
  basis : ℕ
  forms : List ℕ
  schedule : ℕ

def setup (s : List Code) (k : PatternTest) :=
  s.length ≤ 4 && k.extra.length == 5 && generate 21 s k.extra k.basis &&
    k.forms.length == 5 && k.forms.all fun a => clears s (indices a)

theorem setup_sound {s : List Code} {k : PatternTest} (h : setup s k = true)
    (p : Possible s) : ∃ (v : Extra s) (c : ℕ), c < 32 ∧ Supports v k.forms c := by
  simp only [setup,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,List.all_eq_true] at h
  obtain ⟨⟨⟨⟨b,e⟩,g⟩,f⟩,u⟩ := h
  obtain ⟨v⟩ := extra p b
  have leg := legal_of_possible p
  have a := span_bound leg g
  obtain ⟨c,r,t⟩ := v.pattern (by omega) (l := k.forms) (fun x m => clears_sound leg (u x m))
  rw [f] at r t
  exact ⟨v,c,r,t⟩

def direct (k : PatternTest) (c : ℕ) :=
  selectCheck k.forms c (field 25 k.schedule c) []

theorem direct_sound {s : List Code} {k : PatternTest} {v : Extra s} {c : ℕ}
    (u : Supports v k.forms c) (h : direct k c = true) : False := by
  obtain ⟨_,e⟩ := u.hit h
  exact List.not_mem_nil e

def patternCheck (s : List Code) (k : PatternTest) :=
  setup s k && (List.range 32).all (direct k)

theorem patternCheck_sound {s : List Code} {k : PatternTest} (h : patternCheck s k = true) :
    ¬ Possible s := by
  intro p
  rw [patternCheck,Bool.and_eq_true,List.all_eq_true] at h
  obtain ⟨v,c,r,t⟩ := setup_sound h.1 p
  exact direct_sound t (h.2 c (List.mem_range.mpr r))

def batch (B : Bank) (a : List (ℕ × PatternTest)) :=
  a.all fun e => patternCheck (entry B e.1) e.2

theorem batch_sound {B : Bank} {a : List (ℕ × PatternTest)} (v : batch B a = true) :
    Excluded B (labelsOf (a.map Prod.fst)) := by
  apply excluded_of
  intro i h
  obtain ⟨p,m,rfl⟩ := List.mem_map.mp h
  exact patternCheck_sound (List.all_eq_true.mp v p m)

end PlanePairs425
end
