import Binary425Exact.PlaneAxes

/-!
# Simultaneous exclusions under two equations

A selection consists of four six-bit coefficient vectors and one
position witnessing a nonzero entry of the first form. Its bit mask
records every pair of equations satisfied by all four vectors.
A row or column obstruction involving just the prefix and one extra
rectangle can be checked once and used by several selections.
-/

set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace PlanePairs425
open Projection425 Rectangles425

def selected (l : List ℕ) (w : ℕ) : Hint :=
  ⟨reduce l (field 6 w 0),field 6 w 4,
    [reduce l (field 6 w 1),reduce l (field 6 w 2),reduce l (field 6 w 3)]⟩

def region (w : ℕ) :=
  possibleBits (field 6 w 0) &&& possibleBits (field 6 w 1) &&&
  possibleBits (field 6 w 2) &&& possibleBits (field 6 w 3)

def dead (s : List Code) (d : List (Code × ℕ)) :=
  d.all fun e => wide (e.1 :: s) e.2

def permits (l : List ℕ) (d : List (Code × ℕ)) (w : ℕ) (xs : List Code) :=
  checkCore (selected l w) (xs ++ d.map Prod.fst)

variable {s : List Code} {v : Extra s} {l : List ℕ} {i w : ℕ}
    {d : List (Code × ℕ)}

theorem Active.hit (u : Active v l i) (h : dead s d = true) (m : (region w).testBit i = true)
    {xs : List Code} (k : permits l d w xs = true) : ∃ j, v.p j ∈ xs := by
  simp only [region,Nat.testBit_and,Bool.and_eq_true] at m
  obtain ⟨⟨⟨a,b⟩,c⟩,e⟩ := m
  have r : ∀ x ∈ (selected l w).others, form (indices x) ∈ v.core := by
    intro x p
    simp only [selected,List.mem_cons,List.not_mem_nil,or_false] at p
    rcases p with rfl|rfl|rfl
    · exact u _ b
    · exact u _ c
    · exact u _ e
  obtain ⟨j,f⟩ := v.hit_core (k := selected l w) (xs := xs ++ d.map Prod.fst) (u _ a) r k
  refine ⟨j,?_⟩
  rcases List.mem_append.mp f with f|f
  · exact f
  obtain ⟨⟨x,y⟩,z,g⟩ := List.mem_map.mp f
  change x = v.p j at g
  subst x
  obtain ⟨t,q,r⟩ := v.possible
  rw [dead,List.all_eq_true] at h
  exfalso
  refine wide_sound (h _ z) ⟨t,q,?_⟩
  intro p mem
  rcases List.mem_cons.mp mem with rfl|m
  · exact r _ (List.mem_append_right _ (List.mem_ofFn.mpr ⟨j,rfl⟩))
  exact r _ (List.mem_append_left _ m)

def regionOf : List Step → ℕ
  | [] => full
  | a::t => region a.choice &&& regionOf t

theorem regionOf_mem {a : List Step} (h : (regionOf a).testBit i = true)
    {e : Step} (m : e ∈ a) : (region e.choice).testBit i = true := by
  induction a with
  | nil => simp at m
  | cons b a ih =>
    rw [regionOf,Nat.testBit_and,Bool.and_eq_true] at h
    rcases List.mem_cons.mp m with rfl|m
    · exact h.1
    exact ih h.2 m

def follow (l : List ℕ) (d : List (Code × ℕ)) (a : List Step) :
    ℕ → List Code → ℕ → Bool
  | 0,_,_ => false
  | n+1,t,z =>
    if h : z < a.length then
      let k := a[z]
      permits l d k.choice (k.next.map Prod.fst) &&
        k.next.all fun e => follow l d a n (e.1 :: t) e.2
    else wide t z

theorem follow_sound (u : Active v l i) (h : dead s d = true)
    {a : List Step} (m : (regionOf a).testBit i = true)
    {t : List Code} {n : ℕ} (f : follow l d a n t w = true)
    (r : ∀ p ∈ t, p ∈ s ++ List.ofFn v.p) : False := by
  induction n generalizing t w with
  | zero => simp [follow] at f
  | succ n ih =>
    rw [follow] at f
    split at f
    · rename_i b
      dsimp only at f
      rw [Bool.and_eq_true,List.all_eq_true] at f
      obtain ⟨j,e⟩ := u.hit h (regionOf_mem m (List.getElem_mem b)) f.1
      obtain ⟨⟨x,y⟩,p,q⟩ := List.mem_map.mp e
      change x = v.p j at q
      subst x
      apply ih (f.2 _ p)
      intro z mem
      rcases List.mem_cons.mp mem with rfl|mem
      · exact List.mem_append_right _ (List.mem_ofFn.mpr ⟨j,rfl⟩)
      exact r _ mem
    obtain ⟨g,b,k⟩ := v.possible
    exact wide_sound f ⟨g,b,fun p p' => k _ (r p p')⟩

def unionBits {α : Type} (f : α → ℕ) : List α → ℕ
  | [] => 0
  | a::t => f a ||| unionBits f t

theorem unionBits_mem {α : Type} {f : α → ℕ} {a : List α}
    (h : (unionBits f a).testBit i = true) : ∃ e ∈ a, (f e).testBit i = true := by
  induction a with
  | nil => simp [unionBits] at h
  | cons b a ih =>
    rw [unionBits,Nat.testBit_or,Bool.or_eq_true] at h
    rcases h with h|h
    · exact ⟨b,List.mem_cons_self,h⟩
    obtain ⟨e,m,r⟩ := ih h
    exact ⟨e,List.mem_cons_of_mem _ m,r⟩

structure PairTest where
  extra : List ℕ
  basis : ℕ
  forms : List ℕ
  singles : List ℕ
  barred : List (Code × ℕ)
  branches : List (List Step)

def pairTest (s : List Code) (k : PairTest) :=
  s.length ≤ 4 && k.extra.length == 6 && generate 22 s k.extra k.basis &&
  k.forms.length == 6 && k.forms.all (fun x => clears s (indices x)) &&
  dead s k.barred &&
  k.singles.all (fun w => permits k.forms k.barred w []) &&
  k.branches.all (fun a => follow k.forms k.barred a 5 s 0) &&
  (unionBits region k.singles ||| unionBits regionOf k.branches) == full

theorem pairTest_sound {k : PairTest} (h : pairTest s k = true) : ¬ Possible s := by
  intro p
  simp only [pairTest,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨len,e⟩,g⟩,f⟩,c⟩,b⟩,a⟩,z⟩,r⟩ := h
  obtain ⟨v⟩ := extra p len
  have leg := legal_of_possible p
  have bound := span_bound leg g
  obtain ⟨i,m,u⟩ := v.active (by omega) f (fun x y => clears_sound leg (c x y))
  rw [← r,Nat.testBit_or,Bool.or_eq_true] at m
  rcases m with m|m
  · obtain ⟨w,y,t⟩ := unionBits_mem m
    obtain ⟨_,q⟩ := u.hit b t (a w y)
    exact List.not_mem_nil q
  obtain ⟨j,y,t⟩ := unionBits_mem m
  exact follow_sound u b t (z j y) (fun _ mem => List.mem_append_left _ mem)

def pairBatch (B : Bank) (a : List (ℕ × PairTest)) :=
  a.all fun e => pairTest (entry B e.1) e.2

theorem pairBatch_sound {B : Bank} {a : List (ℕ × PairTest)} (h : pairBatch B a = true) :
    Excluded B (labelsOf (a.map Prod.fst)) := by
  apply excluded_of
  intro j m
  obtain ⟨p,r,rfl⟩ := List.mem_map.mp m
  exact pairTest_sound (List.all_eq_true.mp h p r)

end PlanePairs425
end
