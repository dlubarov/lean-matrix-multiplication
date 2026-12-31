import Binary425Exact.PlaneGate

/-!
# Applying the dimension-sixteen test

Most prefixes have a single certificate with an empty allowed list.
For the other three, one functional forces the first choice and a
second functional can then force a different choice. Each leaf gives
a whole row or column in the span of the other rectangles.
-/

set_option autoImplicit false
noncomputable section
namespace PlanePairs425
open Rectangles425

def wide := lineCheck 28 51

theorem wide_sound {s : List Code} {w : ℕ} (test : wide s w = true) : ¬ Possible s :=
  line_failure test

structure Second where
  hint : Hint
  leaves : List (Code × ℕ)

inductive Choice where
  | fail (proof : ℕ)
  | split (test : Second)

structure DoubleTest where
  extra : List ℕ
  basis : ℕ
  hint : Hint
  options : List (Code × Choice)

def below (s : List Code) (p : Code) : Choice → Bool
  | .fail w => wide (p::s) w
  | .split k => checkHint s k.hint (k.leaves.map Prod.fst) &&
      k.leaves.all fun e => wide (e.1::p::s) e.2

def twice (s : List Code) (c : DoubleTest) :=
  s.length ≤ 4 && basisCheck s c.extra c.basis &&
  checkHint s c.hint (c.options.map Prod.fst) &&
    c.options.all fun e => below s e.1 e.2

theorem twice_sound {s : List Code} {c : DoubleTest} (h : twice s c = true) :
    ¬ Possible s := by
  intro p
  simp only [twice,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at h
  obtain ⟨⟨⟨sz,test⟩,first⟩,rest⟩ := h
  have b := basis_bound (legal_of_possible p) test
  obtain ⟨v⟩ := extra p sz
  obtain ⟨i,m⟩ := v.hit b first
  obtain ⟨⟨a,k⟩,u,e⟩ := List.mem_map.mp m
  change a = v.p i at e
  subst a
  have d := rest _ u
  obtain ⟨t,ha,r⟩ := v.possible
  have q : ∀ x ∈ v.p i :: s, x ∈ Set.range t := by
    intro x mem
    rcases List.mem_cons.mp mem with rfl|mem
    · exact r _ (List.mem_append_right _ (List.mem_ofFn.mpr ⟨i,rfl⟩))
    exact r _ (List.mem_append_left _ mem)
  cases k with
  | fail w => exact wide_sound (s := v.p i :: s) (w := w) d ⟨t,ha,q⟩
  | split k =>
    change below s (v.p i) (.split k) = true at d
    rw [below,Bool.and_eq_true,List.all_eq_true] at d
    obtain ⟨j,g⟩ := v.hit b d.1
    obtain ⟨⟨y,w⟩,m,e⟩ := List.mem_map.mp g
    change y = v.p j at e
    subst y
    refine wide_sound (d.2 _ m) ⟨t,ha,?_⟩
    intro z mem
    rcases List.mem_cons.mp mem with rfl|mem
    · exact r _ (List.mem_append_right _ (List.mem_ofFn.mpr ⟨j,rfl⟩))
    exact q _ mem

def labelsOf : List ℕ → ℕ
  | [] => 0
  | i::l => 2^i ||| labelsOf l

def Excluded (B : Bank) (m : ℕ) := ∀ i, m.testBit i = true → ¬ Possible (entry B i)

theorem excluded_of {B : Bank} {l : List ℕ}
    (h : ∀ i ∈ l, ¬ Possible (entry B i)) : Excluded B (labelsOf l) := by
  intro i m
  induction l with
  | nil => simp [labelsOf] at m
  | cons j l ih =>
    rw [labelsOf,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_two_pow,decide_eq_true_eq] at m
    rcases m with rfl|e
    · exact h _ List.mem_cons_self
    exact ih (fun _ z => h _ (List.mem_cons_of_mem _ z)) e

theorem Excluded.join {B : Bank} {a b : ℕ} (x : Excluded B a) (y : Excluded B b) :
    Excluded B (a ||| b) := by
  intro i m
  rw [Nat.testBit_or,Bool.or_eq_true] at m
  exact m.elim (x i) (y i)

def tests (B : Bank) (a : List (ℕ × FullTest)) :=
  a.all fun e => quick (entry B e.1) e.2

theorem tests_sound {B : Bank} {a : List (ℕ × FullTest)} (v : tests B a = true) :
    Excluded B (labelsOf (a.map Prod.fst)) := by
  apply excluded_of
  intro i h
  obtain ⟨p,m,rfl⟩ := List.mem_map.mp h
  exact quick_sound (List.all_eq_true.mp v p m)

end PlanePairs425
end
