import Binary425Exact.PlaneTest

/-!
# Branching on the possible further rectangles

Each row gives a selection and a list of candidate rectangles with
their continuations. Small continuation numbers refer to rows, and
the others encode row or column obstructions. A depth limit makes
the check total even for tables with cycles.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace PlanePairs425
open Projection425 Rectangles425

structure Step where
  choice : ℕ
  next : List (Code × ℕ)

def walk (l : List ℕ) (c : ℕ) (a : List Step) : ℕ → List Code → ℕ → Bool
  | 0,_,_ => false
  | n+1,t,w =>
    if h : w < a.length then
      let k := a[w]
      selectCheck l c k.choice (k.next.map Prod.fst) &&
        k.next.all fun e => walk l c a n (e.1 :: t) e.2
    else wide t w

theorem walk_sound {s : List Code} {v : Extra s} {l : List ℕ} {c : ℕ}
    (u : Supports v l c) {a : List Step} {n : ℕ} {t : List Code} {w : ℕ}
    (h : walk l c a n t w = true) (r : ∀ p ∈ t, p ∈ s ++ List.ofFn v.p) : False := by
  induction n generalizing t w with
  | zero => simp [walk] at h
  | succ n ih =>
    rw [walk] at h
    split at h
    · dsimp only at h
      rw [Bool.and_eq_true,List.all_eq_true] at h
      obtain ⟨i,m⟩ := u.hit h.1
      obtain ⟨⟨x,y⟩,f,e⟩ := List.mem_map.mp m
      change x = v.p i at e
      subst x
      apply ih (h.2 _ f)
      intro q mem
      rcases List.mem_cons.mp mem with rfl|mem
      · exact List.mem_append_right _ (List.mem_ofFn.mpr ⟨i,rfl⟩)
      exact r _ mem
    obtain ⟨g,b,d⟩ := v.possible
    exact wide_sound h ⟨g,b,fun p m => d _ (r p m)⟩

def branchCheck (s : List Code) (k : PatternTest) (branches : List (ℕ × List Step)) :=
  setup s k && (List.range 32).all fun c =>
    if field 25 k.schedule c == 0 then
      branches.any fun e => e.1 == c && walk k.forms c e.2 5 s 0
    else direct k c

theorem branchCheck_sound {s : List Code} {k : PatternTest} {branches : List (ℕ × List Step)}
    (h : branchCheck s k branches = true) : ¬ Possible s := by
  intro p
  rw [branchCheck,Bool.and_eq_true,List.all_eq_true] at h
  obtain ⟨v,c,r,t⟩ := setup_sound h.1 p
  have z := h.2 c (List.mem_range.mpr r)
  split at z
  · simp only [List.any_eq_true,Bool.and_eq_true,beq_iff_eq] at z
    obtain ⟨⟨d,a⟩,_,e,g⟩ := z
    change d = c at e
    subst d
    exact walk_sound t g (fun _ m => List.mem_append_left _ m)
  exact direct_sound t z

end PlanePairs425
end
