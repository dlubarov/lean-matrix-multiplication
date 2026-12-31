import Binary425Exact.PlaneLimit

/-!
# Checking the compatibility graph

The vertices are candidate fifth rectangles. For every pair omitted
from the graph, check an obstruction. Four further rectangles in a
completion must give a four-clique. Orient edges by the vertex order
so that each clique only needs to be examined once.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace PlanePairs425
open Projection425 Rectangles425

variable {t : Index → Code} {s : List Code} {m : ℕ} {p q : Code}

/-- Short witnesses certify a full row or column. For a dimension
obstruction the low four bits select two of the marked rectangles.
The next twenty select auxiliary matrix units. The remaining bits
provide the coefficients used by `generate`. -/
def conflict (s : List Code) (m : ℕ) (p q : Code) (w : ℕ) :=
  if w < 2^80 then wide (p :: q :: s) w else
  let a := s[field 2 w 0]?.getD p
  let b := s[field 2 w 1]?.getD p
  let xs := [p,q,a,b]
  let extra := (indices (w >>> 4)).map fun j => 2^j
  s.contains a && s.contains b && decide xs.Nodup &&
    m + extra.length < 20 && generate 24 xs extra (w >>> 24)

theorem conflict_sound {w : ℕ} (h : Fits t m s) (a : p ∈ Set.range t) (b : q ∈ Set.range t)
    (c : conflict s m p q w = true) : False := by
  rw [conflict] at c
  split at c
  · exact wide_sound c ((h.cons b).cons a).possible
  simp only [Bool.and_eq_true,decide_eq_true_eq,List.contains_iff_mem] at c
  obtain ⟨⟨⟨⟨u,v⟩,d⟩,l⟩,g⟩ := c
  have mem : ∀ r ∈ [p,q,s[field 2 w 0]?.getD p,s[field 2 w 1]?.getD p], r ∈ Set.range t := by
    intro r f
    simp only [List.mem_cons,List.not_mem_nil,or_false] at f
    rcases f with rfl|rfl|rfl|rfl
    · exact a
    · exact b
    · exact h.mem _ u
    exact h.mem _ v
  have low := span_bound (fun _ e => in_legal h.good (mem _ e)) g
  have hi := h.bound _ rfl d mem
  omega

structure Vertex where
  code : Code
  near : List Code
  gaps : List ℕ

def scan (s : List Code) (m : ℕ) (v : Vertex) : List Vertex → List ℕ → Bool
  | [],ws => ws.isEmpty
  | y::ys,ws =>
    if v.near.contains y.code then scan s m v ys ws else
    match ws with
    | [] => false
    | w::rest => conflict s m v.code y.code w && scan s m v ys rest

def graph (s : List Code) (m : ℕ) : List Vertex → Bool
  | [] => true
  | v::vs => scan s m v vs v.gaps && graph s m vs

theorem scan_sound {v : Vertex} {vs : List Vertex} {ws : List ℕ}
    (h : Fits t m s) (a : v.code ∈ Set.range t) (c : scan s m v vs ws = true)
    {y : Vertex} (u : y ∈ vs) (b : y.code ∈ Set.range t) : v.near.contains y.code = true := by
  induction vs generalizing ws with
  | nil => simp at u
  | cons z zs ih =>
    rw [scan.eq_def] at c
    dsimp only at c
    split at c
    · rename_i r
      rcases List.mem_cons.mp u with rfl|u
      · exact r
      exact ih c u
    cases ws with
    | nil => contradiction
    | cons w ws =>
      rw [Bool.and_eq_true] at c
      rcases List.mem_cons.mp u with rfl|u
      · exact (conflict_sound h a b c.1).elim
      exact ih c.2 u

def cliques (keep : Code → Bool) (n : ℕ) (vs : List Vertex) : List (List Code) :=
  match n,vs with
  | 0,_ => [[]]
  | _+1,[] => []
  | k+1,v::l =>
    let skipped := cliques keep (k+1) l
    if keep v.code then
      let rest := cliques (fun q => keep q && v.near.contains q) k l
      rest.map (v.code :: ·) ++ skipped
    else skipped
termination_by structural vs

theorem cliques_cover {vs : List Vertex} {keep : Code → Bool} {n : ℕ}
    (h : Fits t m s) (c : graph s m vs = true)
    (ok : ∀ v ∈ vs, v.code ∈ Set.range t → keep v.code = true)
    (count : n ≤ (hits t (vs.map Vertex.code)).length) :
    ∃ l ∈ cliques keep n vs, ∀ x ∈ l, x ∈ Set.range t := by
  classical
  induction vs generalizing n keep with
  | nil =>
    simp [hits] at count
    subst n
    exact ⟨[],by simp [cliques],by simp⟩
  | cons v vs ih =>
    cases n with
    | zero => exact ⟨[],by simp [cliques],by simp⟩
    | succ k =>
      rw [graph,Bool.and_eq_true] at c
      have r := fun y e => ok y (List.mem_cons_of_mem _ e)
      by_cases a : v.code ∈ Set.range t
      · have cnt : k ≤ (hits t (vs.map Vertex.code)).length := by
          simpa only [hits,List.map_cons,List.filter_cons,decide_eq_true_eq,a,↓reduceIte,List.length_cons,Nat.succ_le_succ_iff] using count
        have f : ∀ y ∈ vs, y.code ∈ Set.range t →
            (keep y.code && v.near.contains y.code) = true :=
          fun y e b => by rw [Bool.and_eq_true]; exact ⟨r y e b,scan_sound h a c.1 e b⟩
        obtain ⟨l,b,g⟩ := ih (keep := fun q => keep q && v.near.contains q) c.2 f cnt
        refine ⟨v.code :: l,?_,?_⟩
        · rw [cliques,ite_eq_left (ok v List.mem_cons_self a)]
          exact List.mem_append_left _ (List.mem_map.mpr ⟨_,b,rfl⟩)
        intro x e
        rcases List.mem_cons.mp e with rfl|e
        · exact a
        exact g _ e
      have cnt : k+1 ≤ (hits t (vs.map Vertex.code)).length := by
        simpa only [hits,List.map_cons,List.filter_cons,decide_eq_true_eq,a,↓reduceIte] using count
      obtain ⟨l,b,g⟩ := ih c.2 r cnt
      refine ⟨l,?_,g⟩
      rw [cliques]
      split
      · exact List.mem_append_right _ b
      exact b

def closeAll (s : List Code) : List (List Code) → List ℕ → Bool
  | [],ws => ws.isEmpty
  | _::_,[] => false
  | l::ls,w::ws => wide (l ++ s) w && closeAll s ls ws

theorem closeAll_sound {ls : List (List Code)} {ws : List ℕ}
    (h : Fits t m s) (c : closeAll s ls ws = true)
    {l : List Code} (b : l ∈ ls) (u : ∀ p ∈ l, p ∈ Set.range t) : False := by
  induction ls generalizing ws with
  | nil => simp at b
  | cons a ls ih =>
    cases ws with
    | nil => contradiction
    | cons w ws =>
      rw [closeAll,Bool.and_eq_true] at c
      rcases List.mem_cons.mp b with rfl|b
      · refine wide_sound c.1 ⟨t,h.good,?_⟩
        intro p f
        exact (List.mem_append.mp f).elim (u p) (h.mem p)
      exact ih c.2 b

end PlanePairs425
end
