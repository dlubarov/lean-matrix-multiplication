import Binary425Exact.FortyGrid

/-!
# Points touching exactly one marked vertex

The two bit sets in a state record the positions seen at least once
and exactly once. Enumerating the 2^12 subsets of vertices gives a
lower bound for the second count when two to five vertices are marked.
-/

set_option autoImplicit false
namespace FortySolo425
open Forty425 FortyCode425 FortyGrid425 FortyWeight425

def hits (j : Slot) (i : Index) := (row j).testBit i.val = true

theorem at_unit : ∀ (j k : Slot) (t : Fin 2), hits j (unit k t) ↔ j = k := by
  unfold hits
  decide +kernel

theorem at_edge : ∀ (j : Slot) (e : Edge), hits j (edge e) ↔ vertex e (colour j) = j := by
  unfold hits
  decide +kernel

theorem hits_vertex (e : Edge) (a : Axis) : hits (vertex e a) (edge e) := by
  rw [at_edge,coloured]

def alone (B : Finset Slot) (j : Slot) (i : Index) :=
  j ∈ B ∧ hits j i ∧ ∀ k ∈ B, hits k i → k = j

open Classical in
noncomputable def solo (B : Finset Slot) :=
  Finset.univ.filter fun i => ∃ j, alone B j i

theorem mem {B : Finset Slot} {i : Index} : i ∈ solo B ↔ ∃ j, alone B j i := by
  simp [solo]

abbrev State := ℕ × ℕ

def mark (p : State) (j : Slot) : State :=
  (p.1 ||| row j, (p.2 ||| row j) ^^^ (p.1 &&& row j))

def Records (B : Finset Slot) (p : State) :=
  ∀ i : Index, (p.1.testBit i.val = true ↔ ∃ j ∈ B, hits j i) ∧
    (p.2.testBit i.val = true ↔ i ∈ solo B)

theorem extend {B : Finset Slot} {p : State} {j : Slot} (r : Records B p) (n : j ∉ B) :
    Records (insert j B) (mark p j) := by
  intro i
  obtain ⟨u,v⟩ := r i
  simp only [mark,Nat.testBit_or,Nat.testBit_xor,Nat.testBit_and]
  constructor
  · simp [u,hits,or_comm]
  by_cases h : hits j i
  · have he : i ∈ solo (insert j B) ↔ ¬∃ k ∈ B, hits k i := by
      rw [mem]
      constructor
      · rintro ⟨k,_,_,z⟩ ⟨t,m,t'⟩
        exact n (((z t (by simp [m]) t').trans (z j (by simp) h).symm) ▸ m)
      intro no
      refine ⟨j,Finset.mem_insert_self _ _,h,?_⟩
      intro k m p
      exact (Finset.mem_insert.mp m).resolve_right fun q => no ⟨k,q,p⟩
    rw [he,← u]
    unfold hits at h
    rw [h]
    cases p.1.testBit i.val <;> cases p.2.testBit i.val <;> decide
  · have he : i ∈ solo (insert j B) ↔ i ∈ solo B := by
      simp only [mem,alone,Finset.mem_insert]
      grind
    rw [he,← v]
    have h' : (row j).testBit i.val = false := Bool.eq_false_iff.mpr h
    simp [h']

def bound (n : ℕ) (p : State) :=
  n < 2 || 5 < n || (if n = 2 then 10 ≤ weight p.2 else 8+n < weight p.2)

def check : List Slot → ℕ → State → Bool
  | [],n,p => bound n p
  | j::js,n,p => check js n p && check js (n+1) (mark p j)

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 4096 in
theorem checked : check (List.finRange 12) 0 (0,0) = true := by decide +kernel

theorem follow (B : Finset Slot) (l : List Slot) (nd : l.Nodup)
    (C : Finset Slot) (sub : C ⊆ B) (rest : ∀ j, j ∈ C ↔ j ∈ B ∧ j ∉ l)
    (p : State) (good : Records C p) (t : check l C.card p = true) :
    ∃ q, Records B q ∧ bound B.card q = true := by
  induction l generalizing C p with
  | nil =>
    have e : C = B := by ext j; simp [rest]
    subst C
    exact ⟨p,good,t⟩
  | cons j l ih =>
    rw [List.nodup_cons] at nd
    rw [check,Bool.and_eq_true] at t
    simp only [List.mem_cons,not_or] at rest
    by_cases m : j ∈ B
    · have n : j ∉ C := fun h => (rest j).mp h |>.2.1 rfl
      refine ih nd.2 (insert j C) (Finset.insert_subset m sub) ?_ (mark p j) (extend good n)
        (by rw [Finset.card_insert_of_notMem n]; exact t.2)
      intro i
      rw [Finset.mem_insert,rest]
      grind
    · refine ih nd.2 C sub ?_ p good t.1
      intro i
      rw [rest]
      grind

theorem count (B : Finset Slot) :
    B.card < 2 ∨ 5 < B.card ∨
      (if B.card = 2 then 10 ≤ (solo B).card else 8+B.card < (solo B).card) := by
  have t := follow B (List.finRange 12) (List.nodup_finRange _) ∅ (by simp) (by simp)
    (0,0) (by simp [Records,mem,alone]) checked
  obtain ⟨q,h,z⟩ := t
  have eq : weight q.2 = (solo B).card := by
    rw [weight,wt_sum,← Finset.card_filter]
    congr 1
    ext i
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,(h i).2]
  unfold bound at z
  by_cases e : B.card = 2 <;> simpa [e,eq,or_assoc] using z

end FortySolo425
