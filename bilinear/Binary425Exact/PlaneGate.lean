import Binary425Exact.PlaneMasks

/-!
# Forcing an additional rectangle by a separating functional

Choose a nonzero functional vanishing on the prefix. It must be
invertible on some further rectangle. There every other functional
vanishing on the prefix either agrees with it or vanishes entirely.
Check these conditions at all plane pairs with the same four masks.
-/

set_option autoImplicit false
noncomputable section
namespace PlanePairs425
open Module Projection425 Rectangles425

def indices (x : ℕ) := (List.range 20).filter fun j => x.testBit j

def exclude (a b : Mask) := touch b &&& touch (diff a b)

theorem excluded_bit {a b : Mask} {i : ℕ}
    (h : read i b = 0 ∨ read i b = read i a) : (exclude a b).testBit i = false := by
  rw [exclude,Nat.testBit_and]
  rcases h with z|e
  · rw [(zero_touch _ _).mpr z,Bool.false_and]
  rw [(zero_touch i (diff a b)).mpr (by rw [read_diff,e,ZModModule.add_self]),Bool.and_false]

def rejects (a : Mask) : List ℕ → ℕ
  | [] => 0
  | b::l => exclude a (masks (indices b)) ||| rejects a l

def locations : List Code → ℕ
  | [] => 0
  | p::l => 2^(location p) ||| locations l

theorem listed {xs : List Code} (h : ∀ q ∈ xs, Legal q) {p : Code} (u : Legal p)
    (m : (locations xs).testBit (location p) = true) : p ∈ xs := by
  induction xs with
  | nil => simp [locations] at m
  | cons a l ih =>
    rw [locations,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_two_pow,decide_eq_true_eq] at m
    rcases m with m|m
    · exact List.mem_cons.mpr (.inl (location_inj u (h a List.mem_cons_self) m.symm))
    exact List.mem_cons.mpr (.inr (ih (fun q e => h q (List.mem_cons_of_mem _ e)) m))

structure Hint where
  main : ℕ
  position : ℕ
  others : List ℕ

def viable (k : Hint) :=
  let a := masks (indices k.main)
  let d := determinant a
  d ^^^ (d &&& rejects a k.others)

def allowed (p : Code) : Bool := validSide 16 p.1 && validSide 32 p.2

def checkCore (k : Hint) (xs : List Code) :=
  form (indices k.main) (matrix (2^k.position)) == 1 &&
  xs.all allowed && (viable k &&& locations xs) == viable k

def checkHint (s : List Code) (k : Hint) (xs : List Code) :=
  clears s (indices k.main) && k.others.all (fun b => clears s (indices b)) &&
  checkCore k xs

namespace Extra
variable {s : List Code} (v : Extra s)

theorem passes (i : Fin 4) (a : Mask)
    (d : read (location (v.p i)) a = values (decode (v.p i)) (v.φ i).val)
    {l : List ℕ} (m : ∀ b ∈ l, form (indices b) ∈ v.core) :
    (rejects a l).testBit (location (v.p i)) = false := by
  induction l with
  | nil => simp [rejects]
  | cons b l ih =>
    have z := v.restriction _ (m b List.mem_cons_self) i
    rw [rejects,Nat.testBit_or,ih (fun q e => m q (List.mem_cons_of_mem _ e)),Bool.or_false]
    apply excluded_bit
    rw [read_masks (v.legal i),d,zero_values]
    exact z

theorem hit_core {k : Hint} {xs : List Code}
    (main : form (indices k.main) ∈ v.core)
    (mem : ∀ b ∈ k.others, form (indices b) ∈ v.core)
    (test : checkCore k xs = true) : ∃ i, v.p i ∈ xs := by
  simp only [checkCore,Bool.and_eq_true,List.all_eq_true,beq_iff_eq] at test
  obtain ⟨⟨nz,legal⟩,eq⟩ := test
  have ne : form (indices k.main) ≠ 0 := by
    intro e
    simp [e] at nz
  obtain ⟨i,e⟩ := v.detected _ main ne
  have g := (read_masks (v.legal i) _).trans e
  have m := v.passes i _ g mem
  have det : (determinant (masks (indices k.main))).testBit (location (v.p i)) = true :=
    (det_bit ..).mpr (by rw [g]; exact v.own i)
  have a : (viable k).testBit (location (v.p i)) = true := by
    simp only [viable,Nat.testBit_xor,Nat.testBit_and,det,m]
    rfl
  have loc := congrArg (fun x => x.testBit (location (v.p i))) eq
  refine ⟨i,listed ?_ (v.legal i) ?_⟩
  · intro p u
    have q := legal p u
    rwa [allowed,Bool.and_eq_true,← valid_iff,← valid_iff] at q
  simpa only [Nat.testBit_and,a,Bool.true_and] using loc

theorem hit (hi : 16 ≤ rank s) {k : Hint} {xs : List Code}
    (test : checkHint s k xs = true) : ∃ i, v.p i ∈ xs := by
  simp only [checkHint,Bool.and_eq_true,List.all_eq_true] at test
  refine v.hit_core ?_ ?_ test.2
  all_goals
    have h : ∀ p ∈ s, Legal p := by
      obtain ⟨t,w,mem⟩ := v.possible
      exact legal_of_possible ⟨t,w,fun p a => mem p (List.mem_append_left _ a)⟩
  · exact v.mem_core hi (clears_sound h test.1.1)
  exact fun b mb => v.mem_core hi (clears_sound h (test.1.2 b mb))

end Extra

structure FullTest where
  extra : List ℕ
  basis : ℕ
  hint : Hint

def quick (s : List Code) (c : FullTest) :=
  s.length ≤ 4 && basisCheck s c.extra c.basis && checkHint s c.hint []

theorem quick_sound {s : List Code} {c : FullTest} (h : quick s c = true) :
    ¬ Possible s := by
  intro p
  simp only [quick,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨v⟩ := extra p h.1.1
  obtain ⟨i,m⟩ := v.hit (basis_bound (legal_of_possible p) h.1.2) h.2
  exact List.not_mem_nil m

end PlanePairs425
end
