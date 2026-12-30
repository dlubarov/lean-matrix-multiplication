import Binary425Exact.FortyPerm

/-!
# Four representatives for the fifth-column search

For each deleted set give a word of length at most four, in the order
of the catalogs of singles, sums and unions. A word is read from left
to right. We check all forty positions, independently of how the words
were found.
-/

set_option autoImplicit false
namespace FortyOrbit425
open Forty425 FortyPerm425 FortyPlane425 FortyReduction425 FortyTransport425
open FortyWeight425 (weight)

def representatives : ℕ → List ℕ
  | 0 => [0]
  | 1 => [0x3f00,0x70921818]
  | 2 => [0x202027f01]
  | _ => []

def singlePaths : List Word := [
  [6,7], [6,7,0], [6,7,2], [6,7,2,0], [], [0],
  [2], [2,0], [7], [7,0], [7,2], [7,2,0]]

def sumPaths : List Word := [
  [3,7,0], [3,7], [7,3,0], [7,3], [3,2,0], [3,2],
  [3,0], [3], [7,4,1], [3,7,5], [7,6], [1,7,3],
  [4,1], [0,4,1], [6], [3,5], [7,0], [7],
  [7,2,0], [7,2], [0], [], [2,0], [2],
  [7,1], [7,5], [7,2,1], [1,7,2], [1], [5],
  [2,1], [2,5], [6,3,7,0], [6,7,4,1], [6,7,0], [6,7,1],
  [6,3,7], [6,3,7,5], [6,7], [6,7,5], [6,7,3,0], [6,7,6],
  [6,7,2,0], [6,7,2,1], [6,7,3], [6,1,7,3], [6,7,2], [6,1,7,2]]

def unionPaths : List Word := [
  [], [0], [2], [2,0], [7], [7,0],
  [7,2], [7,2,0], [1], [1,0], [2,1], [2,1,0],
  [7,1], [1,7], [7,2,1], [1,7,2], [3], [3,0],
  [3,2], [3,2,0], [7,3], [7,3,0], [3,7], [3,7,0],
  [3,1], [3,1,0], [3,2,1], [4,1,0], [7,3,1], [1,7,3],
  [3,7,1], [3,1,7], [6], [6,1], [6,3], [6,3,1],
  [6,0], [0,6], [6,3,0], [0,6,3], [6,2], [6,2,1],
  [2,6], [2,6,1], [6,2,0], [0,6,2], [2,6,0], [2,0,6]]

def paths : ℕ → List Word
  | 0 => [[]]
  | 1 => singlePaths ++ sumPaths
  | 2 => unionPaths
  | _ => []

def equivalent (x y : ℕ) (w : Word) :=
  (List.finRange 40).all fun i => x.testBit i.val == y.testBit (run w i).val

def check (ys : List ℕ) : List ℕ → List Word → Bool
  | [], [] => true
  | x::xs, w::ws => (ys.any fun y => equivalent x y w) && check ys xs ws
  | _, _ => false

set_option maxHeartbeats 40000000 in
theorem checked : ∀ k : Fin 3,
    check (representatives k.val) (catalog k.val) (paths k.val) = true := by decide +kernel

theorem support : weight 0 = 0 ∧ weight 0x3f00 = 6 ∧
    weight 0x70921818 = 10 ∧ weight 0x202027f01 = 11 := by decide +kernel

theorem sound {xs ws ys} (h : check ys xs ws = true) {x : ℕ} (m : x ∈ xs) :
    ∃ y ∈ ys, ∃ w, equivalent x y w = true := by
  induction xs generalizing ws with
  | nil => contradiction
  | cons z zs ih =>
    cases ws with
    | nil => simp [check] at h
    | cons w ws =>
      rw [check,Bool.and_eq_true,List.any_eq_true] at h
      rcases List.mem_cons.mp m with rfl|t
      · obtain ⟨y,e,s⟩ := h.1
        exact ⟨y,e,w,s⟩
      exact ih h.2 t

theorem covered {k x : ℕ} (m : x ∈ catalog k) :
    ∃ y ∈ representatives k, ∃ w, equivalent x y w = true := by
  by_cases h : k < 3
  · exact sound (checked ⟨k,h⟩) m
  obtain ⟨j,rfl⟩ : ∃ j, k = j+3 := ⟨k-3,by omega⟩
  simp [catalog] at m

open Projection425

theorem move {k x n : ℕ} {W : Space} {b : Fin n → Whole} {f : Fin n → Index}
    (h : Witness k x n W b f) (w : Word) {y : ℕ} (a : avoids (run w ∘ f) y) :
    ∃ W' b', Witness k y n W' b' (run w ∘ f) := by
  induction w generalizing W b f x with
  | nil =>
    refine ⟨W,b,?_⟩
    change Witness k y n W b f
    exact { h with allowed := a }
  | cons s w ih =>
    have inj : Function.Injective (perm s) := Function.Involutive.injective (involution s)
    have e := (change s).move inj (acts s) h (y:=0) (fun i => by simp)
    exact ih e a

theorem transport {k x y : ℕ} {w : Word} (e : equivalent x y w = true)
    (h : Extension k x) : Extension k y := by
  obtain ⟨n,W,b,f,v⟩ := h
  have a : avoids (run w ∘ f) y := by
    intro i
    have u := List.all_eq_true.mp e (f i) (List.mem_finRange _)
    exact (beq_iff_eq.mp u).symm.trans (v.allowed i)
  obtain ⟨W',b',s⟩ := move v w a
  exact ⟨n,W',b',_,s⟩

def Excluded := ∀ k, ∀ y ∈ representatives k, ¬ Extension k y

theorem exclude (h : Excluded) : FortyReduction425.Excluded := by
  intro k x p v
  obtain ⟨y,m,w,e⟩ := covered p
  exact h k y m (transport e v)

theorem included {k y : ℕ} (p : y ∈ representatives k) : y ∈ catalog k := by
  have t : ∀ j : Fin 3, (representatives j.val).all (catalog j.val).contains = true := by
    decide +kernel
  by_cases h : k < 3
  · exact List.contains_iff_mem.mp (List.all_eq_true.mp (t ⟨k,h⟩) y p)
  obtain ⟨j,rfl⟩ : ∃ j, k = j+3 := ⟨k-3,by omega⟩
  simp [representatives] at p

theorem iff_catalog : Excluded ↔ FortyReduction425.Excluded :=
  ⟨exclude,fun h k y p => h k y (included p)⟩

/-- The remaining finite hypothesis for all twenty-five systems. -/
def Remaining (tie : Truth425.Case → CutHistory425.Tie) := Excluded ∧ FinalSearch425.Ordinary tie

theorem sufficient {tie : Truth425.Case → CutHistory425.Tie} (h : Remaining tie) :
    FinalSearch425.Excluded tie := ⟨FortyReduction425.exclude (exclude h.1),h.2⟩

theorem rank_eq_33_iff (eight : NoEight) (seven : NoSmallThirteen) (six : NoDirectFourteen)
    (tie : Truth425.Case → CutHistory425.Tie) :
    Binary425Exact.rank F = 33 ↔ Remaining tie :=
  ⟨fun h => ⟨iff_catalog.mpr (FortyReduction425.necessary h),(FinalSearch425.necessary tie h).2⟩,
   fun h => (FinalSearch425.rank_eq_33_iff eight seven six tie).mpr (sufficient h)⟩

theorem exact_ranks (eight : NoEight) (seven : NoSmallThirteen) (six : NoDirectFourteen)
    (tie : Truth425.Case → CutHistory425.Tie) (search : Remaining tie) :
    Binary425Exact.rank F = 33 ∧ Binary425Exact.rank ℤ = 33 :=
  FinalSearch425.exact_ranks eight seven six tie (sufficient search)

end FortyOrbit425
