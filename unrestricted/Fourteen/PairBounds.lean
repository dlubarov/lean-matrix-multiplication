module
public import Fourteen.Homogeneous
public import Fourteen.Generators
@[expose] public section
namespace Fourteen.Matrix
open Search Submodule
variable {b c : List Nat} {n : Nat} {x y : Nat} {f : Input → Input}

/-- A change of basis transfers any lower bound on the simultaneous zeros. -/
theorem Hard.pull (hc : Hard c n) (m : Move f)
    (inside : ∀ z, (∀ j ∈ c, mask j z = 0) → ∀ i ∈ b, mask i (f z) = 0) : Hard b n := by
  apply hard_of_param (f ∘ zeroCut c)
  · intro z
    apply inside
    exact fun i e => congrFun (vanishes e) z
  · have map (U : Reg Input) (e : U.map (restrictW f) = U) :
        U.map (restrictW (f ∘ zeroCut c)) = U.map (restrictW (zeroCut c)) := by
      change U.map ((restrictW (zeroCut c)).comp (restrictW f)) = _
      rw [map_comp,e]
    rw [map _ (m.eq m.base),map _ m.target]
    exact hc

theorem identity_move : Move id :=
  ⟨fun _ => rfl,fun _ e => e,fun i => mem_sup_right (subset_span ⟨i,rfl⟩)⟩

theorem pair_step (hx : x < 4096) (hy : y < 4096) (k : Nat)
    (hard : Hard [(step k x y).1,(step k x y).2] n) : Hard [x,y] n := by
  by_cases a : k=6
  · apply hard.pull identity_move
    intro z h
    simpa [step,a,and_comm] using h
  by_cases b : k=7
  · apply hard.pull identity_move
    intro z h
    simp [step,b,mask_xor] at h
    simpa [h.1] using h.2
  let i : Fin 6 := ⟨min k 5,by omega⟩
  have move (z) : moveMask k z = moveMask i z := by
    by_cases v : k ≤ 5
    · simp [i,Nat.min_eq_left v]
    · have g : min k 5 = 5 := by omega
      simp only [i,g,moveMask]
      split_ifs <;> first | rfl | simp_all
  apply hard.pull (move_act i)
  intro z h
  have p : mask x (act i z) = mask (moveMask i x) z := congrFun (act_mask i hx) _
  have q : mask y (act i z) = mask (moveMask i y) z := congrFun (act_mask i hy) _
  simpa [step,a,b,move,p,q] using h

/-- Exactly the independent, rejected two-cut representatives. -/
def RepBounds (h : Tables) (test : Nat → Prop) (budget : Nat) : Prop :=
  ∀ i, i < h.two.reps.size → i ≠ 0 →
    let r := h.two.reps[i]!
    test (h.second r[0]! r[1]!) → Hard [r[0]!,r[1]!] budget

theorem pair_follow {h : Tables} {p : Array Nat} (path : routed h.two.reps p)
    (price : allPairs h p) {test : Nat → Prop} {budget : Nat} (rep : RepBounds h test budget) (hx : x < 4096) (hy : y < 4096)
    (nx : x ≠ 0) (ny : y ≠ 0) (ne : x ≠ y) (fail : test (h.second x y)) :
    Hard [x,y] budget := by
  generalize eq : p[idx x y]! = n
  induction n using Nat.strong_induction_on generalizing x y with
  | ind n ih =>
    have e := List.all_eq_true.mp (List.all_eq_true.mp path x (List.mem_range.mpr hx))
      y (List.mem_range.mpr hy)
    have z := List.all_eq_true.mp (List.all_eq_true.mp price x (List.mem_range.mpr hx))
      y (List.mem_range.mpr hy)
    simp only [routeOK,eq] at e
    simp [pairRoute,nx,ny,ne,eq] at z
    by_cases small : n < 128
    · simp only [small,↓reduceIte] at z
      simp [small,z] at e
      obtain ⟨⟨hi,a⟩,b⟩ := e
      have q := rep n hi z
      dsimp only at q
      rw [a,b] at q
      exact q fail
    · have nz : n ≠ 0 := by omega
      simp [small,nz] at e
      simp only [small,↓reduceIte] at z
      obtain ⟨⟨⟨rx,ry⟩,_⟩,lt⟩ := e
      obtain ⟨⟨⟨a,b⟩,d⟩,t⟩ := z
      exact pair_step hx hy (n%128) (ih _ lt rx ry a b d (by rwa [t]) rfl)
end Fourteen.Matrix
