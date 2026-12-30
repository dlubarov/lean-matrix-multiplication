import Binary425Exact.LinePlans

/-!
# Omitting two, three or four of the 34 positions

A triple is charged automatically. A vertex position is charged
whenever three recovery plans remain available. After minimizing the first pair, only five
masks need tests beyond this count.
-/

set_option autoImplicit false
namespace LineEnum425
open Forty425 LinePlans425

def residual : List ℕ := [0x24001]
def blocked : List ℕ := [0x69,0x99,0xa5,0x804009]

def bits : List Index → ℕ
  | [] => 0
  | i::l => 2^i.val ||| bits l

def test (d : List Index) : Bool :=
  let x := bits d
  d.length < 2 || 2 ≤ (d.filter (gain x)).length || residual.contains x || blocked.contains x

def visit : List Index → ℕ → List Index → Bool
  | [],_,d | _,0,d => test d
  | i::l,r+1,d => visit l r (i::d) && visit l (r+1) d

open FortyTypes425 FortyPerm425

/-- Put the edges first, breaking ties by the original position. -/
def key (i : Index) := if kind i = 3 then i.val else 40 + i.val
def score (i j : Index) := 100 * key i + key j

/-- Candidate first pairs, after minimizing over all witnesses. -/
def seeds : List (Index × Index) := [(17,0),(17,1),(17,4),(17,14),(17,15),(17,16),(17,24),(17,30),(0,1),(0,2),(0,3),(0,14),(0,15),(0,16),(0,18),(0,22),(0,23),(14,15),(14,16),(14,18),(14,22),(14,23),(16,18),(16,24),(16,27)]

def moves : List Word := [[5,4],[1],[3],[1,6],[6],[5],[1,5,6]]

def tail (j : Index) := positions.filter fun i => key j < key i

def better (i j : Index) (w : Word) :=
  decide (score (run w i) (run w j) < score i j) ||
  decide (score (run w j) (run w i) < score i j)

theorem preserves : moves.all (fun w => (List.finRange 40).all (fun i =>
    (0x3f00 : ℕ).testBit (run w i).val == (0x3f00 : ℕ).testBit i.val)) = true := by decide +kernel

set_option maxHeartbeats 60000000 in
theorem normalize : ∀ i j : Index, i ∈ allowed → j ∈ allowed → key i < key j →
    kind j ≠ 3 → (i,j) ∈ seeds ∨ moves.any (better i j) = true := by
  decide +kernel

end LineEnum425
