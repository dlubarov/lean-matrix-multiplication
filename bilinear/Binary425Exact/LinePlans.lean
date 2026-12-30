import Binary425Exact.FortyZero

/-!
# Recovering a missing vertex position in the 34-point case

A plan (h,s,b,c) uses h, s and either b or c. Adding their defects
recovers the projected vertex. In the block of interest the last column
of that sum is zero or the input direction of h. The first plan just
uses the other point at the same vertex, repeated three times.
-/

set_option autoImplicit false
namespace LinePlans425
open Projection425 Forty425 FortyCode425 FortyTypes425 FortyGrid425 FortySolo425

def positions : List Index := [0,1,2,3,4,5,6,7,14,15,16,18,22,23,24,27,30,31,32,36,38,39,17,19,20,21,25,26,28,29,33,34,35,37]
def allowed := positions.toFinset

theorem available : ∀ i : Index, i ∈ allowed ↔ (0x3f00 : ℕ).testBit i.val = false := by
  decide +kernel

theorem counts : allowed.card = 34 ∧ (allowed.filter (fun i => kind i = 3)).card = 12 ∧
    positions.Nodup := by decide +kernel

abbrev Plan := Index × Index × Index × Index
def plans : Index → List Plan := ![
  [(14,14,14,14),(17,3,16,18),(25,5,24,27),(33,7,32,36)],
  [(15,15,15,15),(19,2,16,18),(28,4,24,27),(37,6,32,36)],
  [(22,22,22,22),(19,1,16,18),(26,7,24,27),(34,5,32,36)],
  [(23,23,23,23),(17,0,16,18),(29,6,24,27),(35,4,32,36)],
  [(30,30,30,30),(20,7,16,18),(28,1,24,27),(35,3,32,36)],
  [(31,31,31,31),(21,6,16,18),(25,0,24,27),(34,2,32,36)],
  [(38,38,38,38),(21,5,16,18),(29,3,24,27),(37,1,32,36)],
  [(39,39,39,39),(20,4,16,18),(26,2,24,27),(33,0,32,36)],
  [],
  [],
  [],
  [],
  [],
  [],
  [(0,0,0,0),(17,18,3,23),(25,27,5,31),(33,36,7,39)],
  [(1,1,1,1),(19,16,2,22),(28,24,4,30),(37,32,6,38)],
  [(18,18,18,18),(17,23,0,14),(19,15,2,22),(20,39,4,30),(21,31,6,38)],
  [],
  [(16,16,16,16),(17,14,3,23),(19,22,1,15),(20,30,7,39),(21,38,5,31)],
  [],
  [],
  [],
  [(2,2,2,2),(19,18,1,15),(26,27,7,39),(34,36,5,31)],
  [(3,3,3,3),(17,16,0,14),(29,24,6,38),(35,32,4,30)],
  [(27,27,27,27),(25,31,0,14),(26,39,2,22),(28,15,4,30),(29,23,6,38)],
  [],
  [],
  [(24,24,24,24),(25,14,5,31),(26,22,7,39),(28,30,1,15),(29,38,3,23)],
  [],
  [],
  [(4,4,4,4),(20,18,7,39),(28,27,1,15),(35,36,3,23)],
  [(5,5,5,5),(21,16,6,38),(25,24,0,14),(34,32,2,22)],
  [(36,36,36,36),(33,39,0,14),(34,31,2,22),(35,23,4,30),(37,15,6,38)],
  [],
  [],
  [],
  [(32,32,32,32),(33,14,7,39),(34,22,5,31),(35,30,3,23),(37,38,1,15)],
  [],
  [(6,6,6,6),(21,18,5,31),(29,27,3,23),(37,36,1,15)],
  [(7,7,7,7),(20,16,4,30),(26,24,2,22),(33,32,0,14)]]

def axisOf (i : Index) : Axis := ![0,1,2,0] (kind i)

theorem slot_ok : ∀ i : Index, kind i ≠ 3 →
    colour (slot i) ≠ axisOf i ∧ hits (slot i) i ∧ input i (axisOf i) = 0 := by
  unfold hits
  decide +kernel

theorem square : ∀ i : Index, kind i ≠ 3 → (point i).2 = FortyGrid425.sq (slot i) := by
  decide +kernel

def works (i h s b : Index) :=
  (point h).2 + (point s).2 + (point b).2 = (point i).2 ∧
  (input s (axisOf i) = 0 ∨ input s (axisOf i) = input h (axisOf i)) ∧
  (input b (axisOf i) = 0 ∨ input b (axisOf i) = input h (axisOf i))

def valid (i : Index) (p : Plan) :=
  hits (slot i) p.1 ∧ works i p.1 p.2.1 p.2.2.1 ∧ works i p.1 p.2.1 p.2.2.2

set_option maxHeartbeats 120000000 in
set_option maxRecDepth 4096 in
theorem verified : ∀ i : Index, ((plans i).map Prod.fst).Nodup ∧ ∀ p ∈ plans i, valid i p := by
  unfold valid works hits
  decide +kernel

def openPlan (x : ℕ) (p : Plan) : Bool :=
  !x.testBit p.1.val && !x.testBit p.2.1.val &&
    (!x.testBit p.2.2.1.val || !x.testBit p.2.2.2.val)

def gain (x : ℕ) (i : Index) : Bool :=
  kind i == 3 || 3 ≤ ((plans i).filter (openPlan x)).length

end LinePlans425
