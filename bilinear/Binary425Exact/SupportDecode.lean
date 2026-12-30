import Binary425Exact.SupportAction
import Binary425Exact.SupportBits

/-!
# Compact input to the support checker

The numerical data in the final two systems are lists of indices.
Each byte stores one index plus one, starting at the low end. A pair
records the entries of a full linear form, starting with an output
entry, and its support after the current deletion. The checker recovers
the unabridged mask of the form from the verified entry table.

Only the decoded lists are used. The proof checks the output value,
the equality of masks after deletion and coverage of all nonempty sums.
In particular, it needs no assumptions about the source of the data.
-/

set_option autoImplicit false
namespace SupportDecode425
open Projection425 SupportTree425 SupportRank425 SupportData425 SupportMixed425
open Truth425 (Case)
open Catalog425 (Pair)
open Products425 (products)

abbrev PairCode := ℕ × ℕ

def bytes : ℕ → ℕ → List ℕ
  | 0,_ => []
  | n+1,x => if x == 0 then [] else (x % 256 - 1) :: bytes n (x >>> 8)

def entries (x : ℕ) : Row :=
  (bytes 80 x).map fun j => ⟨j % 80, Nat.mod_lt _ (by decide)⟩

def cuts (T : Table) (rows : List ℕ) : List Mix :=
  rows.map fun x => let l := entries x; (l,SupportData425.combine T l)

def blocks (T : Table) (pairs : List PairCode) : List Block :=
  pairs.map fun p =>
    let l := entries p.1
    (l,SupportData425.combine T l,p.1 % 256 - 61)

def indices (kids : List ℕ) (pairs : List PairCode) :=
  (kids ++ pairs.map Prod.snd).map (bytes 128)

def testRows (T : Table) (rows : List ℕ) :=
  rows.length == 13 && (cuts T rows).all (isMix T)

def testBlocks (T : Table) (pairs : List PairCode) :=
  (blocks T pairs).all (isBlock T)

def testMasks (T : Table) (x : ℕ) (pairs : List PairCode) (kids sub : List ℕ) :=
  (indices sub pairs).map SupportBits425.mask ==
    (supports (blocks T pairs) kids).map (SupportTree425.erase x)

def testSums (T : Table) (rows : List ℕ) (pairs : List PairCode) (sub : List ℕ) :=
  let l := (cuts T rows).map Prod.snd
  (SupportBits425.combine l (indices sub pairs) ||| 1) == SupportBits425.ones l

theorem step {z : Case} {P : List Pair} {T : Table}
    (e : products z = P) (table : correct P T) (x : ℕ)
    (rows : List ℕ) (pairs : List PairCode) (kids sub : List ℕ)
    (child : ∀ y ∈ kids, Forced z P y)
    (r : testRows T rows = true)
    (b : testBlocks T pairs = true)
    (m : testMasks T x pairs kids sub = true)
    (s : testSums T rows pairs sub = true) : Forced z P x := by
  simp only [testRows,Bool.and_eq_true,beq_iff_eq] at r
  refine force e table (cuts T rows) (blocks T pairs) kids r.2 b child ?_ ?_
  · exact (List.length_map _).trans r.1
  exact SupportBits425.sound _ _ (indices sub pairs)
    (beq_iff_eq.mp m) (beq_iff_eq.mp s)

end SupportDecode425
