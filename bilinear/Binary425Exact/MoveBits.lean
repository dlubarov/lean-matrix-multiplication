import Binary425Exact.Moves

/-!
# Executable action on cubic coefficients and multiplier pairs

The grid uses one natural number per cubic. Multiplier vectors use
five bits each. No matrix reduction or search for changes of basis
takes place in the verifier.
-/

set_option autoImplicit false
namespace MoveBits425
open Binary425 Grid425 Shapes425 ShapeOrbit425 Substitution425 MinimumShape425
open Moves425 Packing425 Catalog425

abbrev Table := Fin 4 → Fin 5 → ℕ

def table (k : ℕ) : Table := fun i j =>
  if j.val < 3 then
    if i.val = j.val then 6 else 0
  else
    let r := k / 256^i.val % 256
    if j.val = 3 then r % 16 else r / 16

def revNat (n : ℕ) :=
  8*(n%2) + 4*(n/2%2) + 2*(n/4%2) + n/8

def shiftNat (n : ℕ) :=
  n ^^^ (n/2%2) ^^^ (n/4%2) ^^^ (7*(n/8))

def step (A : Table) : Op → Table
  | .rev => fun i j => revNat (A i j)
  | .shift => fun i j => shiftNat (A i j)
  | .row i j => fun r s => if i ≠ j ∧ r = j then A r s ^^^ A i s else A r s
  | .col i j => fun r s => if i ≠ j ∧ s = j then A r s ^^^ A r i else A r s

def shear (a : ℕ) (i j : Fin 5) :=
  if i = j then a else a ^^^ (((a >>> i.val) &&& 1) <<< j.val)

def stepPair (p : Pair) : Op → Pair
  | .rev => (p.2,p.1)
  | .shift => (p.1 ^^^ p.2,p.2)
  | .row _ _ => p
  | .col i j => (shear p.1 i j,shear p.2 i j)

def sends (a b : ℕ) (ops : Script) : Bool :=
  decide (∀ i j, ops.foldl step (table a) i j = table b i j)

def actPair (ops : Script) (q : Pair) := ops.foldl stepPair q

noncomputable section

def encodeGrid (A : Grid) : Table := fun i j => digit (A i j)

theorem encode_inj : Function.Injective encodeGrid := by
  intro A B h
  funext i j
  have e : digit (A i j) = digit (B i j) := congrFun (congrFun h i) j
  exact (read_digit _).symm.trans ((congrArg readDigit e).trans (read_digit _))

theorem encode_table (k : ℕ) : encodeGrid (anchored (decode k)) = table k := by
  have r (n : ℕ) (h : n < 16) : digit (readDigit n) = n :=
    (show ∀ i : Fin 16, digit (readDigit i.val) = i.val by decide +kernel) ⟨n,h⟩
  have z : digit 0 = 0 := by decide +kernel
  have b : digit betaBits = 6 := by decide +kernel
  funext i j
  fin_cases j <;> simp [encodeGrid,anchored,table,decode,Packing425.readRow,b,z,apply_ite digit]
  all_goals apply r; omega

theorem rev_nat (a : Digit) : digit (rev a) = revNat (digit a) :=
  (show ∀ w x y z : F, four z y x w = revNat (four w x y z) by decide +kernel)
    (a 0) (a 1) (a 2) (a 3)

theorem shift_nat (a : Digit) : digit (shift a) = shiftNat (digit a) :=
  (show ∀ w x y z : F, four (w+x+y+z) (x+z) (y+z) z = shiftNat (four w x y z)
    by decide +kernel) (a 0) (a 1) (a 2) (a 3)

theorem encode_step (A : Grid) (op : Op) :
    encodeGrid (move A op) = step (encodeGrid A) op := by
  funext i j
  cases op <;> simp [move,step,encodeGrid,rev_nat,shift_nat,apply_ite digit,digit_add]

theorem encode_run (A : Grid) (ops : Script) :
    encodeGrid (ops.foldl move A) = ops.foldl step (encodeGrid A) := by
  induction ops generalizing A with
  | nil => rfl
  | cons op ops ih => rw [List.foldl_cons,List.foldl_cons,ih,encode_step]

theorem sends_eq {a b : ℕ} {ops : Script} (h : sends a b ops) :
    ops.foldl move (anchored (decode a)) = anchored (decode b) := by
  apply encode_inj
  rw [encode_run,encode_table,encode_table]
  exact funext fun i => funext fun j => of_decide_eq_true h i j

end
end MoveBits425
