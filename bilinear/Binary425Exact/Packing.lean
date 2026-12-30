import Binary425Exact.RowReduction
import Binary425Exact.Catalog

/-!
# Encoding the rows of a shape by natural numbers

The encoding has a left inverse. Addition of binary polynomials is
exclusive-or and the coefficient of X is the bit of value 2.
-/

set_option autoImplicit false
noncomputable section
namespace Packing425
open Binary425 ShapeOrbit425 Shapes425 MinimumShape425 RowReduction425 Catalog425

def four (a b c d : F) : ℕ := a.val + 2*b.val + 4*c.val + 8*d.val

set_option maxHeartbeats 2000000 in
private theorem add_four : ∀ a b c d e f g h : F,
    four (a+e) (b+f) (c+g) (d+h) = four a b c d ^^^ four e f g h := by decide +kernel

theorem digit_add (x y : Digit) : digit (x+y) = digit x ^^^ digit y :=
  add_four (x 0) (x 1) (x 2) (x 3) (y 0) (y 1) (y 2) (y 3)

theorem clean_digit (x : Digit) : digit x &&& 2 = 0 ↔ x 1 = 0 :=
  (show ∀ a b c d : F, four a b c d &&& 2 = 0 ↔ b = 0 by decide +kernel)
    (x 0) (x 1) (x 2) (x 3)

theorem digit_remove (x : Digit) : digit (remove x) = clearBit (digit x) := by
  have e : digit betaBits = 6 := by decide +kernel
  simp only [remove,clearBit,clean_digit]
  split <;> simp [digit_add,e]

def encode (a : Byte) : Pair := (digit (a 0),digit (a 1))
def key (S : Shape) : ℕ := pack (encode (S 0)) (encode (S 1)) (encode (S 2)) (encode (S 3))

theorem mem_encode (a : Byte) : encode a ∈ pairs 16 :=
  mem_pairs (digit_lt (a 0)) (digit_lt (a 1))

theorem encode_add (a b : Byte) : encode (a+b) = plus (encode a) (encode b) := by
  simp [encode,plus,digit_add]

theorem encode_clear (a : Byte) : encode (clearRow a) = clear (encode a) := by
  simp [encode,clear,clearRow,digit_remove]

def readDigit (k : ℕ) : Digit := fun i => ↑(k / 2^i.val % 2)
def readRow (k : ℕ) : Byte := ![readDigit (k % 16),readDigit (k / 16)]
def decode (k : ℕ) : Shape := fun i => readRow (k / 256^i.val % 256)

theorem read_digit (x : Digit) : readDigit (digit x) = x := by
  have h : ∀ a b c d : F, ∀ i : Fin 4, readDigit (four a b c d) i = ![a,b,c,d] i := by
    decide +kernel
  funext i
  rw [show digit x = four (x 0) (x 1) (x 2) (x 3) from rfl,h]
  fin_cases i <;> rfl

theorem read_row (x : Byte) : readRow (num (encode x)) = x := by
  have h := digit_lt (x 0)
  have e : num (encode x) % 16 = digit (x 0) := by unfold num encode; dsimp; omega
  have f : num (encode x) / 16 = digit (x 1) := by unfold num encode; dsimp; omega
  rw [readRow,e,f,read_digit,read_digit]
  funext i
  fin_cases i <;> rfl

theorem decode_key (S : Shape) : decode (key S) = S := by
  have h (i) : num (encode (S i)) < 256 := number_lt _
  have := h 0
  have := h 1
  have := h 2
  have := h 3
  funext i
  unfold decode
  conv => rhs; rw [← read_row (S i)]
  congr 1
  unfold key pack
  fin_cases i <;> norm_num <;> omega

end Packing425
end
