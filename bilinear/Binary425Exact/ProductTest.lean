import Binary425Exact.Products
import Binary425Exact.TruthRows

/-!
# Exactness of the enumerated products

The low four bits of a left code give x, the high four give y. On
the right, two groups of five bits give u and v. A pair is listed if
and only if both inputs are nonzero and the polynomial equation holds.
-/

set_option autoImplicit false
noncomputable section
namespace ProductTest425
open Binary425 Shapes425 Truth425 TruthBits425 TruthPoly425 TruthRows425 Products425
open Packing425 PairBits425 MinimumShape425 RowReduction425

theorem agree_iff {n : ℕ} (lt : n < 1024) (a b : Five) :
    (agree a b).testBit n = true ↔ quartic n a = quartic n b := by
  refine ⟨fun h => ?_,agrees lt⟩
  simp [agree,test_neg _ lt,Nat.testBit_or,Nat.testBit_xor] at h
  obtain ⟨⟨⟨⟨e,f⟩,g⟩,p⟩,q⟩ := h
  simp only [quartic,TruthBits425.get,e,f,g,p,q]

theorem target_eq (n : ℕ) (l : Quad) (x y : Bool) :
    quartic n (target l x y) = cubic n l * lin (bit x) (bit y) := by
  cases x <;> cases y <;> simp [target,lin,bit,no_bits,straight,shifted,sum_both]

def left (x y : X4) := digit x + 16*digit y

def lx (a : ℕ) : X4 := readDigit (a % 16)
def ly (a : ℕ) : X4 := readDigit (a / 16)
def ru (b : ℕ) : X5 := read (b % 32)
def rv (b : ℕ) : X5 := read (b / 32)

theorem lx_left (x y : X4) : lx (left x y) = x := by
  have := digit_lt x
  rw [lx,show left x y % 16 = digit x by unfold left; omega,read_digit]

theorem ly_left (x y : X4) : ly (left x y) = y := by
  have := digit_lt x
  rw [ly,show left x y / 16 = digit y by unfold left; omega,read_digit]

theorem ru_pos (u v : X5) : ru (pos u v) = u := by
  have := mask_lt u
  rw [ru,show pos u v % 32 = mask u by unfold pos; omega,read_mask]

theorem rv_pos (u v : X5) : rv (pos u v) = v := by
  have := mask_lt u
  rw [rv,show pos u v / 32 = mask v by unfold pos; omega,read_mask]

theorem left_back (a : ℕ) (ha : a < 256) : left (lx a) (ly a) = a := by
  have h (k) (n : k < 16) : digit (readDigit k) = k :=
    (show ∀ i : Fin 16, digit (readDigit i.val) = i.val by decide +kernel) ⟨k,n⟩
  rw [left,lx,ly,h _ (by omega),h _ (by omega)]
  omega

theorem pos_back (b : ℕ) (hb : b < 1024) : pos (ru b) (rv b) = b := by
  have h (k) (n : k < 32) : mask (read k) = k :=
    (show ∀ i : Fin 32, mask (read i.val) = i.val by decide +kernel) ⟨k,n⟩
  rw [pos,ru,rv,h _ (by omega),h _ (by omega)]
  omega

theorem left_bound (x y : X4) : left x y < 256 := by
  have := digit_lt x
  have := digit_lt y
  unfold left
  omega

theorem row_iff (z : Case) (x y : X4) (u v : X5) (i : Fin 4) :
    (row z (left x y) i).testBit (pos u v) = true ↔
      ∑ j, entry (decode z.1) i j * lin (u j) (v j) =
        multiplier (read z.2.1) (read z.2.2) u v * lin (x i) (y i) := by
  have := digit_lt x
  rw [row,agree_iff (bound u v),target_eq,image_at,scaled_at,
    show left x y % 16 = digit x by unfold left; omega,
    show left x y / 16 = digit y by unfold left; omega]
  rw [show bit ((digit x).testBit i.val) = x i from as_bits x i,
    show bit ((digit y).testBit i.val) = y i from as_bits y i]

theorem allowed_iff (z : Case) (x y : X4) (u v : X5) :
    (allowed z (left x y)).testBit (pos u v) = true ↔
      lift (decode z.1) (read z.2.1) (read z.2.2) x y u v := by
  simp only [Products425.allowed,Nat.testBit_and,Bool.and_eq_true_iff,row_iff]
  exact ⟨fun h i => by fin_cases i; exact h.1.1.1; exact h.1.1.2; exact h.1.2; exact h.2,
    fun h => ⟨⟨⟨h 0,h 1⟩,h 2⟩,h 3⟩⟩

theorem exact_list (z : Case) (x y : X4) (u v : X5) :
    (left x y,pos u v) ∈ products z ↔ left x y ≠ 0 ∧ pos u v ≠ 0 ∧
      lift (decode z.1) (read z.2.1) (read z.2.2) x y u v := by
  rw [mem_products,allowed_iff]
  simp [left_bound,bound,and_comm]

end ProductTest425
end
