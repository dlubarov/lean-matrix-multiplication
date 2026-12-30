import Binary425Exact.Truth

/-!
# Interpreting one position of a truth table

For each pair u,v of binary five-vectors, position mask u + 32 mask v
reads its input bits. Exclusive-or and intersection are field addition
and multiplication at that position.
-/

set_option autoImplicit false
noncomputable section
namespace TruthBits425
open Binary425 Shapes425 PairBits425 Truth425

def bit (b : Bool) : F := if b then 1 else 0
def get (n m : ℕ) := bit (m.testBit n)
def pos (u v : X5) := mask u + 32 * mask v

theorem bound (u v : X5) : pos u v < 1024 := by
  have := mask_lt u
  have := mask_lt v
  unfold pos
  omega

theorem xor (n a b : ℕ) : get n (a ^^^ b) = get n a + get n b := by
  simp only [get,Nat.testBit_xor]
  exact (show ∀ x y : Bool, bit (x ^^ y) = bit x + bit y by decide +kernel) _ _

theorem get_zero (n) : get n 0 = 0 := by simp [get,bit]

theorem coord (m : ℕ) (j : Fin 5) : get j.val m = read m j := by
  rw [get,Nat.testBit_eq_decide_div_mod_eq]
  change _ = ((m / 2^j.val % 2 : ℕ) : F)
  have h := Nat.mod_lt (m / 2^j.val) (by decide : 0 < 2)
  rcases (show m / 2^j.val % 2 = 0 ∨ m / 2^j.val % 2 = 1 by omega) with e|e <;> simp [e,bit]

theorem get_gate (n m j v : ℕ) :
    get n (gate m j v) = get j m * get n v := by
  cases h : m.testBit j <;> simp [get,gate,bit,h]

set_option maxHeartbeats 12000000 in
private theorem inputs : ∀ a b : Fin 32, ∀ j : Fin 5,
    (lo j).testBit (a.val + 32*b.val) = a.val.testBit j.val ∧
    (hi j).testBit (a.val + 32*b.val) = b.val.testBit j.val := by
  decide +kernel

theorem lower (u v : X5) (j) : get (pos u v) (lo j) = u j := by
  have h := (inputs ⟨_,mask_lt u⟩ ⟨_,mask_lt v⟩ j).1
  exact (congrArg bit h).trans ((coord _ j).trans (congrFun (read_mask u) j))

theorem upper (u v : X5) (j) : get (pos u v) (hi j) = v j := by
  have h := (inputs ⟨_,mask_lt u⟩ ⟨_,mask_lt v⟩ j).2
  exact (congrArg bit h).trans ((coord _ j).trans (congrFun (read_mask v) j))

def eval (c x : X5) := ∑ j, c j * x j

theorem get_dot (m : ℕ) (v : Five) (n : ℕ) (w : X5) (h : ∀ j, get n (v j) = w j) :
    get n (dot m v) = eval (read m) w := by
  simp only [dot,xor,get_gate,h,eval,Fin.sum_univ_succ]
  have k (i : Fin 5) : read m i = get i.val m := (coord m i).symm
  simp [k,add_assoc]

theorem get_form (m : ℕ) (u v : X5) :
    get (pos u v) (form m) = eval (read m) u + eval (read (m >>> 5)) v := by
  rw [form,xor,get_dot _ _ _ _ (lower u v),get_dot _ _ _ _ (upper u v)]

end TruthBits425
end
