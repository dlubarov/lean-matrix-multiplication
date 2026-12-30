import Binary425Exact.MoveBits

/-!
# Reading and moving multiplier pairs

The two five-bit masks carry the coefficients of the linear multiplier.
A column addition operates on the same two bits in each mask.
-/

set_option autoImplicit false
noncomputable section
namespace PairBits425
open Binary425 Shapes425 Grid425 Moves425 MoveBits425 Catalog425 TargetBits425

def mask (c : X5) := five (c 0) (c 1) (c 2) (c 3) (c 4)
def read (n : ℕ) : X5 := fun i => ↑(n / 2^i.val % 2)
def masks (p : X5 × X5) : Pair := (mask p.1,mask p.2)

theorem mask_lt (c : X5) : mask c < 32 :=
  (show ∀ a b c d e : F, five a b c d e < 32 by decide +kernel) _ _ _ _ _

theorem read_mask (c : X5) : read (mask c) = c := by
  have h : ∀ a b c d e : F, ∀ i : Fin 5, read (five a b c d e) i = ![a,b,c,d,e] i := by
    decide +kernel
  funext i
  rw [mask,h]
  fin_cases i <;> rfl

theorem mask_injective : Function.Injective mask :=
  Function.LeftInverse.injective read_mask

theorem mask_add (x y : X5) : mask (x+y) = mask x ^^^ mask y :=
  add_five (x 0) (x 1) (x 2) (x 3) (x 4) (y 0) (y 1) (y 2) (y 3) (y 4)

theorem expand (c : X5) : ![c 0,c 1,c 2,c 3,c 4] = c := by
  funext i
  fin_cases i <;> rfl

set_option maxHeartbeats 4000000 in
private theorem check_shear :
    ∀ a b c d e : F, ∀ i j : Fin 5,
      mask (plusAt ![a,b,c,d,e] i j) = shear (five a b c d e) i j := by
  decide +kernel

theorem mask_shear (c : X5) (i j : Fin 5) : mask (plusAt c i j) = shear (mask c) i j := by
  have h := check_shear (c 0) (c 1) (c 2) (c 3) (c 4) i j
  rwa [expand] at h

theorem masks_step (p : X5 × X5) (op : Op) :
    masks (movePair p op) = stepPair (masks p) op := by
  cases op <;> simp [masks,movePair,stepPair,mask_shear,mask_add]

theorem masks_run (p : X5 × X5) (ops : Script) :
    masks (ops.foldl movePair p) = actPair ops (masks p) := by
  unfold actPair
  induction ops generalizing p with
  | nil => rfl
  | cons op ops ih => rw [List.foldl_cons,List.foldl_cons,ih,masks_step]

theorem transport {a b : ℕ} {ops : Script} {p : X5 × X5}
    (s : Solution (anchored (Packing425.decode a)) p) (h : sends a b ops) :
    Solution (anchored (Packing425.decode b)) (ops.foldl movePair p) := by
  have w := run s ops
  rwa [sends_eq h] at w

end PairBits425
end
