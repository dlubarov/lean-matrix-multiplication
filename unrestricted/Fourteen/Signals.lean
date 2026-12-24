module
public import Fourteen.RankTest
public import Check14.Signals
@[expose] public section
namespace Fourteen.Matrix
open Search

def asBit (b : Bool) : F := if b then 1 else 0

theorem choose_bit (x : F) : ∃ b : Bool, x = asBit b := by
  rcases bit_cases x with e|e
  · exact ⟨false,e⟩
  · exact ⟨true,e⟩

theorem bit_parity (a b i j : Bool) :
    asBit ((a && b) != (i && j)) = asBit a * asBit b + asBit i * asBit j :=
  (by decide : ∀ a b i j : Bool, asBit ((a && b) != (i && j)) =
    asBit a * asBit b + asBit i * asBit j) _ _ _ _

theorem mask_inj {l m : Nat} (a : l < 4096) (b : m < 4096)
    (e : mask l = mask m) : l = m := by
  by_contra ne
  have nz : l ^^^ m ≠ 0 := by
    intro k
    have t := congrArg (· ^^^ m) k
    exact ne (by simpa [Nat.xor_assoc] using t)
  obtain ⟨z,hz⟩ := hit (bits12 a b) nz
  rw [mask_xor,e,twice] at hz
  exact zero_ne_one (show (0:F) = 1 from hz)

theorem tone_mem (d : TwoPairs) (a b i j : Bool) : d.tone a b i j ∈ tones d := by
  have k (b : Bool) : b ∈ switches := by cases b <;> simp [switches]
  exact List.mem_flatMap.mpr ⟨a,k _,List.mem_flatMap.mpr
    ⟨b,k _,List.mem_flatMap.mpr ⟨i,k _,List.mem_map.mpr ⟨j,k _,rfl⟩⟩⟩⟩

theorem tone_range {d : TwoPairs} (e : d.small) (a b i j) : (d.tone a b i j).1 < 4096 := by
  simp [TwoPairs.small] at e
  have t (x : Nat) (c : Bool) (h : x < 4096) : (if c then x else 0) < 4096 := by split <;> omega
  have u : d.l &&& d.m < 4096 := Nat.lt_of_le_of_lt Nat.and_le_left e.1.1.1
  have v : d.u &&& d.v < 4096 := Nat.lt_of_le_of_lt Nat.and_le_left e.1.2
  exact bits12 (bits12 (bits12 (bits12 (bits12 u v) (t _ a e.1.1.1))
    (t _ b e.1.1.2)) (t _ i e.1.2)) (t _ j e.2)

def fluct (l : Nat) (c : F) := mask l + offset c

theorem fluct_free (l c) : fluct l c ∈ affine Input := by
  rw [affine_input]
  exact inputs.add_mem (mask_mem _) (constant _)

theorem fluct_sum (l m : Nat) (c e : F) : fluct l c + fluct m e = fluct (l ^^^ m) (c+e) := by
  rw [fluct,fluct,fluct,mask_xor,add_add_add_comm]; rfl

theorem frequency_of_pairs {w : Wire Input} {d : TwoPairs} {r : Rows} {l : Nat} {c e : F}
    (a : Represents r w) (k : Canonical w) (small : d.small) (check : sameRows r d.total)
    (low : l < 4096) (h : Signed (w + fluct l c) e) :
    ∃ z ∈ tones d, l = z.1 ∧ c = e + asBit z.2 := by
  have eq := same_eq a ((represents_product d.l d.m).sum (represents_product d.u d.v))
    k ((clean_zero _ _).sum (clean_zero _ _)) check
  let g := (d.l &&& d.m) ^^^ (d.u &&& d.v)
  have zn : w + fluct l c = fluct (l ^^^ g) c + mask d.l*mask d.m + mask d.u*mask d.v := by
    rw [eq,cleanProd,cleanProd,fluct,fluct,mask_xor,show mask g = _ from mask_xor _ _]
    ac_rfl
  have aff (t) : mask t ∈ affine Input := by rw [affine_input]; exact mask_mem _
  obtain ⟨a,b,i,j,f⟩ := h.2 _ (fluct_free _ _) _ (aff _) _ (aff _) _ (aff _) _ (aff _) zn
  obtain ⟨A,rfl⟩ := choose_bit a
  obtain ⟨B,rfl⟩ := choose_bit b
  obtain ⟨I,rfl⟩ := choose_bit i
  obtain ⟨J,rfl⟩ := choose_bit j
  have p : c = e + asBit ((A && B) != (I && J)) := by
    have s := f 0
    simp [fluct,offset,mask_at_zero] at s
    rw [bit_parity,← add_assoc]
    exact s
  refine ⟨_,tone_mem d A B I J,mask_inj low (tone_range small A B I J) ?_,p⟩
  funext z
  have m := f z
  change mask (l ^^^ g) z + c = _ at m
  rw [mask_xor,Pi.add_apply,add_assoc e,← bit_parity,← p] at m
  have s : mask l z + mask g z = _ := add_right_cancel m
  have act (v : Bool) (n : Nat) : mask (if v then n else 0) z = asBit v * mask n z := by
    cases v <;> simp [asBit]
  change mask l z = mask (g ^^^ _ ^^^ _ ^^^ _ ^^^ _) z
  simp only [mask_xor,Pi.add_apply,act]
  calc
    mask l z = mask g z + (mask l z + mask g z) := by
      rw [add_left_comm,bit_twice,add_zero]
    _ = _ := by rw [s]; ac_rfl
end Fourteen.Matrix
