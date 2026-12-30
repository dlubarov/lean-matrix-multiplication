import Binary425

/-!
# Four shifts of at most five degrees

The exponents 0, 1, 7, 11 are chosen so that any five translates cover
at least thirteen integers. Record an increasing list by its gaps minus one.
Gaps larger than eleven can never make two translates intersect.
-/

namespace Shifts425
open Finset

def row (x : ℕ) : Finset ℕ := {x, x+1, x+7, x+11}

def spread (s : Finset ℕ) := s.biUnion row

private def points : List ℕ → Finset ℕ
  | [] => {0}
  | d :: ds => insert 0 ((points ds).image (d + 1 + ·))

-- Whether the rows after the first one hit column n of the first row.
private def hit : List ℕ → ℕ → Bool
  | [], _ => false
  | d :: ds, n =>
    if d < n then
      let k := n - (d + 1)
      k == 0 || k == 1 || k == 7 || k == 11 || hit ds k
    else false

private def gain (l : List ℕ) : ℕ :=
  1 + (if hit l 1 then 0 else 1) + (if hit l 7 then 0 else 1) +
    (if hit l 11 then 0 else 1)

private def cost : List ℕ → ℕ
  | [] => 4
  | d :: ds => cost ds + gain (d :: ds)

private theorem tab2 : ∀ a : Fin 12, 7 ≤ cost [a.val] := by decide +kernel
private theorem tab3 : ∀ a b : Fin 12, 9 ≤ cost [a.val,b.val] := by decide +kernel
private theorem tab4 : ∀ a b c : Fin 12, 10 ≤ cost [a.val,b.val,c.val] := by decide +kernel
set_option maxHeartbeats 40000000 in
private theorem tab5 : ∀ a b c d : Fin 12, 13 ≤ cost [a.val,b.val,c.val,d.val] := by decide +kernel

private def clip (n : ℕ) : ℕ := min n 11

private theorem hit_clip (l : List ℕ) (n : ℕ) (hn : n ≤ 11) :
    hit (l.map clip) n = hit l n := by
  induction l generalizing n with
  | nil => rfl
  | cons d ds ih =>
    simp only [List.map_cons,hit]
    by_cases h : d < n
    · rw [show clip d = d by unfold clip; omega,ite_eq_left h,ite_eq_left h,ih _ (by omega)]
    · rw [ite_eq_right (show ¬clip d < n by unfold clip; omega),ite_eq_right h]

private theorem cost_clip (l : List ℕ) : cost (l.map clip) = cost l := by
  induction l with
  | nil => rfl
  | cons d ds ih =>
    simp only [List.map_cons,cost,ih,gain]
    rw [← List.map_cons,hit_clip _ 1 (by decide),hit_clip _ 7 (by decide),hit_clip _ 11 (by decide)]

private theorem cost_bound (l : List ℕ) (h : l.length + 1 ≤ 5) :
    29 * (l.length + 1) + 23 < 14 * cost l := by
  let small (n : ℕ) : Fin 12 := ⟨clip n, by unfold clip; omega⟩
  rw [← cost_clip l]
  match l with
  | [] => decide
  | [a] =>
    have z := tab2 (small a)
    change 29 * 2 + 23 < 14 * cost [(small a).val]
    omega
  | [a,b] =>
    have z := tab3 (small a) (small b)
    change 29 * 3 + 23 < 14 * cost [(small a).val,(small b).val]
    omega
  | [a,b,c] =>
    have z := tab4 (small a) (small b) (small c)
    change 29 * 4 + 23 < 14 * cost [(small a).val,(small b).val,(small c).val]
    omega
  | [a,b,c,d] =>
    have z := tab5 (small a) (small b) (small c) (small d)
    change 29 * 5 + 23 < 14 * cost [(small a).val,(small b).val,(small c).val,(small d).val]
    omega
  | _::_::_::_::_::_ => simp at h; omega

private theorem translate (s : Finset ℕ) (a : ℕ) :
    spread (s.image (a + ·)) = (spread s).image (a + ·) := by
  ext n
  simp only [spread,mem_biUnion,mem_image]
  constructor
  · rintro ⟨_,⟨x,hx,rfl⟩,h⟩
    simp only [row,mem_insert,mem_singleton] at h
    rcases h with rfl|rfl|rfl|rfl
    · exact ⟨x,⟨x,hx,by simp [row]⟩,rfl⟩
    · exact ⟨x+1,⟨x,hx,by simp [row]⟩,by omega⟩
    · exact ⟨x+7,⟨x,hx,by simp [row]⟩,by omega⟩
    · exact ⟨x+11,⟨x,hx,by simp [row]⟩,by omega⟩
  · rintro ⟨k,⟨x,hx,h⟩,rfl⟩
    refine ⟨_,⟨x,hx,rfl⟩,?_⟩
    simp only [row,mem_insert,mem_singleton] at h ⊢
    omega

private theorem shift (d : ℕ) (ds : List ℕ) :
    spread (points (d::ds)) =
    row 0 ∪ (spread (points ds)).image (d+1 + ·) := by
  rw [points,spread,biUnion_insert,← translate]
  rfl

private theorem hit_iff (d : ℕ) (ds : List ℕ) (n : ℕ) :
    hit (d::ds) n = true ↔ n ∈ (spread (points ds)).image (d+1 + ·) := by
  induction ds generalizing d n with
  | _ =>
    rw [hit]
    split
    next h =>
      have im (s : Finset ℕ) : n ∈ s.image (d+1 + ·) ↔ n - (d+1) ∈ s := by
        rw [mem_image]
        constructor
        · rintro ⟨x,hx,rfl⟩
          simpa using hx
        · exact fun hx => ⟨_,hx,by omega⟩
      rw [im]
      first
      | solve | simp [points,spread,row,hit,or_assoc]
      | rw [shift,mem_union]
        rename_i a l ih
        rw [← ih]
        simp [row,or_assoc]
    next h =>
      simp only [Bool.false_eq_true,false_iff,mem_image]
      rintro ⟨x,_,e⟩
      omega

private theorem pay (x : ℕ) (s : Finset ℕ) :
    #(insert x s) = #s + (if x ∈ s then 0 else 1) := by
  rw [card_insert_eq_ite]
  split <;> simp

private theorem cost_eq (l : List ℕ) : #(spread (points l)) = cost l := by
  induction l with
  | nil => decide
  | cons d ds ih =>
    let s := (spread (points ds)).image (d+1 + ·)
    have zero : 0 ∉ s := by simp [s,mem_image]
    have h : #s = #(spread (points ds)) :=
      card_image_of_injective _ (fun _ _ eq => Nat.add_left_cancel eq)
    simp only [cost,gain,hit_iff,shift]
    have e : row 0 ∪ s = insert 0 (insert 1 (insert 7 (insert 11 s))) := by
      ext x
      simp [row]
    rw [e,pay,pay,pay,pay]
    simp only [mem_insert,zero,show (0:ℕ) ≠ 1 by decide,show (0:ℕ) ≠ 7 by decide,
      show (0:ℕ) ≠ 11 by decide,show (1:ℕ) ≠ 7 by decide,show (1:ℕ) ≠ 11 by decide,
      show (7:ℕ) ≠ 11 by decide,false_or,ite_false]
    rw [h,ih]
    dsimp only [s]
    omega

private theorem encode (s : Finset ℕ) (h : s.Nonempty) :
    ∃ (a : ℕ) (l : List ℕ), s = (points l).image (a + ·) ∧ #s = l.length + 1 := by
  induction s using Finset.induction_on_min with
  | empty => simp at h
  | insert x s lt ih =>
    have fresh : x ∉ s := fun m => lt_irrefl _ (lt x m)
    rw [card_insert_of_notMem fresh]
    rcases s.eq_empty_or_nonempty with rfl|ne
    · exact ⟨x,[],by simp [points],by simp⟩
    obtain ⟨a,l,e,c⟩ := ih ne
    have z : 0 ∈ points l := by cases l <;> simp [points]
    have xa : x < a := lt a (e.symm ▸ mem_image.mpr ⟨0,z,by simp⟩)
    refine ⟨x,(a-x-1)::l,?_,by simp [c]⟩
    rw [e,points,image_insert,image_image]
    simp only [add_zero,Function.comp_def]
    congr 1
    exact image_congr fun _ _ => by omega

/-- The coefficient count needed for the expansion inequality. -/
theorem count (s : Finset ℕ) (h : s.Nonempty) (hs : #s ≤ 5) :
    29 * #s + 23 < 14 * #(spread s) := by
  obtain ⟨a,l,e,c⟩ := encode s h
  rw [c,e,translate,card_image_of_injective _ (fun _ _ eq => Nat.add_left_cancel eq),cost_eq]
  exact cost_bound l (c ▸ hs)

end Shifts425
