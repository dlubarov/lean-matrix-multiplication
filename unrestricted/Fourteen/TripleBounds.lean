module
public import Fourteen.TripleMoves
meta import Check14.Triples
@[expose] public section
namespace Fourteen.Matrix
open Search

variable {h : Tables} {p : Paths} {o : Orbit} {u v t : Trio}

theorem side_info (ok : sidesOK o p) (hu : fits3 u 64) : sideOK o p u := by
  simp [fits3] at hu
  exact List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp ok _
    (List.mem_range.mpr hu.1.1)) _ (List.mem_range.mpr hu.1.2)) _
    (List.mem_range.mpr hu.2)

theorem side_valid (ok : sidesOK o p) (hu : fits3 u 64) :
    sideId o u < p.sides.size ∧ fits3 p.sides[sideId o u]! 64 := by
  have b := side_info ok hu
  simp only [sideOK,Bool.and_eq_true_iff,decide_eq_true_eq] at b
  exact b.1

theorem side_follow (ok : sidesOK o p) (hu : fits3 u 64) (hv : fits3 v 64)
    (d : Hard3 (fuse p.sides[sideId o u]! v)) : Hard3 (fuse u v) := by
  generalize e : p.own[place3 u]! = n
  induction n using Nat.strong_induction_on generalizing u with
  | ind n ih =>
    have b := side_info ok hu
    simp only [sideOK,e,Bool.and_eq_true_iff] at b
    by_cases small : n < 3
    · simp only [small,↓reduceIte,beq_iff_eq] at b
      rwa [b.2] at d
    · simp only [small,↓reduceIte,Bool.and_eq_true_iff,beq_iff_eq,decide_eq_true_eq] at b
      apply half_move ⟨n%3,by omega⟩ hu hv
      exact ih _ b.2.2 b.2.1.1 (by rwa [b.2.1.2]) rfl

theorem joint_follow (ok : sidesOK o p) (ht : fits3 t 4096)
    (d : Hard3 (fuse p.sides[sideId o (lhs3 t)]! p.sides[sideId o (rhs3 t)]!)) :
    Hard3 t := by
  obtain ⟨hu,hv,e⟩ := split3 ht
  have a := (side_valid ok hu).2
  have b := (side_valid ok hv).2
  exact e ▸ side_follow ok hu hv (half_swap a hv (side_follow ok hv a (half_swap b a d)))

/-- The cost bounds needed for the rejected three-cut representatives. -/
def ThreeBounds (h : Tables) : Prop :=
  ∀ i, i < h.three.reps.size → i ≠ 0 → h.passThree[i]! = false →
    Hard3 (fromRow h.three.reps[i]!)

theorem joint_step (ok : sidesOK h.three p) (go : jointsOK h p)
    (rep : ThreeBounds h) (i j : Nat) (hi : i < p.sides.size) (hj : j < p.sides.size)
    (fail : keep h i j = false) : Hard3 (fuse p.sides[i]! p.sides[j]!) := by
  generalize e : p.joint[i*h.three.count+j]! = n
  induction n using Nat.strong_induction_on generalizing i j with
  | ind n ih =>
    have b := List.all_eq_true.mp (List.all_eq_true.mp go i (List.mem_range.mpr hi)) j
      (List.mem_range.mpr hj)
    simp only [jointOK,fail,Bool.false_eq_true,↓reduceIte,e,Bool.and_eq_true_iff] at b
    by_cases small : n < 6
    · simp only [small,↓reduceIte,Bool.and_eq_true_iff,beq_iff_eq,decide_eq_true_eq,
        bne_iff_ne,Bool.not_eq_true'] at b
      obtain ⟨_,⟨⟨⟨ne,lt⟩,eq⟩,bad⟩⟩ := b
      rw [← eq]
      exact rep _ lt ne bad
    · simp only [small,↓reduceIte,Bool.and_eq_true_iff,decide_eq_true_eq,Bool.not_eq_true'] at b
      obtain ⟨limit,⟨⟨next,bad⟩,lt⟩⟩ := b
      obtain ⟨lo,up,_⟩ := split3 next
      apply hard3_next ⟨n%6,by omega⟩ limit
      exact joint_follow ok next (ih _ lt _ _ (side_valid ok lo).1 (side_valid ok up).1 bad rfl)

set_option maxHeartbeats 2000000 in
theorem verify_paths : (tables 2).all verifyPaths = true := by native_decide

theorem three_follow (e : tables 2 = some h) (rep : ThreeBounds h) (ht : fits3 t 4096)
    (fail : keep h (sideId h.three (lhs3 t)) (sideId h.three (rhs3 t)) = false) : Hard3 t := by
  have q := verify_paths
  rw [e,Option.all_some] at q
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp q
  obtain ⟨lo,up,_⟩ := split3 ht
  exact joint_follow a ht
    (joint_step a b rep _ _ (side_valid a lo).1 (side_valid a up).1 fail)

theorem hard3_of_pair {x y z : Nat} (d : Hard [x,y] 10)
    (dep : z = 0 ∨ z = x ∨ z = y ∨ z = x ^^^ y) : Hard [x,y,z] 10 := by
  apply d.pull identity_move
  intro w hw
  simp at hw
  rcases dep with rfl|rfl|rfl|rfl <;> simp [hw,mask_zero,mask_xor]

theorem triple_bound (e : tables 2 = some h) (rep : ThreeBounds h)
    {x y z : Nat} (hx : x < 4096) (hy : y < 4096) (hz : z < 4096)
    (d : Hard [x,y] 10) (fail : h.third x y z = false) : Hard [x,y,z] 10 := by
  unfold Tables.third at fail
  split at fail
  · rename_i dep
    simp [or_assoc] at dep
    exact hard3_of_pair d dep
  · apply three_follow (t := (x,y,z)) e rep _ fail
    simp [fits3,hx,hy,hz]

end Fourteen.Matrix
