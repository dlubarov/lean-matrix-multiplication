module
public import Check14.Space
@[expose] public section

/-! Correctness of the binary elimination routines for arbitrary widths.
In particular a row reduced to zero is exactly a subset XOR of the inputs. -/
namespace Fourteen.Search

def combinations : Basis → Nat → Prop
  | [], v => v = 0
  | x :: xs, v => combinations xs v ∨ combinations xs (v ^^^ x)

inductive Echelon : Nat → Basis → Prop where
  | nil (n) : Echelon n []
  | cons {n x xs} : x ≠ 0 → x < 2^n → Echelon x.log2 xs → Echelon n (x::xs)

variable {n x v : Nat} {xs : Basis}

theorem Echelon.raise {m : Nat} (h : Echelon n xs) (le : n ≤ m) : Echelon m xs := by
  cases h with
  | nil => exact .nil _
  | cons a b c => exact .cons a (Nat.lt_of_lt_of_le b (Nat.pow_le_pow_right (by decide) le)) c

theorem Echelon.bound (h : Echelon n xs) (e : combinations xs v) : v < 2^n := by
  induction h generalizing v with
  | nil => rw [show v = 0 from e]; exact Nat.two_pow_pos _
  | @cons n x xs ne lt _ ih =>
    have low := Nat.pow_le_pow_right (n:=2) (by decide) (Nat.le_of_lt ((Nat.log2_lt ne).mpr lt))
    rcases e with e|e
    · exact Nat.lt_of_lt_of_le (ih e) low
    · have z := Nat.xor_lt_two_pow (Nat.lt_of_lt_of_le (ih e) low) lt
      simpa only [Nat.xor_assoc,Nat.xor_self,Nat.xor_zero] using z

theorem high (h : x ≠ 0) : x >>> x.log2 = 1 := by
  rw [Nat.shiftRight_eq_div_pow]
  apply Nat.div_eq_of_lt_le
  · simpa using Nat.log2_self_le h
  · simpa [Nat.pow_succ,Nat.mul_comm] using Nat.lt_log2_self (n:=x)

theorem cancel_high (h : x ≠ 0) (a : v ≠ 0) (e : v.log2 ≤ x.log2) :
    min v (v ^^^ x) < 2^x.log2 := by
  rcases Nat.eq_or_lt_of_le e with eq|lt
  · apply Nat.lt_of_le_of_lt (Nat.min_le_right _ _)
    have z : (v ^^^ x) >>> x.log2 = 0 := by
      rw [Nat.shiftRight_xor_distrib,high h,←eq,high a,Nat.xor_self]
    rw [Nat.shiftRight_eq_div_pow] at z
    exact (Nat.div_eq_zero_iff.mp z).resolve_left (Nat.ne_of_gt (Nat.two_pow_pos _))
  · exact Nat.lt_of_le_of_lt (Nat.min_le_left _ _) ((Nat.log2_lt a).mp lt)

theorem Echelon.insert (h : Echelon n xs) (e : v < 2^n) :
    Echelon n (insertRow xs v) := by
  induction h generalizing v with
  | nil =>
    simp only [insertRow,beq_iff_eq]
    split
    · exact .nil _
    · exact .cons (by assumption) e (.nil _)
  | @cons n x xs ne lt old ih =>
    simp only [insertRow,beq_iff_eq]
    split
    · exact .cons ne lt old
    · rename_i nz
      split
      · rename_i g
        exact .cons nz e (.cons ne ((Nat.log2_lt ne).mp g) old)
      · rename_i g
        exact .cons ne lt (ih (cancel_high ne nz (Nat.le_of_not_gt g)))

theorem Echelon.correct (h : Echelon n xs) (v : Nat) :
    reduce xs v = 0 ↔ combinations xs v := by
  induction h generalizing v with
  | nil => rfl
  | @cons n x xs ne _ old ih =>
    rw [reduce,ih,combinations]
    have excl (a : Nat) (l : combinations xs a) : a < a ^^^ x := by
      have small := old.bound l
      apply Nat.lt_of_not_ge
      intro e
      have z := Nat.xor_lt_two_pow small
        (Nat.lt_of_le_of_lt e small)
      rw [← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor] at z
      exact Nat.not_lt_of_le (Nat.log2_self_le ne) z
    constructor
    · intro a
      rcases Nat.le_total v (v ^^^ x) with e|e
      · exact Or.inl (by rwa [Nat.min_eq_left e] at a)
      · exact Or.inr (by rwa [Nat.min_eq_right e] at a)
    · rintro (a|a)
      · rwa [Nat.min_eq_left (Nat.le_of_lt (excl _ a))]
      · have z := excl _ a
        rw [Nat.xor_assoc,Nat.xor_self,Nat.xor_zero] at z
        rwa [Nat.min_eq_right (Nat.le_of_lt z)]

theorem insert_correct (xs : Basis) (x v : Nat) :
    combinations (insertRow xs x) v ↔ combinations (x::xs) v := by
  induction xs generalizing x v with
  | nil =>
    simp only [insertRow,beq_iff_eq]
    split
    · subst x; simp [combinations]
    · rfl
  | cons y ys ih =>
    simp only [insertRow,beq_iff_eq]
    split
    · subst x; simp [combinations]
    split
    · rfl
    rw [combinations,ih,ih]
    rcases Nat.le_total x (x ^^^ y) with e|e
    · simp only [Nat.min_eq_left e,combinations,
        show v ^^^ y ^^^ x = v ^^^ x ^^^ y by rw [Nat.xor_assoc,Nat.xor_comm y,Nat.xor_assoc]]
      grind
    · simp only [Nat.min_eq_right e,combinations,←Nat.xor_assoc,
        show v ^^^ y ^^^ x = v ^^^ x ^^^ y by rw [Nat.xor_assoc,Nat.xor_comm y,Nat.xor_assoc],
        show v ^^^ x ^^^ y ^^^ y = v ^^^ x by rw [Nat.xor_assoc,Nat.xor_self,Nat.xor_zero]]
      grind

theorem Echelon.fold (b : Basis) (l : ∀ x ∈ b, x < 2^n) (h : Echelon n xs) :
    Echelon n (b.foldl insertRow xs) := by
  induction b generalizing xs with
  | nil => exact h
  | cons y ys ih =>
    exact ih (fun x hx => l x (List.mem_cons_of_mem _ hx)) (h.insert (l _ (by simp)))

theorem fold_correct (b xs : Basis) (v : Nat) :
    combinations (b.foldl insertRow xs) v ↔
      ∃ z, combinations b z ∧ combinations xs (v ^^^ z) := by
  induction b generalizing xs with
  | nil => simp [combinations]
  | cons x bs ih =>
    rw [List.foldl_cons,ih]
    constructor
    · rintro ⟨z,h,e⟩
      rcases (insert_correct _ _ _).mp e with t|t
      · exact ⟨z,Or.inl h,t⟩
      · exact ⟨z ^^^ x,Or.inr (by simpa [Nat.xor_assoc]),by rwa [Nat.xor_assoc] at t⟩
    · rintro ⟨z,h|h,e⟩
      · exact ⟨z,h,(insert_correct _ _ _).mpr (Or.inl e)⟩
      · refine ⟨z ^^^ x,h,(insert_correct _ _ _).mpr (Or.inr ?_)⟩
        simpa [Nat.xor_assoc]

theorem basis_correct (b : Array Nat) (v : Nat) :
    reduce (basisOf b) v = 0 ↔ combinations b.toList v := by
  obtain ⟨m,bound⟩ : ∃ m : Nat, ∀ x ∈ b.toList, x < 2^m := by
    generalize b.toList = l
    induction l with
    | nil => exact ⟨0, by simp⟩
    | cons y ys ih =>
      obtain ⟨m,e⟩ := ih
      refine ⟨max m (y.log2+1),?_⟩
      intro x h
      rcases List.mem_cons.mp h with rfl|h
      · exact Nat.lt_of_lt_of_le Nat.lt_log2_self (Nat.pow_le_pow_right (by decide) (Nat.le_max_right ..))
      · exact Nat.lt_of_lt_of_le (e x h) (Nat.pow_le_pow_right (by decide) (Nat.le_max_left ..))
  rw [basisOf,← Array.foldl_toList,((Echelon.nil m).fold _ bound).correct,fold_correct]
  constructor
  · rintro ⟨z,e,t⟩
    change v ^^^ z = 0 at t
    have eq : v=z := by
      have r := congrArg (fun a => a ^^^ z) t
      simpa [Nat.xor_assoc] using r
    rwa [eq]
  · exact fun h => ⟨v,h,Nat.xor_self _⟩

theorem adjoin_mem {p : Array Nat} : v ∈ adjoin p x ↔ v ∈ p ∨ v ^^^ x ∈ p := by
  rw [adjoin,Array.mem_append,Array.mem_map]
  constructor
  · rintro (h|⟨y,hy,rfl⟩)
    · exact Or.inl h
    · exact Or.inr (by simpa [Nat.xor_assoc])
  · rintro (h|h)
    · exact Or.inl h
    · exact Or.inr ⟨_,h,by simp [Nat.xor_assoc]⟩

theorem adjoin_fold (b : Basis) (p : Array Nat) (v : Nat) :
    v ∈ b.foldl adjoin p ↔ ∃ z, combinations b z ∧ v ^^^ z ∈ p := by
  induction b generalizing p with
  | nil => simp [combinations]
  | cons x bs ih =>
    rw [List.foldl_cons,ih]
    constructor
    · rintro ⟨z,h,e⟩
      rcases adjoin_mem.mp e with t|t
      · exact ⟨z,Or.inl h,t⟩
      · exact ⟨z ^^^ x,Or.inr (by simpa [Nat.xor_assoc]),by rwa [Nat.xor_assoc] at t⟩
    · rintro ⟨z,h|h,e⟩
      · exact ⟨z,h,adjoin_mem.mpr (Or.inl e)⟩
      · refine ⟨z ^^^ x,h,adjoin_mem.mpr (Or.inr ?_)⟩
        simpa [Nat.xor_assoc]

theorem points_correct (b : Basis) (v : Nat) : v ∈ points b ↔ combinations b v := by
  rw [points,adjoin_fold]
  constructor
  · rintro ⟨z,h,e⟩
    have t := congrArg (fun a => a ^^^ z) (Array.mem_singleton.mp e)
    have eq : v=z := by simpa [Nat.xor_assoc] using t
    rwa [eq]
  · exact fun h => ⟨v,h,Array.mem_singleton.mpr (Nat.xor_self _)⟩

theorem points_size (b : Basis) : (points b).size = 2^b.length := by
  have aux (l : Basis) (p : Array Nat) : (l.foldl adjoin p).size = 2^l.length * p.size := by
    induction l generalizing p with
    | nil => simp
    | cons x xs ih =>
      rw [List.foldl_cons,ih,List.length_cons,Nat.pow_succ,Nat.mul_assoc]
      simp [adjoin,Nat.two_mul]
  simp [points,aux]

theorem points_span (b : Array Nat) (v : Nat) :
    v ∈ points (basisOf b) ↔ reduce (basisOf b) v = 0 := by
  rw [points_correct,basis_correct,basisOf,← Array.foldl_toList,fold_correct]
  constructor
  · rintro ⟨z,h,e⟩
    have t := congrArg (fun a => a ^^^ z) (show v ^^^ z = 0 from e)
    have eq : v=z := by simpa [Nat.xor_assoc] using t
    rwa [eq]
  · exact fun h => ⟨v,h,Nat.xor_self _⟩
end Fourteen.Search
