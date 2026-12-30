import Binary425Exact.LineEnum
import Binary425Exact.LineBudget

/-!
# Reduction to one set of thirty-one projections

Of the five masks left after the least-pair reduction, four violate
output spanning. The remaining mask specifies all 31 projections.
-/

set_option autoImplicit false
noncomputable section
namespace LineReduction425
open Module Projection425 ColumnProjection425 FortyCode425 FortyReduction425
open FortyCount425 FortyPlane425 FortyPerm425 LinePlans425 LineEnum425 LineBudget425

open Forty425 (Index point)

theorem follow (D l : List Index) (d : List Index) (n : ℕ) (sub : D.Sublist l)
    (size : D.length ≤ n) (h : visit l n d = true) : test (D.reverse ++ d) = true := by
  induction sub generalizing d n with
  | slnil =>
    cases n <;> simpa [visit] using h
  | cons a _ ih =>
    cases n with
    | zero =>
      simp at size
      subst_vars
      simpa [visit] using h
    | succ n =>
      rw [visit,Bool.and_eq_true] at h
      exact ih d _ size h.2
  | cons_cons a _ ih =>
    cases n with
    | zero => simp at size
    | succ n =>
      rw [visit,Bool.and_eq_true] at h
      simp only [List.reverse_cons,List.append_assoc,List.singleton_append]
      exact ih _ _ (by simpa using size) h.1

theorem bit (l : List Index) (i : Index) :
    (bits l).testBit i.val = true ↔ i ∈ l := by
  induction l with
  | nil => simp [bits]
  | cons j l ih =>
    simp only [bits,Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq,
      ih,List.mem_cons,Fin.val_inj,eq_comm (a:=j)]

theorem perm_test {l r : List Index} (p : l.Perm r) : test l = test r := by
  have e : bits l = bits r := by
    induction p with
    | nil => rfl
    | cons i _ h => rw [bits,bits,h]
    | swap i j l => simp only [bits,← Nat.or_assoc,Nat.or_comm (2 ^ i.val) (2 ^ j.val)]
    | trans _ _ h k => exact h.trans k
  unfold test
  simp only [e,p.length_eq,(p.filter (gain (bits r))).length_eq]

def finalMask : ℕ := 0x27f01
def keep := Finset.univ.filter fun i : Index => finalMask.testBit i.val = false
theorem amount : keep.card = 31 := by decide +kernel

def tests : List (ℕ × FortyParity425.Test) := [
  (0x69,(0,[(0,1),(1,1),(2,1),(3,1)],[])),
  (0x99,(0,[(0,1),(1,1),(2,1)],[])),
  (0xa5,(0,[(0,1),(1,1),(3,1)],[])),
  (0x804009,(12,[(0,3),(1,3),(2,3),(3,0),(3,1),(3,2)],[0,9]))]

set_option maxHeartbeats 90000000 in
theorem checked_tests : blocked.all (fun x => tests.any fun p =>
    p.1 == x && FortyParity425.test (0x3f00 ||| x) p.2) = true := by decide +kernel

variable {n : ℕ} {W : Space} {b : Fin n → Z × D} {f : Fin n → Index}

theorem outside (w : Witness 1 0x3f00 n W b f) (i : Index) :
    (0x3f00 ||| bits (holes (chosen f))).testBit i.val = false ↔ i ∈ chosen f := by
  rw [Nat.testBit_or,Bool.or_eq_false_iff,← available]
  have e := bit (holes (chosen f)) i
  rw [← List.mem_toFinset,list_eq,Finset.mem_sdiff] at e
  have q : i ∈ chosen f → i ∈ allowed := fun m => subset w m
  grind

theorem retained (eight : NoEight) (seven : NoSmallThirteen) (six : NoDirectFourteen)
    (w : Witness 1 0x3f00 n W b f) (check : test (holes (chosen f)) = true) :
    bits (holes (chosen f)) ∈ LineEnum425.residual := by
  let l := holes (chosen f)
  have h : test l = true := check
  have a : ∀ i ∈ allowed, (bits l).testBit i.val = false → i ∈ chosen f := by
    intro i m r
    rw [← outside w,Nat.testBit_or,(available i).mp m,r]
    rfl
  have k : (l.filter (gain (bits l))).length ≤ 1 := at_most_one eight seven six w _ a
  have low : 2 ≤ l.length := (len w).1
  simp only [test,
    Bool.or_eq_true,decide_eq_true_eq,List.contains_iff_mem] at h
  rcases h with ((small|many)|yes)|u
  · omega
  · omega
  · exact yes
  have v := List.all_eq_true.mp checked_tests _ u
  simp only [List.any_eq_true,Bool.and_eq_true,beq_iff_eq] at v
  obtain ⟨c,_,_,t⟩ := v
  have p : FortyOutput425.spans f := by
    intro M
    rw [show point ∘ f = all4 takeFour ∘ b from funext w.projected,FifthBasis425.projected_span w.full]
    exact ⟨Submodule.mem_top,Submodule.zero_mem _⟩
  exact (FortyParity425.obstruct (f:=f) (fun i =>
    (outside w (f i)).mpr (selected.mpr (Set.mem_range_self i))) c.2 t p).elim

def Last := ∃ (n : ℕ) (W : Space) (b : Fin n → Z × D) (f : Fin n → Index),
  Witness 1 0x3f00 n W b f ∧ chosen f = keep

theorem reduce (eight : NoEight) (seven : NoSmallThirteen) (six : NoDirectFourteen)
    (w : Witness 1 0x3f00 n W b f) (check : test (holes (chosen f)) = true) : Last := by
  have u := retained eight seven six w check
  simp only [LineEnum425.residual,List.mem_singleton] at u
  refine ⟨n,W,b,f,w,?_⟩
  ext i
  rw [keep,Finset.mem_filter,and_iff_right (Finset.mem_univ _),← outside w,u]
  rfl

end LineReduction425
end
