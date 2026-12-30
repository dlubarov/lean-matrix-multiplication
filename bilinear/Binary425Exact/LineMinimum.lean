import Binary425Exact.LineReduction
import Binary425Exact.LineCompletions

/-!
# Least pair of omissions

Minimize the score over all witnesses and ordered pairs of holes.
The seven certified changes of coordinates suffice to restrict this
pair to a list of 25. Enumerate up to two further holes after the pair.
-/

set_option autoImplicit false
noncomputable section
namespace LineMinimum425
open Module Projection425 FortyCode425 FortyTypes425 FortyReduction425
open FortyCount425 FortyPlane425 FortyPerm425 LinePlans425 LineEnum425 LineBudget425
open Forty425 (Index)
open LineReduction425 (follow perm_test)

def Miss (S : Finset Index) (i : Index) := i ∈ allowed ∧ i ∉ S

def Attained (s : ℕ) :=
  ∃ (n : ℕ) (W : Space) (b : Fin n → Z × D) (f : Fin n → Index),
    Witness 1 0x3f00 n W b f ∧ ∃ i j, Miss (chosen f) i ∧ Miss (chosen f) j ∧
    i ≠ j ∧ score i j = s

variable {n : ℕ} {W : Space} {b : Fin n → Z × D} {f : Fin n → Index}
  {i j : Index}

theorem exists_score (h : Extension 1 0x3f00) : ∃ s, Attained s := by
  obtain ⟨n,W,b,f,w⟩ := h
  have low : 1 < (allowed \ chosen f).card := by
    rw [← list_eq,List.toFinset_card_of_nodup (nodup _)]
    exact (len w).1
  obtain ⟨i,u,j,v,d⟩ := Finset.one_lt_card.mp low
  exact ⟨_,n,W,b,f,w,i,j,Finset.mem_sdiff.mp u,Finset.mem_sdiff.mp v,d,rfl⟩

theorem move_score (w : Witness 1 0x3f00 n W b f)
    (mi : Miss (chosen f) i) (mj : Miss (chosen f) j) (d : i ≠ j)
    {p : Word} (m : p ∈ moves) : Attained (score (run p i) (run p j)) := by
  have e (k : Index) : (0x3f00 : ℕ).testBit (run p k).val = (0x3f00 : ℕ).testBit k.val :=
    beq_iff_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp preserves p m) k
      (List.mem_finRange _))
  have a : avoids (run p ∘ f) 0x3f00 := fun l => (e _).trans (w.allowed l)
  obtain ⟨U,c,v⟩ := FortyOrbit425.move w p a
  have h (k : Index) (t : Miss (chosen f) k) : Miss (chosen (run p ∘ f)) (run p k) := by
    refine ⟨(available _).mpr ((e k).trans ((available _).mp t.1)),?_⟩
    intro l
    obtain ⟨z,r⟩ := selected.mp l
    exact t.2 (selected.mpr ⟨z,run_injective p r⟩)
  exact ⟨n,U,c,_,v,_,_,h i mi,h j mj,(run_injective p).ne d,rfl⟩

def Minimal (i j : Index) := ∀ r, Attained r → score i j ≤ r

theorem seed (w : Witness 1 0x3f00 n W b f)
    (mi : Miss (chosen f) i) (mj : Miss (chosen f) j) (d : i ≠ j)
    (min : Minimal i j) (ord : key i < key j) (u : kind j ≠ 3) : (i,j) ∈ seeds := by
  rcases normalize i j mi.1 mj.1 ord u with ok|better
  · exact ok
  obtain ⟨p,m,a⟩ := List.any_eq_true.mp better
  have b := min _ (move_score w mi mj d m)
  have c := min _ (move_score w mj mi d.symm m)
  simp only [LineEnum425.better,Bool.or_eq_true,decide_eq_true_eq] at a
  omega

theorem unique_key : Function.Injective key := by
  exact show ∀ i j, key i = key j → i = j by decide +kernel

theorem edges_first : ∀ i j, key i < key j → kind j = 3 → kind i = 3 := by decide +kernel

theorem at_most_one_edge (eight : NoEight) (seven : NoSmallThirteen) (six : NoDirectFourteen)
    (w : Witness 1 0x3f00 n W b f) (mi : Miss (chosen f) i) (mj : Miss (chosen f) j)
    (d : i ≠ j) (a : kind i = 3) (c : kind j = 3) : False := by
  have z := LineBudget425.extra eight seven six w (insert i (insert j (chosen f)))
    (Finset.insert_subset mi.1 (Finset.insert_subset mj.1 (subset w))) (by
      intro k m
      simp only [Finset.mem_insert] at m
      rcases m with rfl|rfl|m
      · exact .inl a
      · exact .inl c
      exact LineRecover425.selected_paid (LineRecover425.covers w) m)
  rw [Finset.card_insert_of_notMem (by simp [d,mi.2]),Finset.card_insert_of_notMem mj.2,
    card w.distinct] at z
  omega

theorem complete (w : Witness 1 0x3f00 n W b f)
    (mi : Miss (chosen f) i) (mj : Miss (chosen f) j) (d : i ≠ j)
    (min : Minimal i j) (p : (i,j) ∈ seeds) : test (holes (chosen f)) = true := by
  let D := (LineEnum425.tail j).filter (fun k => k ∉ chosen f)
  have eq (k) : k ∈ D ↔ Miss (chosen f) k ∧ key j < key k := by
    simp [D,LineEnum425.tail,Miss,allowed,and_assoc,and_comm]
  have low (k : Index) (m : Miss (chosen f) k) (ni : k ≠ i) (nj : k ≠ j) : key j < key k := by
    have c := min _ ⟨n,W,b,f,w,i,k,mi,m,ni.symm,rfl⟩
    have ne := unique_key.ne nj
    unfold score at c
    omega
  have nd : (D.reverse ++ [i,j]).Nodup := by
    have dn : D.Nodup := (counts.2.2.filter _).filter _
    have l : i ∉ D := fun h => by
      have h' := (eq _).mp h
      have c := min _ ⟨n,W,b,f,w,j,i,mj,mi,d.symm,rfl⟩
      unfold score at c
      omega
    have r : j ∉ D := fun h => lt_irrefl _ ((eq _).mp h).2
    simp [List.nodup_append,dn,d]
    exact fun _ m => ⟨fun h => l (h ▸ m),fun h => r (h ▸ m)⟩
  have perm : (holes (chosen f)).Perm (D.reverse ++ [i,j]) := by
    rw [List.perm_ext_iff_of_nodup (nodup _) nd]
    intro k
    rw [← List.mem_toFinset,list_eq,Finset.mem_sdiff]
    change Miss _ k ↔ _
    rw [List.mem_append,List.mem_reverse,eq]
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    grind
  have l : D.length ≤ 2 := by
    have t := perm.length_eq
    rw [List.length_append,List.length_reverse] at t
    have h := (len w).2
    simp only [List.length_cons,List.length_nil] at t
    omega
  rw [perm_test perm]
  exact follow D _ _ _ List.filter_sublist l (List.all_eq_true.mp checked _ p)

theorem reduce (eight : NoEight) (seven : NoSmallThirteen) (six : NoDirectFourteen)
    (h : Extension 1 0x3f00) : LineReduction425.Last := by
  classical
  have ex := exists_score h
  obtain ⟨n,W,b,f,w,i,j,mi,mj,d,t⟩ := Nat.find_spec ex
  have l : Minimal i j := fun _ a => t.le.trans (Nat.find_min' ex a)
  have o : key i < key j := by
    have m := l _ ⟨n,W,b,f,w,j,i,mj,mi,d.symm,rfl⟩
    have ne := unique_key.ne d
    unfold score at m
    omega
  have u : kind j ≠ 3 := fun a =>
    at_most_one_edge eight seven six w mi mj d (edges_first i j o a) a
  exact LineReduction425.reduce eight seven six w
    (complete w mi mj d l (seed w mi mj d l o u))

end LineMinimum425
end
