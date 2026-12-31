import Binary425Exact.PlaneFrame

/-!
# Restricting the possible fifth rectangles

Each of the four triples in a maximum quadruple can be joined to
any new rectangle. The resulting rank cannot exceed the maximum.
Intersect these restrictions with the six tests for a private form.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace PlanePairs425
open Module Projection425 Rectangles425

structure Limit where
  base : List Code
  extra : List ℕ
  basis : ℕ
  forms : List ℕ

def Limit.valid (u : Limit) (s : List Code) :=
  u.base.length == 3 && decide u.base.Nodup && u.base.all s.contains &&
  generate 24 u.base u.extra u.basis &&
  u.forms.all fun a => clears u.base (indices a)

def choices : List (List ℕ) :=
  [[1],[2],[4],[8],[1,2],[1,4],[1,8],[2,4],[2,8],[4,8],
   [1,2,4],[1,2,8],[1,4,8],[2,4,8],[1,2,4,8]]

def Limit.bar (m : ℕ) (u : Limit) :=
  unionBits (gain u.forms) (choices.filter fun g => m + u.extra.length < 20 + g.length)

structure Fits (t : Index → Code) (m : ℕ) (s : List Code) : Prop where
  good : Arrangement t
  bound : Cap t m
  mem : ∀ p ∈ s, p ∈ Set.range t

variable {t : Index → Code} {s : List Code} {m : ℕ} {p : Code}

theorem Fits.possible (h : Fits t m s) : Possible s := ⟨t,h.good,h.mem⟩

theorem Fits.cons (h : Fits t m s) (b : p ∈ Set.range t) : Fits t m (p :: s) :=
  ⟨h.good,h.bound,by
    intro a e
    rcases List.mem_cons.mp e with rfl|e
    · exact b
    exact h.mem _ e⟩

theorem in_legal (h : Arrangement t) (u : p ∈ Set.range t) : Legal p := by
  obtain ⟨j,rfl⟩ := u
  exact h.1 _

theorem Limit.bar_sound {u : Limit} (h : Fits t m s) (v : u.valid s = true)
    (b : p ∈ Set.range t) (e : p ∉ s) : (u.bar m).testBit (location p) = false := by
  simp only [valid,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,List.all_eq_true,
    List.contains_iff_mem] at v
  obtain ⟨⟨⟨⟨n,d⟩,sub⟩,g⟩,c⟩ := v
  have leg : ∀ q ∈ u.base, Legal q := fun q a => in_legal h.good (h.mem _ (sub q a))
  have l := span_bound leg g
  have hi : rank (p :: u.base) ≤ m := by
    refine h.bound _ (by simp [n]) (List.nodup_cons.mpr ⟨fun a => e (sub _ a),d⟩) ?_
    intro q a
    rcases List.mem_cons.mp a with rfl|a
    · exact b
    exact h.mem _ (sub q a)
  apply Bool.eq_false_iff.mpr
  intro r
  obtain ⟨x,y,z⟩ := unionBits_mem r
  have j := gain_sound (in_legal h.good b) (s := u.base)
    (fun a w => clears_sound leg (c a w)) z
  have k := of_decide_eq_true (List.mem_filter.mp y).2
  omega

theorem Fits.free (h : Fits t m s) (b : p ∈ Set.range t) (e : p ∉ s) :
    Free (spanOf s) (decode p) := by
  obtain ⟨j,rfl⟩ := b
  obtain ⟨φ,z,d⟩ := h.good.2 j
  refine (free_iff ..).mpr ⟨φ,(vanishes_iff ..).mpr ?_,z⟩
  intro q a
  obtain ⟨k,rfl⟩ := h.mem q a
  exact d k (fun y => e (y ▸ a))

structure Screen where
  frame : Frame
  cap : ℕ
  triples : List Limit

def Screen.bits (u : Screen) :=
  let f := freeBits u.frame.forms
  f ^^^ (f &&& unionBits (Limit.bar u.cap) u.triples)

def Screen.check (u : Screen) (s xs : List Code) :=
  s.length == 4 && u.cap + u.frame.forms.length == 20 &&
  u.frame.check s && u.triples.all (fun g => g.valid s) && xs.all allowed &&
  (u.bits &&& locations xs) == u.bits

open scoped Classical in
noncomputable def hits (t : Index → Code) (xs : List Code) :=
  xs.filter fun p => decide (p ∈ Set.range t)

theorem hits_mem {xs : List Code} : p ∈ hits t xs ↔ p ∈ xs ∧ p ∈ Set.range t := by
  simp [hits]

theorem Screen.sound {u : Screen} {xs : List Code} (a : Peak s) (z : u.check s xs = true) :
    ∃ t, Fits t u.cap s ∧ 4 ≤ (hits t xs).length := by
  obtain ⟨t,j,k,d⟩ := a
  simp only [check,Bool.and_eq_true,beq_iff_eq,List.all_eq_true] at z
  obtain ⟨⟨⟨⟨⟨sz,n⟩,c⟩,v⟩,x⟩,y⟩ := z
  have f := Frame.check_sound (legal_of_possible ⟨t,j,d⟩) c
  have r : rank s = u.cap := Nat.add_right_cancel (f.1.trans n.symm)
  rw [r] at k
  have a : Fits t u.cap s := ⟨j,k,d⟩
  have cover (p : Code) (b : p ∈ Set.range t) (e : p ∉ s) : p ∈ xs := by
    have h := in_legal j b
    have l := f.free h (a.free b e)
    have off : (unionBits (Limit.bar u.cap) u.triples).testBit (location p) = false := by
      apply Bool.eq_false_iff.mpr
      intro q
      obtain ⟨w,o,g⟩ := unionBits_mem q
      exact Bool.false_ne_true ((Limit.bar_sound a (v w o) b e).symm.trans g)
    have one : u.bits.testBit (location p) = true := by
      simp [bits,Nat.testBit_xor,Nat.testBit_and,l,off]
    apply listed _ h
    · simpa only [Nat.testBit_and,one,Bool.true_and] using
        congrArg (fun w => w.testBit (location p)) y
    intro q w
    have i := x q w
    rwa [allowed,Bool.and_eq_true,← valid_iff,← valid_iff] at i
  refine ⟨t,a,?_⟩
  obtain ⟨i,q⟩ := four_more j sz.le
  let g : Fin 4 → {p // p ∈ (hits t xs).toFinset} := fun b =>
    ⟨t (i b),List.mem_toFinset.mpr (hits_mem.mpr
      ⟨cover _ ⟨i b,rfl⟩ (q b),i b,rfl⟩)⟩
  have gi : Function.Injective g := fun _ _ eq =>
    i.injective (inj j (congrArg Subtype.val eq))
  have l := Fintype.card_le_of_injective g gi
  rw [Fintype.card_fin,Fintype.card_coe] at l
  exact l.trans (List.toFinset_card_le _)

end PlanePairs425
end
