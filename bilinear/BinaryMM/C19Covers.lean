import BinaryMM.C18Seven

/-!
# 19. The covering argument
-/

set_option autoImplicit false

-- PencilCoordinateSteps
/-! All future extensions of a relation space must lead to one of the 24 pencil orbits. -/
noncomputable section
namespace Audit43.Binary.Eight.Light.Coordinates
open Module Expansion Costing Twenty Nineteen Eighteen TwentyOne TwentyTwo TwentyThree Square Fixed
open scoped Classical
open Geo RowEnd Coverage

/-- One column adds one equation on the relations. Every extension to four columns
must end at a relation space supplied by the representative table. -/
def orbit_Complete : ℕ → (Six → Prop) → Prop
  | 0, R => ∃ a b : Geo.D Box, orbit_Suitable a b ∧ ∀ x, x ∈ relation a b ↔ R x
  | n+1, R => ∀ l : Geo.D Six, orbit_Complete n (fun x => R x ∧ l x = 0)

theorem orbit_complete_twist {n : ℕ} {R : Six → Prop} (e : Block.Trip ≃ₗ[F] Block.Trip)
    (i j : Pick) (h : i ≠ j) (p : orbit_Complete n R) :
    orbit_Complete n (fun x => R (twist e i j x)) := by
  induction n generalizing R with
  | zero =>
    rw [orbit_Complete] at p ⊢
    obtain ⟨a,b,s,m⟩ := p
    obtain ⟨c,d,_,t⟩ := twist_equations a b e i j h
    exact ⟨c,d,orbit_suitable_twist a b c d e i j h s t,fun x => (t x).trans (m _)⟩
  | succ n ih =>
    rw [orbit_Complete] at p ⊢
    intro l
    let u := LinearEquiv.ofBijective (twistL e i j) (twist_bijective e i j h)
    have q := ih (p (l.comp u.symm.toLinearMap))
    have undoL (x : Six) : (l.comp u.symm.toLinearMap) (twist e i j x) = l x :=
      congrArg l (u.symm_apply_apply x)
    simpa only [undoL] using q

theorem orbit_complete_cover (h : orbit_Complete 4 (fun _ => True)) : EveryOrbit := by
  apply orbit_cover_of_pencils
  intro a b na nb ne
  let f := (pull a).coprod (pull b)
  let l : Fin 4 → Geo.D Six := fun j => (LinearMap.proj j).comp f
  simp only [orbit_Complete] at h
  obtain ⟨c,d,s,t⟩ := h (l 0) (l 1) (l 2) (l 3)
  have same : relation c d = relation a b := by
    apply Submodule.ext
    intro x
    rw [t]
    change ((((True ∧ f x 0 = 0) ∧ f x 1 = 0) ∧ f x 2 = 0) ∧ f x 3 = 0) ↔ x ∈ f.ker
    rw [LinearMap.mem_ker]
    constructor
    · rintro ⟨⟨⟨⟨_,z⟩,o⟩,w⟩,r⟩
      funext j
      fin_cases j
      · exact z
      · exact o
      · exact w
      · exact r
    intro k
    simp [k]
  exact orbit_suitable_twist c d a b (LinearEquiv.refl F Block.Trip) .x .y
    (by decide) s (fun x => by rw [same]; rfl) na nb ne

theorem orbit_panel_motion {s t : Pencil} {m n : ℕ} {g : Motion}
    (ok : g.ok = true) (w : cut s m = g.out t) (h : orbit_Complete n t.rel) :
    orbit_Complete n (fun x => s.rel x ∧ sixBit m x = 0) := by
  obtain ⟨i,j⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨e,b⟩ := panel_change (eq_of_beq j)
  have eq : (fun x => s.rel x ∧ sixBit m x = 0) = fun x => t.rel (twist e g.i g.j x) := by
    funext x
    apply propext
    rw [← panel_cut,w,Motion.out,panel_relation,panel_act,panel_act,panel_pick,panel_pick,b,b]
    rfl
  rw [eq]
  exact orbit_complete_twist e g.i g.j (of_decide_eq_true i) h

def orbit_Reached (n : ℕ) (ts : List Pencil) := ∀ t ∈ ts, orbit_Complete n t.rel

theorem orbit_target_reached {ts : List Pencil} {n : ℕ}
    (hn : orbit_Complete n emptyPencil.rel) (h : orbit_Reached n ts) (i : ℕ) :
    orbit_Complete n (target ts i).rel := by
  unfold target
  cases eq : ts[i]? with
  | none => exact hn
  | some t =>
    obtain ⟨k,rfl⟩ := List.getElem?_eq_some_iff.mp eq
    exact h _ (List.getElem_mem k)

theorem orbit_witnesses_ok {s : Pencil} {ts : List Pencil} {n : ℕ}
    (hn : orbit_Complete n emptyPencil.rel) (h : orbit_Reached n ts)
    {ms : List ℕ} {es : List (ℕ × Motion)} (check : witnesses s ts ms es = true) :
    ∀ m ∈ ms, orbit_Complete n (fun x => s.rel x ∧ sixBit m x = 0) := by
  induction ms generalizing es with
  | nil => simp
  | cons a ms ih =>
    cases es with
    | nil => simp [witnesses] at check
    | cons e es =>
      obtain ⟨i,g⟩ := e
      simp only [witnesses,Bool.and_eq_true,beq_iff_eq] at check
      intro m hm
      rcases List.mem_cons.mp hm with rfl|u
      · exact orbit_panel_motion check.1.1 check.1.2 (orbit_target_reached hn h i)
      exact ih check.2 _ u

theorem orbit_pencil_step {s : Pencil} {ts : List Pencil} {n : ℕ}
    (hn : orbit_Complete n emptyPencil.rel) (h : orbit_Reached n ts)
    (es : List (ℕ × Motion)) (check : witnesses s ts (List.range 64) es = true) :
    orbit_Complete (n+1) s.rel := by
  rw [orbit_Complete]
  intro l
  obtain ⟨m,u,rfl⟩ := all_six_bits l
  exact orbit_witnesses_ok hn h check m u

theorem orbit_pencil_cons {n : ℕ} {t : Pencil} {ts : List Pencil}
    (p : orbit_Complete n t.rel) (r : orbit_Reached n ts) : orbit_Reached n (t :: ts) := by
  intro s m
  rcases List.mem_cons.mp m with rfl|a
  · exact p
  exact r s a

theorem orbit_pencil_nil (n : ℕ) : orbit_Reached n [] := by intro s h; contradiction

theorem orbit_pencil_end {s : Pencil} (a : orbit_Suitable s.left s.right) : orbit_Complete 0 s.rel :=
  ⟨s.left,s.right,a,fun _ => Iff.rfl⟩

end Audit43.Binary.Eight.Light.Coordinates
end

-- PencilCoordinates
/-! The same one-column extension witnesses verify all 24 coordinate orbits, including the two ruling types. -/
noncomputable section
namespace Audit43.Binary.Eight.Light
open Module Expansion Costing Twenty Nineteen Eighteen TwentyOne TwentyTwo TwentyThree Square Fixed
open scoped Classical
open Geo RowEnd Coverage

namespace Coordinates

theorem orbit_reached_take {n : ℕ} {ts : List Pencil} (k : ℕ) (h : orbit_Reached n ts) :
    orbit_Reached n (ts.take k) :=
  fun t m => h t (List.mem_of_mem_take m)

theorem orbit_advance0 {n : ℕ} (h : orbit_Reached n [pencil0,pencil25,pencil2]) :
    orbit_Reached (n+1) [pencil0] := by
  have z := h pencil0 (List.mem_cons_self ..)
  refine orbit_pencil_cons (orbit_pencil_step z h branch0 checkBranch0) ?_
  exact orbit_pencil_nil _

theorem orbit_advance1 {n : ℕ} (h : orbit_Reached n [pencil0,pencil25,pencil2,pencil26,pencil1,pencil3,pencil4,pencil6,pencil10,pencil14]) :
    orbit_Reached (n+1) [pencil0,pencil25,pencil2] := by
  have z := h pencil0 (List.mem_cons_self ..)
  refine orbit_pencil_cons (orbit_pencil_step z (orbit_reached_take 3 h) branch0 checkBranch0) ?_
  refine orbit_pencil_cons (orbit_pencil_step z h branch25 checkBranch25) ?_
  refine orbit_pencil_cons (orbit_pencil_step z h branch2 checkBranch2) ?_
  exact orbit_pencil_nil _

theorem orbit_advance2 {n : ℕ} (h : orbit_Reached n [pencil0,pencil25,pencil2,pencil26,pencil1,pencil3,pencil4,pencil6,pencil10,pencil14,pencil27,pencil5,
    pencil7,pencil8,pencil11,pencil13,pencil15,pencil16,pencil18,pencil20,pencil23]) :
    orbit_Reached (n+1) [pencil0,pencil25,pencil2,pencil26,pencil1,pencil3,pencil4,pencil6,pencil10,pencil14] := by
  have z := h pencil0 (List.mem_cons_self ..)
  refine orbit_pencil_cons (orbit_pencil_step z (orbit_reached_take 3 h) branch0 checkBranch0) ?_
  refine orbit_pencil_cons (orbit_pencil_step z (orbit_reached_take 10 h) branch25 checkBranch25) ?_
  refine orbit_pencil_cons (orbit_pencil_step z (orbit_reached_take 10 h) branch2 checkBranch2) ?_
  refine orbit_pencil_cons (orbit_pencil_step z h branch26 checkBranch26) ?_
  refine orbit_pencil_cons (orbit_pencil_step z h branch1 checkBranch1) ?_
  refine orbit_pencil_cons (orbit_pencil_step z h branch3 checkBranch3) ?_
  refine orbit_pencil_cons (orbit_pencil_step z h branch4 checkBranch4) ?_
  refine orbit_pencil_cons (orbit_pencil_step z h branch6 checkBranch6) ?_
  refine orbit_pencil_cons (orbit_pencil_step z h branch10 checkBranch10) ?_
  refine orbit_pencil_cons (orbit_pencil_step z h branch14 checkBranch14) ?_
  exact orbit_pencil_nil _

theorem orbit_advance3 {n : ℕ} (h : orbit_Reached n [pencil0,pencil25,pencil2,pencil26,pencil1,pencil3,pencil4,pencil6,pencil10,pencil14,pencil27,pencil5,
    pencil7,pencil8,pencil11,pencil13,pencil15,pencil16,pencil18,pencil20,pencil23,pencil9,pencil12,pencil17,
    pencil19,pencil21,pencil22,pencil24]) :
    orbit_Reached (n+1) [pencil0,pencil25,pencil2,pencil26,pencil1,pencil3,pencil4,pencil6,pencil10,pencil14,pencil27,pencil5,
    pencil7,pencil8,pencil11,pencil13,pencil15,pencil16,pencil18,pencil20,pencil23] := by
  have z := h pencil0 (List.mem_cons_self ..)
  refine orbit_pencil_cons (orbit_pencil_step z (orbit_reached_take 3 h) branch0 checkBranch0) ?_
  refine orbit_pencil_cons (orbit_pencil_step z (orbit_reached_take 10 h) branch25 checkBranch25) ?_
  refine orbit_pencil_cons (orbit_pencil_step z (orbit_reached_take 10 h) branch2 checkBranch2) ?_
  refine orbit_pencil_cons (orbit_pencil_step z (orbit_reached_take 21 h) branch26 checkBranch26) ?_
  refine orbit_pencil_cons (orbit_pencil_step z (orbit_reached_take 21 h) branch1 checkBranch1) ?_
  refine orbit_pencil_cons (orbit_pencil_step z (orbit_reached_take 21 h) branch3 checkBranch3) ?_
  refine orbit_pencil_cons (orbit_pencil_step z (orbit_reached_take 21 h) branch4 checkBranch4) ?_
  refine orbit_pencil_cons (orbit_pencil_step z (orbit_reached_take 21 h) branch6 checkBranch6) ?_
  refine orbit_pencil_cons (orbit_pencil_step z (orbit_reached_take 21 h) branch10 checkBranch10) ?_
  refine orbit_pencil_cons (orbit_pencil_step z (orbit_reached_take 21 h) branch14 checkBranch14) ?_
  refine orbit_pencil_cons (orbit_pencil_step z h branch27 checkBranch27) ?_
  refine orbit_pencil_cons (orbit_pencil_step z h branch5 checkBranch5) ?_
  refine orbit_pencil_cons (orbit_pencil_step z h branch7 checkBranch7) ?_
  refine orbit_pencil_cons (orbit_pencil_step z h branch8 checkBranch8) ?_
  refine orbit_pencil_cons (orbit_pencil_step z h branch11 checkBranch11) ?_
  refine orbit_pencil_cons (orbit_pencil_step z h branch13 checkBranch13) ?_
  refine orbit_pencil_cons (orbit_pencil_step z h branch15 checkBranch15) ?_
  refine orbit_pencil_cons (orbit_pencil_step z h branch16 checkBranch16) ?_
  refine orbit_pencil_cons (orbit_pencil_step z h branch18 checkBranch18) ?_
  refine orbit_pencil_cons (orbit_pencil_step z h branch20 checkBranch20) ?_
  refine orbit_pencil_cons (orbit_pencil_step z h branch23 checkBranch23) ?_
  exact orbit_pencil_nil _

theorem orbit_end {s : Pencil} (m : s ∈ pencils24) : orbit_Complete 0 s.rel :=
  orbit_pencil_end (fun _ _ _ => InOrbit.refl m)

theorem orbit_start_table : orbit_Reached 0 [pencil0,pencil25,pencil2,pencil26,pencil1,pencil3,pencil4,pencil6,pencil10,pencil14,pencil27,pencil5,
    pencil7,pencil8,pencil11,pencil13,pencil15,pencil16,pencil18,pencil20,pencil23,pencil9,pencil12,pencil17,
    pencil19,pencil21,pencil22,pencil24] := by
  refine orbit_pencil_cons (orbit_pencil_end (s := pencil0) (orbit_pencil_right_zero _ (by decide))) ?_
  refine orbit_pencil_cons (orbit_pencil_end (s := pencil25) (orbit_pencil_right_zero _ (by decide))) ?_
  refine orbit_pencil_cons (orbit_end (s := pencil2) (List.mem_iff_getElem.mpr ⟨1,by decide,rfl⟩)) ?_
  refine orbit_pencil_cons (orbit_pencil_end (s := pencil26) (orbit_pencil_right_zero _ (by decide))) ?_
  refine orbit_pencil_cons (orbit_end (s := pencil1) (List.mem_iff_getElem.mpr ⟨0,by decide,rfl⟩)) ?_
  refine orbit_pencil_cons (orbit_end (s := pencil3) (List.mem_iff_getElem.mpr ⟨2,by decide,rfl⟩)) ?_
  refine orbit_pencil_cons (orbit_end (s := pencil4) (List.mem_iff_getElem.mpr ⟨3,by decide,rfl⟩)) ?_
  refine orbit_pencil_cons (orbit_end (s := pencil6) (List.mem_iff_getElem.mpr ⟨5,by decide,rfl⟩)) ?_
  refine orbit_pencil_cons (orbit_end (s := pencil10) (List.mem_iff_getElem.mpr ⟨9,by decide,rfl⟩)) ?_
  refine orbit_pencil_cons (orbit_end (s := pencil14) (List.mem_iff_getElem.mpr ⟨13,by decide,rfl⟩)) ?_
  refine orbit_pencil_cons (orbit_pencil_end (s := pencil27) (orbit_pencil_right_zero _ (by decide))) ?_
  refine orbit_pencil_cons (orbit_end (s := pencil5) (List.mem_iff_getElem.mpr ⟨4,by decide,rfl⟩)) ?_
  refine orbit_pencil_cons (orbit_end (s := pencil7) (List.mem_iff_getElem.mpr ⟨6,by decide,rfl⟩)) ?_
  refine orbit_pencil_cons (orbit_end (s := pencil8) (List.mem_iff_getElem.mpr ⟨7,by decide,rfl⟩)) ?_
  refine orbit_pencil_cons (orbit_end (s := pencil11) (List.mem_iff_getElem.mpr ⟨10,by decide,rfl⟩)) ?_
  refine orbit_pencil_cons (orbit_end (s := pencil13) (List.mem_iff_getElem.mpr ⟨12,by decide,rfl⟩)) ?_
  refine orbit_pencil_cons (orbit_end (s := pencil15) (List.mem_iff_getElem.mpr ⟨14,by decide,rfl⟩)) ?_
  refine orbit_pencil_cons (orbit_end (s := pencil16) (List.mem_iff_getElem.mpr ⟨15,by decide,rfl⟩)) ?_
  refine orbit_pencil_cons (orbit_end (s := pencil18) (List.mem_iff_getElem.mpr ⟨17,by decide,rfl⟩)) ?_
  refine orbit_pencil_cons (orbit_end (s := pencil20) (List.mem_iff_getElem.mpr ⟨19,by decide,rfl⟩)) ?_
  refine orbit_pencil_cons (orbit_end (s := pencil23) (List.mem_iff_getElem.mpr ⟨22,by decide,rfl⟩)) ?_
  refine orbit_pencil_cons (orbit_end (s := pencil9) (List.mem_iff_getElem.mpr ⟨8,by decide,rfl⟩)) ?_
  refine orbit_pencil_cons (orbit_end (s := pencil12) (List.mem_iff_getElem.mpr ⟨11,by decide,rfl⟩)) ?_
  refine orbit_pencil_cons (orbit_end (s := pencil17) (List.mem_iff_getElem.mpr ⟨16,by decide,rfl⟩)) ?_
  refine orbit_pencil_cons (orbit_end (s := pencil19) (List.mem_iff_getElem.mpr ⟨18,by decide,rfl⟩)) ?_
  refine orbit_pencil_cons (orbit_end (s := pencil21) (List.mem_iff_getElem.mpr ⟨20,by decide,rfl⟩)) ?_
  refine orbit_pencil_cons (orbit_end (s := pencil22) (List.mem_iff_getElem.mpr ⟨21,by decide,rfl⟩)) ?_
  refine orbit_pencil_cons (orbit_end (s := pencil24) (List.mem_iff_getElem.mpr ⟨23,by decide,rfl⟩)) ?_
  exact orbit_pencil_nil _

theorem orbit_finite_of_list : EveryOrbit := by
  have h := orbit_advance0 (orbit_advance1 (orbit_advance2 (orbit_advance3 orbit_start_table)))
  have p := h pencil0 (List.mem_cons_self ..)
  have a : pencil0.rel = fun _ => True := by
    funext x
    apply propext
    rw [Pencil.rel,pencil_relation,iff_true]
    intro i
    have z : pencil0.col i = 0 := by fin_cases i <;> rfl
    rw [z]
    have b : rowBit 0 = 0 := by
      apply LinearMap.ext
      intro v
      rw [rowBit_apply,digit_zero,digit_zero,digit_zero]
      simp
    simp [sixBit,b]
  rw [a] at p
  exact orbit_complete_cover p
end Coordinates

theorem every_orbit (E : Submodule F Box) (d : finrank F E = 10) : InOrbit E :=
  Coordinates.orbit_finite_of_list E d

theorem every_pencil (P : Submodule F Box → Prop)
    (stable : ∀ A : Submodule F Box, P A →
      ∀ (e : Box ≃ₗ[F] Box) (C : V ≃ₗ[F] V) (D : Block.Trip ≃ₗ[F] Block.Trip),
        (∀ x : Box, e x = D.toLinearMap.comp (x.comp C.toLinearMap)) → P (A.map e.toLinearMap))
    (reps : ∀ s ∈ pencils24, P (s.left.ker ⊓ s.right.ker))
    (E : Submodule F Box) (d : finrank F E = 10) : P E := by
  obtain ⟨s,m,e,C,D,act,rfl⟩ := every_orbit E d
  exact stable _ (reps s m) e C D act

end Audit43.Binary.Eight.Light
end

noncomputable section
namespace Audit43.Binary.Eight.Global
open Module Expansion Costing Twenty Nineteen Eighteen TwentyOne TwentyTwo TwentyThree Square Fixed
open scoped Classical
open Geo RowEnd Light Finset

-- SevenEquations
/-! Average the two rectangular transforms over the five equations of a seven-space. -/
section
variable {X Y T : Type} [AddCommGroup X] [Module F X] [FiniteDimensional F X]
    [AddCommGroup Y] [Module F Y] [FiniteDimensional F Y]
    [AddCommGroup T] [Module F T]
    {E : Space}

private theorem orth_sum [Fintype T] (A : Submodule F T)
    [Fintype A.dualAnnihilator] (f : T → ℤ) :
    ∑ l : A.dualAnnihilator, walsh f l.val =
      Fintype.card A.dualAnnihilator * ∑ x : T, if x ∈ A then f x else 0 := by
  have s (x : T) : ∑ l : A.dualAnnihilator, sign (l.val x) =
      if x ∈ A then (Fintype.card A.dualAnnihilator : ℤ) else 0 := by
    let u : D A.dualAnnihilator := (Module.Dual.eval F T x).domRestrict A.dualAnnihilator
    have eq : u = 0 ↔ x ∈ A := by
      constructor
      · intro z
        rw [← Subspace.dualAnnihilator_dualCoannihilator_eq (W:=A),
          Submodule.mem_dualCoannihilator]
        exact fun l ml => DFunLike.congr_fun z ⟨l,ml⟩
      exact fun h => LinearMap.ext fun l =>
        (Submodule.mem_dualAnnihilator _).mp l.property x h
    change ∑ l, sign (u l) = _
    simp only [lin_sum (X:=A.dualAnnihilator) u,eq]
  unfold walsh
  rw [sum_comm,mul_sum]
  apply sum_congr rfl
  intro x _
  rw [← mul_sum,s]
  split <;> simp [mul_comm]

variable (W : Submodule F (D (MatL X Y))) [Fintype W]

def dualPoints (i : ℕ) := univ.filter fun l : W => rho (pull l.val) = i

omit [FiniteDimensional F Y] in
@[simp] theorem mem_dualPoints {l : W} {i : ℕ} :
    l ∈ dualPoints W i ↔ rho (pull l.val) = i := by simp [dualPoints]

omit [Fintype W] in
private theorem rect_terms [Fintype (MatL X Y)]
    (n : finrank F X = 4) (m : finrank F Y = 3) (l : W) :
    walsh (Geo.layer 1) l.val =
      -7 + (if l = 0 then 112 else 0) + 48 * Geo.layer 1 (pull l.val) + 16 * Geo.layer 2 (pull l.val) ∧
    walsh (Geo.layer 3) l.val =
      -8 + (if l = 0 then 2528 else 0) + (-160) * Geo.layer 1 (pull l.val) + 32 * Geo.layer 2 (pull l.val) := by
  obtain ⟨a,b⟩ := three_four l.val n m
  have z : dr l.val m.le = 0 ↔ l = 0 := (dr_zero _ _).trans ⟨fun e => Subtype.ext e,fun e => e.symm ▸ rfl⟩
  have r : rho (pull l.val) = (dr l.val m.le).val := rfl
  simp only [a,b,← z,Geo.layer,r]
  rcases four_ranks (dr l.val m.le) with v|v|v|v <;> rw [v] <;> decide

private theorem rect_sum [Fintype (MatL X Y)]
    (n : finrank F X = 4) (m : finrank F Y = 3) (size : Fintype.card W = 32) :
    ∑ l : W, walsh (Geo.layer 1) l.val =
      -112 + 48 * ((dualPoints W 1).card : ℤ) + 16 * (dualPoints W 2).card ∧
    ∑ l : W, walsh (Geo.layer 3) l.val =
      2272 + (-160) * ((dualPoints W 1).card : ℤ) + 32 * (dualPoints W 2).card := by
  have a := sum_congr (s₁:=univ) rfl (fun l _ => (rect_terms W n m l).1)
  have b := sum_congr (s₁:=univ) rfl (fun l _ => (rect_terms W n m l).2)
  rw [a,b]
  simp only [sum_add_distrib,sum_ite_eq',mem_univ,ite_true,← mul_sum,sum_const,
    nsmul_eq_mul,card_univ,size,Geo.layer,sum_boole,dualPoints]
  constructor <;> omega

variable (j : E →ₗ[F] MatL X Y)

omit [FiniteDimensional F X] [FiniteDimensional F Y] in
private theorem primal_sum [Fintype (MatL X Y)]
    (inj : Function.Injective j) (rank : ∀ x : E, rho (j x) = rk x.val) (i : ℕ) :
    ∑ x : MatL X Y, (if x ∈ j.range then Geo.layer i x else 0) = (pointCount E i : ℤ) := by
  obtain ⟨inst,_⟩ := binary_size E
  obtain ⟨inst',_⟩ := binary_size j.range
  rw [← sum_filter,sum_subtype (p:=fun x => x ∈ j.range) _ (fun _ => by simp)]
  rw [← Equiv.sum_comp (LinearEquiv.ofInjective j inj).toEquiv
    (fun z : j.range => Geo.layer i z.val)]
  change ∑ x : E, Geo.layer i (j x) = _
  have h : ∑ x : E, (if rk x.val = i then (1:ℤ) else 0) = (pointCount E i : ℤ) := by
    rw [← sum_subtype (p:=fun x => x ∈ E) (testSet E) (fun _ => mem_testSet)
      (fun x => if rk x = i then (1:ℤ) else 0),sum_boole]
    rfl
  simpa only [Geo.layer,rank] using h

theorem five_equations (n : finrank F X = 4) (m : finrank F Y = 3)
    (d : finrank F E = 7) (inj : Function.Injective j) :
    finrank F j.range.dualAnnihilator = 5 := by
  have z := Subspace.finrank_add_finrank_dualAnnihilator_eq j.range
  rw [LinearMap.finrank_range_of_inj inj,d,finrank_linearMap,n,m] at z
  omega

theorem dual_counts [Fintype j.range.dualAnnihilator]
    (n : finrank F X = 4) (m : finrank F Y = 3) (d : finrank F E = 7)
    (inj : Function.Injective j) (rank : ∀ x : E, rho (j x) = rk x.val) :
    let W := j.range.dualAnnihilator
    2 * pointCount E 1 + 7 = 3 * (dualPoints W 1).card + (dualPoints W 2).card ∧
    pointCount E 3 + 5 * (dualPoints W 1).card = 71 + (dualPoints W 2).card := by
  let W := j.range.dualAnnihilator
  obtain ⟨inst,_⟩ := binary_size (MatL X Y)
  have size : Fintype.card W = 32 := by rw [cardF,five_equations j n m d inj]; decide
  have a := orth_sum j.range (Geo.layer 1)
  have b := orth_sum j.range (Geo.layer 3)
  obtain ⟨p,q⟩ := rect_sum W n m size
  rw [p,primal_sum j inj rank,size] at a
  rw [q,primal_sum j inj rank,size] at b
  dsimp only [W] at a b
  constructor <;> omega
end

-- SevenAtoms
/-! A five-space of equations passing the rank test contains at least three atoms. -/
section
variable {X Y : Type} [AddCommGroup X] [Module F X] [FiniteDimensional F X]
    [AddCommGroup Y] [Module F Y] [FiniteDimensional F Y]
    {E : Space} {W : Submodule F (D (MatL X Y))} {p q : W}

omit [FiniteDimensional F Y] in
private theorem pair_rank_bound (A B : MatL Y X) :
    rho (A+B) + finrank F (A.range ⊓ B.range : Submodule F X) ≤ rho A + rho B := by
  have le := Submodule.finrank_mono (LinearMap.range_add_le A B)
  exact (Nat.add_le_add_right le _).trans_eq
    (Submodule.finrank_sup_add_finrank_inf_eq A.range B.range)

omit [FiniteDimensional F Y] in
private theorem common_active (A B : MatL Y X) (a : rho A = 1) (b : rho B = 1)
    (k : rho (A+B) = 2) : ∃ y : Y, A y ≠ 0 ∧ B y ≠ 0 ∧ (A+B) y ≠ 0 := by
  have t := pair_rank_bound A B
  have sep : (A.range ⊓ B.range : Submodule F X) = ⊥ :=
    Submodule.finrank_eq_zero.mp (by omega)
  have y : ∃ y, A y ≠ 0 ∧ B y ≠ 0 := by
    obtain ⟨u,hu,nu⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (p:=A.range) (by intro e; rw [rho,e,finrank_bot] at a; contradiction)
    obtain ⟨v,hv,nv⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (p:=B.range) (by intro e; rw [rho,e,finrank_bot] at b; contradiction)
    obtain ⟨y,rfl⟩ := hu
    obtain ⟨z,rfl⟩ := hv
    by_cases ay : B y = 0
    · by_cases bz : A z = 0
      · exact ⟨y+z,by rw [map_add,bz,add_zero]; exact nu,
          by rw [map_add,ay,zero_add]; exact nv⟩
      exact ⟨z,bz,nv⟩
    exact ⟨y,nu,ay⟩
  obtain ⟨y,u,v⟩ := y
  refine ⟨y,u,v,fun e => u ?_⟩
  have eq : A y = B y := add_right_cancel (e.trans (twice (B y)).symm)
  have mem : A y ∈ (A.range ⊓ B.range : Submodule F X) := ⟨⟨y,rfl⟩,⟨y,eq.symm⟩⟩
  rw [sep] at mem
  exact mem

private theorem pull_zero_sub (p : W) : rho (pull p.val) = 0 ↔ p = 0 := by
  rw [rho_zero,pull_zero]
  exact ⟨fun e => Subtype.ext e,fun e => e.symm ▸ rfl⟩

private theorem kernel_point [Fintype W] (n : finrank F X = 4) (m : finrank F Y = 3)
    (d : finrank F W = 5) (y : Y) (ny : y ≠ 0) :
    ∃ l : W, (rho (pull l.val) = 1 ∨ rho (pull l.val) = 2) ∧ pull l.val y = 0 := by
  obtain ⟨inst,_⟩ := binary_size X
  have bad : ¬Function.Injective (fun l : W => pull l.val y) := by
    intro z
    have c := Fintype.card_le_of_injective _ z
    rw [cardF,cardF,n,d] at c
    contradiction
  unfold Function.Injective at bad
  push Not at bad
  obtain ⟨p,q,e,ne⟩ := bad
  have k : pull (p+q).val y = 0 := by
    change pull (p.val + q.val) y = 0
    rw [pull_add,LinearMap.add_apply,e,twice]
  have nz : rho (pull (p+q).val) ≠ 0 := fun z => ne
    (add_right_cancel (((pull_zero_sub _).mp z).trans (twice q).symm))
  have pos : finrank F (pull (p+q).val).ker ≠ 0 := by
    intro zero
    have h : y ∈ (pull (p+q).val).ker := LinearMap.mem_ker.mpr k
    rw [Submodule.finrank_eq_zero.mp zero] at h
    exact ny h
  have size := (pull (p+q).val).finrank_range_add_finrank_ker
  refine ⟨p+q,?_,k⟩
  unfold rho at *
  omega

variable [Fintype W]

private theorem sum_rank_two (h : dualPoints W 1 = {p,q}) (ne : p ≠ q) :
    rho (pull p.val) = 1 ∧ rho (pull q.val) = 1 ∧ rho (pull (p+q).val) = 2 := by
  have a := (mem_dualPoints W).mp (show p ∈ dualPoints W 1 by simp [h])
  have b := (mem_dualPoints W).mp (show q ∈ dualPoints W 1 by simp [h])
  have nz : rho (pull (p+q).val) ≠ 0 := fun z => ne
    (add_right_cancel (((pull_zero_sub _).mp z).trans (twice q).symm))
  have notOne : rho (pull (p+q).val) ≠ 1 := by
    intro one
    have t := (mem_dualPoints W).mpr one
    rw [h,mem_insert,mem_singleton] at t
    rcases t with eq|eq
    · have z := (pull_zero_sub q).mpr (add_left_cancel (eq.trans (add_zero p).symm))
      omega
    have z := (pull_zero_sub p).mpr (add_right_cancel (eq.trans (zero_add q).symm))
    omega
  have t := pair_rank_bound (pull p.val) (pull q.val)
  rw [← pull_add] at t
  change rho (pull (p+q).val) + _ ≤ _ at t
  exact ⟨a,b,by omega⟩

theorem no_two_atoms (n : finrank F X = 4) (m : finrank F Y = 3)
    (d : finrank F W = 5) (a : (dualPoints W 1).card = 2)
    (b : (dualPoints W 2).card = 1) : False := by
  obtain ⟨p,q,ne,h⟩ := card_eq_two.mp a
  obtain ⟨rp,rq,s⟩ := sum_rank_two h ne
  obtain ⟨t,m2⟩ := card_eq_one.mp b
  have eq : p + q = t := mem_singleton.mp (m2 ▸ (mem_dualPoints W).mpr s)
  subst t
  have z : pull (p+q).val = pull p.val + pull q.val := pull_add _ _
  rw [z] at s
  obtain ⟨y,u,v,w⟩ := common_active _ _ rp rq s
  obtain ⟨l,r,e⟩ := kernel_point n m d y (by intro hy; rw [hy,map_zero] at u; contradiction)
  rcases r with r|r
  · have t := (mem_dualPoints W).mpr r
    rw [h,mem_insert,mem_singleton] at t
    rcases t with rfl|rfl
    · exact u e
    exact v e
  have t := (mem_dualPoints W).mpr r
  rw [m2,mem_singleton] at t
  rw [t,z] at e
  exact w e

theorem three_atoms (j : E →ₗ[F] MatL X Y) [Fintype j.range.dualAnnihilator]
    (n : finrank F X = 4) (m : finrank F Y = 3) (d : finrank F E = 7)
    (inj : Function.Injective j) (rank : ∀ x : E, rho (j x) = rk x.val)
    (cap : pointCount E 1 + 3 * pointCount E 3 ≤ 191) :
    let W := j.range.dualAnnihilator
    3 ≤ (dualPoints W 1).card ∧
      7 * (dualPoints W 2).card + 37 ≤ 27 * (dualPoints W 1).card := by
  obtain ⟨a,b⟩ := dual_counts j n m d inj rank
  have u := no_two_atoms n m (five_equations j n m d inj)
  constructor
  · by_contra! k
    have h : (dualPoints j.range.dualAnnihilator 1).card = 2 := by omega
    rw [h] at a b
    exact u h (by omega)
  omega
end

end Audit43.Binary.Eight.Global
end

noncomputable section
namespace Audit43.Binary.Eight.Global
open Module Expansion Costing Twenty Nineteen Eighteen TwentyOne TwentyTwo TwentyThree Square Fixed
open scoped Classical
open Geo RowEnd Coverage Light Finset

-- SevenReadyDefs
/-! The finite question in one fixed three-by-four rectangle. -/
section
def equationCount (W : Submodule F (Geo.D Box)) (i : ℕ) :=
  Nat.card {l : W // rho (pull l.val) = i}

theorem equationCount_eq (W : Submodule F (Geo.D Box)) (i : ℕ) [Fintype W] :
    equationCount W i = (dualPoints W i).card := by
  rw [equationCount,Nat.card_eq_fintype_card,Fintype.card_subtype]
  rfl

def boxCount (P : Submodule F Box) (i : ℕ) :=
  Nat.card {x : P // rho x.val = i}

theorem boxCount_eq (P : Submodule F Box) (i : ℕ) [Fintype P] :
    boxCount P i = (univ.filter fun x : P => rho x.val = i).card := by
  rw [boxCount,Nat.card_eq_fintype_card,Fintype.card_subtype]

def BoxSix (P : Submodule F Box) : Prop :=
  40 ≤ boxCount P 3 ∧ ∃ k : (Fin 6 → F) →ₗ[F] Box,
    Function.Injective k ∧ (∀ x, k x ∈ P) ∧
    (∀ t, (∀ x, k x t = 0) → t = 0) ∧
    ∃ g : Geo.D Block.Trip, g ≠ 0 ∧ ∀ x, g.comp (k x) = 0

def BoxSquare (j : SquareLate.Seven →ₗ[F] Box) : Prop :=
  (∃ t : V, t ≠ 0 ∧ ∀ x, j x t = 0) ∧
    ∃ g ∈ SquareLate.grids, ∀ x, rho (j x) = rho (SquareLate.chart7 g x)

def Ready (P : Submodule F Box) : Prop :=
  BoxSix P ∨ ∃ j : SquareLate.Seven →ₗ[F] Box, Function.Injective j ∧ (∀ x, j x ∈ P) ∧
    (SevenBid (rho ∘ j) ∨ BoxSquare j)

/-- The five-space contains a four-space with at least three rank-one equations.
The chosen three may span a plane. -/
theorem four_with_atoms (W : Submodule F (Geo.D Box)) (d : finrank F W = 5)
    (many : 3 ≤ equationCount W 1) :
    ∃ H : Submodule F (Geo.D Box), H ≤ W ∧ finrank F H = 4 ∧ 3 ≤ equationCount H 1 := by
  obtain ⟨inst,_⟩ := binary_size W
  rw [equationCount_eq] at many
  obtain ⟨s,sub,cs⟩ := exists_subset_card_eq many
  let T := Submodule.span F (s : Set W)
  have small : finrank F T ≤ 3 := by
    have e := finrank_span_le_card (R:=F) (s : Set W)
    rwa [toFinset_coe,cs] at e
  have t := Subspace.finrank_add_finrank_dualAnnihilator_eq (K:=F) (V:=W) T
  obtain ⟨l,m,n⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (p:=T.dualAnnihilator) (by intro z; rw [z,finrank_bot] at t; omega)
  let H := l.ker.map W.subtype
  refine ⟨H,W.map_subtype_le _,?_,?_⟩
  · have dim := Dual.finrank_ker_add_one_of_ne_zero (K:=F) (V₁:=W) (f:=l) n
    rw [show H = _ from (LinearMap.range_domRestrict _ _).symm,
      LinearMap.finrank_range_of_inj (show Function.Injective (W.subtype.domRestrict l.ker)
        from fun _ _ h => Subtype.ext (Subtype.ext h))]
    omega
  obtain ⟨instH,_⟩ := binary_size H
  rw [equationCount_eq]
  apply cs.ge.trans
  have inc (x : s) : x.val.val ∈ H := by
    exact Submodule.mem_map.mpr ⟨x.val,LinearMap.mem_ker.mpr
      ((Submodule.mem_dualAnnihilator _).mp m _ (Submodule.subset_span x.property)),rfl⟩
  let j : s → dualPoints H 1 := fun x =>
    ⟨⟨x.val.val,inc x⟩,(mem_dualPoints H).mpr ((mem_dualPoints W).mp (sub x.property))⟩
  exact card_le_card_of_injective (f:=j) fun _ _ e =>
    Subtype.ext (Subtype.ext (congrArg (fun z : dualPoints H 1 => z.val.val) e))
end

-- SevenReadyExtract
/-! Compress a seven-space into the fixed rectangle and lift a chart back to it. -/
section
variable {E : Space} {X : Type} [AddCommGroup X] [Module F X]

theorem boxCount_range (i : E →ₗ[F] Box) (inj : Function.Injective i)
    (rank : ∀ x : E, rho (i x) = rk x.val) (r : ℕ) :
    boxCount i.range r = pointCount E r := by
  obtain ⟨inst,_⟩ := binary_size E
  let f := (LinearEquiv.ofInjective i inj).toEquiv
  let g := Equiv.subtypeEquiv f
    (p:=fun x : E => rk x.val = r) (q:=fun y : i.range => rho y.val = r)
    (fun x => (congrArg (· = r) (rank x).symm).to_iff)
  rw [boxCount,← Nat.card_congr g,Nat.card_eq_fintype_card,Fintype.card_subtype]
  symm
  apply card_bij
    (fun x h => (⟨x,mem_testSet.mp (mem_filter.mp h).1⟩ : E))
  · exact fun _ h => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2⟩
  · exact fun _ _ _ _ h => congrArg Subtype.val h
  exact fun x h => ⟨x.val,mem_filter.mpr ⟨mem_testSet.mpr x.property,(mem_filter.mp h).2⟩,rfl⟩

theorem lift_box_chart (e : Out E ≃ₗ[F] Block.Trip)
    (k : X →ₗ[F] Box) (inj : Function.Injective k)
    (sub : ∀ x, k x ∈ ((changeOut e).comp (compress E)).range) :
    ∃ j : X →ₗ[F] M, Function.Injective j ∧ (∀ x, j x ∈ E) ∧
      (∀ x, rk (j x) = rho (k x)) ∧
      ∀ x t, mv (j x) t = ((Out E).subtype.comp e.symm.toLinearMap) (k x t) := by
  let i := (changeOut e).comp (compress E)
  have hi : Function.Injective i := (change_inj e).comp (compress_inj E)
  let f := LinearEquiv.ofInjective i hi
  let g := f.symm.toLinearMap.comp (k.codRestrict i.range sub)
  have id (x) : i (g x) = k x :=
    congrArg Subtype.val (f.apply_symm_apply ⟨k x,sub x⟩)
  refine ⟨E.subtype.comp g,?_,fun x => (g x).property,?_,?_⟩
  · intro x y h
    have q : g x = g y := Subtype.ext h
    exact inj ((id x).symm.trans ((congrArg i q).trans (id y)))
  · intro x
    change rk (g x).val = _
    rw [compress_rank,← id]
    exact (change_rank e (compress E (g x))).symm
  intro x t
  rw [← id x]
  change mv (g x).val t = (Out E).subtype (e.symm (e (compress E (g x) t)))
  rw [LinearEquiv.symm_apply_apply]
  rfl

theorem lift_box_height (j : X →ₗ[F] M) (k : X →ₗ[F] Box)
    (g : Geo.D Block.Trip) (n : g ≠ 0) (small : ∀ x, g.comp (k x) = 0)
    (R : Block.Trip →ₗ[F] V) (v : ∀ x t, mv (j x) t = R (k x t)) :
    height j.range ≤ 2 := by
  have m : ∀ y ∈ j.range, ∀ t, mv y t ∈ g.ker.map R := by
    rintro _ ⟨x,rfl⟩ t
    rw [v]
    exact Submodule.mem_map.mpr
      ⟨k x t,LinearMap.mem_ker.mpr (DFunLike.congr_fun (small x) t),rfl⟩
  have dim := Dual.finrank_ker_add_one_of_ne_zero (K:=F) (V₁:=Block.Trip) (f:=g) n
  have three : finrank F Block.Trip = 3 := by simp [Block.Trip]
  apply (height_le m).trans
  rw [← LinearMap.range_domRestrict]
  exact (LinearMap.finrank_range_le _).trans (by omega)
end

end Audit43.Binary.Eight.Global
end

-- NineReadyExtract
/-! Cover nine-spaces by taking one more equation after a listed pencil. -/
noncomputable section
namespace Audit43.Binary.Eight
open Module Expansion Costing Twenty Nineteen Eighteen TwentyOne TwentyTwo TwentyThree Square Fixed
open scoped Classical
open Geo RowEnd Coverage

namespace Light

def Below (P : Submodule F Box → Prop) (n : ℕ) (A : Submodule F Box) : Prop :=
  ∀ B : Submodule F Box, B ≤ A → finrank F B = n → P B

theorem Below.map {P : Submodule F Box → Prop} {n : ℕ} {A : Submodule F Box}
    (h : Below P n A) (e : Box ≃ₗ[F] Box)
    (move : ∀ B, P B → P (B.map e.toLinearMap)) : Below P n (A.map e.toLinearMap) := by
  intro B sub dim
  let T := B.comap e.toLinearMap
  have eq : T.map e.toLinearMap = B :=
    Submodule.map_comap_eq_of_surjective (f:=e.toLinearMap) e.surjective B
  have inc : T ≤ A := by
    intro x mx
    have m := (Submodule.mem_map_equiv A).mp
      (sub (show e x ∈ B from mx))
    rwa [e.symm_apply_apply] at m
  have dt : finrank F T = n := by
    rw [(e.submoduleMap T).finrank_eq,eq,dim]
  have good := move T (h T inc dt)
  rwa [eq] at good

theorem every_nine (P : Submodule F Box → Prop)
    (stable : ∀ A : Submodule F Box, P A →
      ∀ (e : Box ≃ₗ[F] Box) (C : V ≃ₗ[F] V) (D : Block.Trip ≃ₗ[F] Block.Trip),
        (∀ x : Box, e x = D.toLinearMap.comp (x.comp C.toLinearMap)) → P (A.map e.toLinearMap))
    (reps : ∀ s ∈ pencils24, Below P 9 (s.left.ker ⊓ s.right.ker))
    (E : Submodule F Box) (d : finrank F E = 9) : P E := by
  have dim : finrank F Box = 12 := by
    rw [finrank_linearMap,vdim]
    simp [Block.Trip]
  obtain ⟨x,b⟩ := E.exists_of_finrank_lt (by omega)
  have off : x ∉ E := by simpa only [one_smul] using b 1 one_ne_zero
  let T := E ⊔ Submodule.span F {x}
  have dt : finrank F T = 10 := by rw [Submodule.finrank_sup_span_singleton off,d]
  have all := every_pencil (Below P 9)
    (fun _ h e C D a => h.map e (fun B p => stable B p e C D a)) reps T dt
  exact all E le_sup_left d

end Light

namespace NinePrice
open Light Global

def ReadyNine (A : Submodule F Box) : Prop :=
  (∃ B : Submodule F Box, B ≤ A ∧ finrank F B = 8 ∧
    ∃ g : Geo.D Block.Trip, g ≠ 0 ∧ ∀ x ∈ B, g.comp x = 0) ∨
  (∃ j : Nine →ₗ[F] Box, Function.Injective j ∧ (∀ x, j x ∈ A) ∧
    ∃ g ∈ grids, ∀ x, rho (j x) = rho (chart9 g x))

theorem ReadyNine.map {A : Submodule F Box} (h : ReadyNine A) (e : Box ≃ₗ[F] Box)
    (C : V ≃ₗ[F] V) (D : Block.Trip ≃ₗ[F] Block.Trip)
    (act : ∀ x : Box, e x = D.toLinearMap.comp (x.comp C.toLinearMap)) :
    ReadyNine (A.map e.toLinearMap) := by
  rcases h with ⟨B,sub,d,g,n,small⟩|⟨j,inj,sub,g,hg,eq⟩
  · refine .inl ⟨B.map e.toLinearMap,Submodule.map_mono sub,
      (e.submoduleMap B).finrank_eq.symm.trans d,g.comp D.symm.toLinearMap,?_,?_⟩
    · intro z
      apply n
      apply LinearMap.ext
      intro t
      have h : g (D.symm (D t)) = 0 := DFunLike.congr_fun z (D t)
      rwa [LinearEquiv.symm_apply_apply] at h
    intro y m
    obtain ⟨x,mx,rfl⟩ := Submodule.mem_map.mp m
    apply LinearMap.ext
    intro t
    change g (D.symm (e x t)) = 0
    rw [act]
    change g (D.symm (D (x (C t)))) = 0
    rw [D.symm_apply_apply]
    exact DFunLike.congr_fun (small x mx) (C t)
  refine .inr ⟨e.toLinearMap.comp j,e.injective.comp inj,
    fun x => Submodule.mem_map.mpr ⟨j x,sub x,rfl⟩,g,hg,?_⟩
  intro x
  change rho (e (j x)) = _
  rw [act]
  exact (change_rank D (pre C.toLinearMap (j x))).trans
    ((pre_rho C.surjective (j x)).trans (eq x))

theorem nine_of_ready (h : ∀ s ∈ pencils24, ∀ A : Submodule F Box,
    A ≤ s.left.ker ⊓ s.right.ker → finrank F A = 9 → ReadyNine A) : NineCover := by
  intro H d ht
  have dim : finrank F (Out H) = 3 := by
    have w : width H ≤ 4 := (LinearMap.finrank_range_le _).trans vdim.le
    have cost := (rectangle H).trans (Nat.mul_le_mul_right _ w)
    rw [out_dim]
    omega
  let e : Out H ≃ₗ[F] Block.Trip := LinearEquiv.ofFinrankEq (Out H) Block.Trip (by simpa [Block.Trip] using dim)
  let i := (changeOut e).comp (compress H)
  have inj : Function.Injective i := (change_inj e).comp (compress_inj H)
  have size := (LinearMap.finrank_range_of_inj inj).trans d
  have ready := every_nine ReadyNine (fun _ p => p.map) h i.range size
  rcases ready with ⟨B,sub,k,g,n,small⟩|⟨j,u,s,g,hg,r⟩
  · let : Module.Free F B := Module.Free.of_divisionRing F B
    let b : (Fin 8 → F) ≃ₗ[F] B := LinearEquiv.ofFinrankEq _ _ (by rw [k]; simp)
    let w := B.subtype.comp b.toLinearMap
    have iw : Function.Injective w := B.injective_subtype.comp b.injective
    have subw (x) : w x ∈ i.range := sub (b x).property
    have sz (x) : g.comp (w x) = 0 := small _ (b x).property
    obtain ⟨j,hj,sj,_,v⟩ := lift_box_chart e w iw subw
    refine .inl ⟨j.range,?_,?_,lift_box_height j w g n sz
      ((Out H).subtype.comp e.symm.toLinearMap) v⟩
    · rintro _ ⟨x,rfl⟩
      exact sj x
    rw [LinearMap.finrank_range_of_inj hj]
    simp
  obtain ⟨f,hf,sf,q,_⟩ := lift_box_chart e j u s
  exact .inr ⟨f,hf,sf,g,hg,fun x => (q x).trans (r x)⟩

end NinePrice

end Audit43.Binary.Eight
end

-- LinksTable9
/-! The three equations at each target, twelve bits per equation, including both block types. -/
noncomputable section
namespace Audit43.Binary.Eight.Links
open Module Expansion Costing Twenty Nineteen Eighteen TwentyOne TwentyTwo TwentyThree Square Fixed
open scoped Classical
open Geo RowEnd Coverage Light Finset

def field (t i : ℕ) := (t >>> (12*i)) % 4096

def table9 : List ℕ :=
  [0x4002001,0x8002001,0x10002001,0x14002001,0x18002001,0x40002001,0x48002001,
    0x80002001,0x84002001,0x120002001,0x124002001,0x128002001,0x140002001,0x148002001,
    0x180002001,0x184002001,0x480002001,0x24010001,0x100010001,0x102010001,0x124010001,
    0x200010001,0x204010001,0x248010001,0x20012001,0x24012001,0x40012001,0x48012001,
    0x104012001,0x120012001,0x124012001,0x140012001,0x148012001,0x200012001,0x204012001,
    0x240012001,0x248012001,0x400012001,0x402012001,0x408012001,0x420012001,0x428012001,
    0x480012001,0x44020001,0x48020001,0x140020001,0x142020001,0x144020001,0x148020001,
    0x300020001,0x304020001,0x344020001,0x348020001,0x400020001,0x402020001,0x408020001,
    0x412020001,0x418020001,0x488020001,0x46024001,0x48024001,0x82024001,0x140024001,
    0x144024001,0x146024001,0x148024001,0x180024001,0x182024001,0x208024001,0x210024001,
    0x218024001,0x240024001,0x248024001,0x280024001,0x304024001,0x308024001,0x340024001,
    0x348024001,0x380024001,0x402024001,0x408024001,0x410024001,0x412024001,0x418024001,
    0x480024001,0x482024001,0x488024001,0x4c0024001,0x4c2024001,0x4c8024001,0x802024001,
    0x804024001,0x810024001,0x812024001,0x814024001,0x840024001,0x842024001,0x844024001,
    0x846024001,0x230120001,0x234120001,0x240120001,0x244120001,0x248120001,0x410120001,
    0x412120001,0x418120001,0x480120001,0x482120001,0x488120001,0x238124001,0x240124001,
    0x248124001,0x280124001,0x412124001,0x418124001,0x480124001,0x482124001,0x488124001,
    0x812124001,0x814124001,0x840124001,0x844124001,0x846124001,0x460240001,0x462240001,
    0x468240001,0x470240001,0x472240001,0x474240001,0x478240001,0x480240001,0x482240001,
    0x484240001,0x488240001,0x48c240001,0x48e240001,0x580240001,0x582240001,0x584240001,
    0x588240001,0x58c240001,0x58e240001,0x486248001,0x586248001,0x48023012,0x104023012,
    0x108023012,0x148023012,0x401023012,0x408023012,0x801023012,0x804023012,0x43024012,
    0x48024012,0x104024012,0x108024012,0x140024012,0x148024012,0x180024012,0x201024012,
    0x208024012,0x241024012,0x248024012,0x288024012,0x701024012,0x702024012,0x708024012,
    0x801024012,0x802024012,0x806024012,0x807024012,0x843024012,0x104048012,0x108048012,
    0x120048012,0x124048012,0x128048012,0x180048012,0x188048012,0x18c048012,0x601048012,
    0x602048012,0x60a048012,0x60b048012,0x683048012,0x240104012,0x241104012,0x242104012,
    0x248104012,0x260104012,0x262104012,0x263104012,0x264104012,0x268104012,0x280104012,
    0x281104012,0x284104012,0x460104012,0x461104012,0x468104012,0x480104012,0x484104012,
    0x485104012,0x203120012,0x204120012,0x241120012,0x248120012,0x408120012,0x445120012,
    0x446120012,0x448120012,0x208124012,0x243124012,0x244124012,0x248124012,0x281124012,
    0x284124012,0x401124012,0x402124012,0x403124012,0x408124012,0x441124012,0x442124012,
    0x445124012,0x446124012,0x448124012,0x480124012,0x484124012,0x485124012,0x801124012,
    0x802124012,0x804124012,0x806124012,0x807124012,0x840124012,0x841124012,0x842124012,
    0x843124012,0x208140012,0x245140012,0x247140012,0x248140012,0x284140012,0x288140012,
    0x408140012,0x424140012,0x428140012,0x448140012,0x464140012,0x468140012,0x484140012,
    0x488140012,0x48c140012,0x48d140012,0x601140012,0x608140012,0x641140012,0x648140012,
    0x681140012,0x684140012,0x688140012,0x689140012,0x68c140012,0x801140012,0x803140012,
    0x805140012,0x807140012,0x809140012,0x80a140012,0x80b140012,0x80c140012,0x80d140012,
    0x80e140012,0x80f140012,0x821140012,0x823140012,0x824140012,0x825140012,0x826140012,
    0x827140012,0x828140012,0x829140012,0x82a140012,0x82b140012,0x82c140012,0x82d140012,
    0x82e140012,0x82f140012,0x28c148012,0x2c4148012,0x2c5148012,0x2c6148012,0x422148012,
    0x423148012,0x481148012,0x483148012,0x602148012,0x608148012,0x609148012,0x680148012,
    0x681148012,0x682148012,0x688148012,0x689148012,0x68a148012,0x806148012,0x807148012,
    0x80b148012,0x80d148012,0x80e148012,0x822148012,0x823148012,0x824148012,0x825148012,
    0x826148012,0x827148012,0x82a148012,0x82b148012,0x82c148012,0x82d148012,0x82e148012,
    0x82f148012,0x88a402012,0x88f402012,0x8ad402012,0x823408012,0x82b408012,0x82f408012,
    0x863408012,0x869408012,0x86b408012,0x8a3408012,0x8a5408012,0x8a7408012,0x960408012,
    0x961408012,0x962408012,0x9a4408012,0x9a5408012,0x9a6408012,0x9a7408012,0xaa7408012,
    0x84b423012,0x843428012,0x845428012,0x849428012,0x84b428012,0x8a5428012,0x8a7428012,
    0x8ad428012,0x8ae428012,0xa41428012,0xa49428012,0xa4b428012,0xa85428012,0xa87428012,
    0xb43428012,0xb84428012,0xb86428012,0x486238124,0x495238124,0x4a2238124,0x4c2238124,
    0x4c5238124,0x436243124,0x438243124,0x458243124,0x496248124,0x4a3248124,0x4ad248124,
    0x4af248124,0x4c3248124,0x4c9248124,0x4e9248124,0x813248124,0x81f248124,0x873248124,
    0x875248124,0x8a3248124]

end Audit43.Binary.Eight.Links
end

-- LinksDefs
/-! A twelve-bit equation in the three-by-four rectangle. Low nibbles come first. -/
noncomputable section
namespace Audit43.Binary.Eight.Links
open Module Expansion Costing Twenty Nineteen Eighteen TwentyOne TwentyTwo TwentyThree Square Fixed
open scoped Classical
open Geo RowEnd Coverage

def vec (m : ℕ) : V := fun i => digit i.val m

def eqn (m : ℕ) : Geo.D Box :=
  probeL (LinearMap.proj 0 : Geo.D Block.Trip) (vec m) + probeL (LinearMap.proj 1 : Geo.D Block.Trip) (vec (m >>> 4)) +
    probeL (LinearMap.proj 2 : Geo.D Block.Trip) (vec (m >>> 8))

/-- Form the specified linear combination of four packed words. -/
def mix (a b c d x : ℕ) : ℕ :=
  (if x.testBit 0 then a else 0) ^^^ (if x.testBit 1 then b else 0) ^^^
    (if x.testBit 2 then c else 0) ^^^ (if x.testBit 3 then d else 0)

/-- The columns of the four-by-four map occupy consecutive nibbles. -/
def right (r x : ℕ) : ℕ := mix r (r >>> 4) (r >>> 8) (r >>> 12) x

def joinRows (a b c : ℕ) : ℕ :=
  (a &&& 15) ^^^ ((b &&& 15) <<< 4) ^^^ ((c &&& 15) <<< 8)

/-- Each group of three bits of s specifies one output row. -/
def move (r s m : ℕ) : ℕ :=
  let p : Panel := ⟨right r m,right r (m >>> 4),right r (m >>> 8)⟩
  joinRows (p.line s) (p.line (s >>> 3)) (p.line (s >>> 6))

def quad (x : ℕ) : ℕ := mix 0xaaaa 0xcccc 0xf0f0 0xff00 x

def small (s : ℕ) : Panel := ⟨s,s >>> 3,s >>> 6⟩

def ok (r s : ℕ) : Bool :=
  ((quad r ||| quad (r >>> 4) ||| quad (r >>> 8) ||| quad (r >>> 12)) == 0xfffe) &&
    (((small s).act baseX).union == baseX.union)

end Audit43.Binary.Eight.Links
end

noncomputable section
namespace Audit43.Binary.Eight.Links
open Module Expansion Costing Twenty Nineteen Eighteen TwentyOne TwentyTwo TwentyThree Square Fixed
open scoped Classical
open Geo RowEnd Coverage Light Finset

-- LinksBase
/-! Read an equation list by twelve-bit fields, starting at the low end. -/
section
def zeros (n t : ℕ) : Submodule F Box :=
  ⨅ i : Fin n, (eqn (field t i.val)).ker

theorem zeros_iff {n t : ℕ} {x : Box} :
    x ∈ zeros n t ↔ ∀ i < n, eqn (field t i) x = 0 := by
  rw [zeros,Submodule.mem_iInf]
  exact ⟨fun h i m => LinearMap.mem_ker.mp (h ⟨i,m⟩),
    fun h i => LinearMap.mem_ker.mpr (h i.val i.isLt)⟩

theorem zeros_zero (t : ℕ) : zeros 0 t = ⊤ := by
  exact top_unique (fun _ _ => zeros_iff.mpr fun i m => by omega)

theorem zeros_step (n t : ℕ) : zeros (n+1) t = zeros n t ⊓ (eqn (field t n)).ker := by
  ext x
  rw [Submodule.mem_inf,zeros_iff,zeros_iff,LinearMap.mem_ker]
  constructor
  · exact fun h => ⟨fun i hi => h i (by omega),h n (by omega)⟩
  rintro ⟨h,k⟩ i m
  by_cases l : i = n
  · rwa [l]
  exact h _ (by omega)

theorem zeros_bound (n t : ℕ) : 12 ≤ finrank F (zeros n t) + n := by
  induction n with
  | zero =>
    rw [zeros_zero,finrank_top,finrank_linearMap,vdim]
    simp [Block.Trip]
  | succ n ih =>
    let H := zeros n t
    let l := eqn (field t n)
    have k := Submodule.finrank_sup_add_finrank_inf_eq H l.ker
    have d := (Submodule.finrank_le (H ⊔ l.ker : Submodule F Box))
    have g := l.finrank_range_add_finrank_ker
    have s : finrank F l.range ≤ 1 := (Submodule.finrank_le _).trans_eq (finrank_self F)
    rw [zeros_step]
    change 12 ≤ finrank F (H ⊓ l.ker : Submodule F Box) + _
    change 12 ≤ finrank F H + _ at ih
    omega
end

-- LinksScan
/-! Verify a basis change on three equations, then record all four names of its extension. -/
section
def triple (t i : ℕ) := (Panel.mk (field t 0) (field t 1) (field t 2)).line i

def mark (z : ℕ) := (1 : ℕ) <<< z

def orbit (a b z : ℕ) :=
  mark z ||| mark (z ^^^ a) ||| mark (z ^^^ b) ||| mark (z ^^^ a ^^^ b)

def linksOK (tab a b w : ℕ) : Bool :=
  let z := w % 4096
  let r := (w >>> 12) % 65536
  let s := (w >>> 28) % 512
  let j := (w >>> 37) % 512
  let t := tab >>> (36*j)
  ok r s && decide (j < 380) &&
  (move r s a == triple t (w >>> 46)) &&
  (move r s b == triple t (w >>> 49)) &&
  (move r s z == triple t (w >>> 52))

def scan9 (tab a b : ℕ) (l : List ℕ) : ℕ :=
  l.foldr (fun w t => if linksOK tab a b w then orbit a b (w%4096) ||| t else t) 0

def row9 (tab a b : ℕ) (l : List ℕ) : Bool :=
  (scan9 tab a b l ||| orbit a b 0) == 2^4096 - 1
end

-- LinksBits
/-! A set bit comes from a checked witness or a redundant equation. -/
section
theorem mark_bit (z m : ℕ) : (mark z).testBit m = true ↔ z = m := by
  rw [mark,Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow]
  simp [eq_comm]

theorem pick (good : ℕ → Bool) (mask : ℕ → ℕ) (skip : ℕ) (l : List ℕ)
    (h : (l.foldr (fun w t => if good w then mask w ||| t else t) 0 ||| skip) =
      2^4096 - 1) (m : ℕ) (hm : m < 4096) :
    skip.testBit m = true ∨ ∃ w, good w = true ∧ (mask w).testBit m = true := by
  have e := congrArg (fun a : ℕ => a.testBit m) h
  rw [Nat.testBit_or] at e
  rw [Nat.testBit_two_pow_sub_one,decide_eq_true hm] at e
  rw [Bool.or_eq_true] at e
  rcases e with f|k
  · right
    clear h
    induction l with
    | nil => simp at f
    | cons w l ih =>
      rw [List.foldr_cons] at f
      split at f
      · rename_i ok
        rw [Nat.testBit_or,Bool.or_eq_true] at f
        exact f.elim (fun p => ⟨w,ok,p⟩) ih
      exact ih f
  exact .inl k

theorem row9_bit {a b m tab : ℕ} {l : List ℕ}
    (h : row9 tab a b l = true) (hm : m < 4096) :
    (orbit a b 0).testBit m = true ∨
      ∃ w, linksOK tab a b w = true ∧ (orbit a b (w%4096)).testBit m = true :=
  pick (linksOK tab a b) (fun w => orbit a b (w%4096)) (orbit a b 0) l
    (beq_iff_eq.mp h) m hm
end

end Audit43.Binary.Eight.Links
end

noncomputable section
namespace Audit43.Binary.Eight.Links
open Module Expansion Costing Twenty Nineteen Eighteen TwentyOne TwentyTwo TwentyThree Square Fixed
open scoped Classical
open Geo RowEnd Coverage

-- LinksEquation
/-! All equations are represented once, with addition implemented by bitwise XOR. -/
section
theorem vec_xor (m n : ℕ) : vec (m ^^^ n) = vec m + vec n :=
  funext fun i => digit_xor i.val _ _

theorem vec_zero : vec 0 = 0 := funext fun _ => digit_zero _

theorem pull_eqn (m : ℕ) (x : Block.Trip) :
    pull (eqn m) x =
      x 0 • vec m + x 1 • vec (m >>> 4) + x 2 • vec (m >>> 8) := by
  rw [eqn,pull_add,pull_add,pull_probe,pull_probe,pull_probe]
  rfl

theorem pull_first (m : ℕ) : pull (eqn m) Block.e0 = vec m := by
  simp [pull_eqn,Block.e0]

theorem pull_second (m : ℕ) : pull (eqn m) Block.e1 = vec (m >>> 4) := by
  simp [pull_eqn,Block.e1]

theorem pull_third (m : ℕ) : pull (eqn m) Block.e2 = vec (m >>> 8) := by
  simp [pull_eqn,Block.e2]

theorem eqn_xor (m n : ℕ) : eqn (m ^^^ n) = eqn m + eqn n := by
  have shift (i) : (m ^^^ n) >>> i = (m >>> i) ^^^ (n >>> i) := by
    apply Nat.eq_of_testBit_eq
    intro j
    simp only [Nat.testBit_shiftRight,Nat.testBit_xor]
  apply pull_ext
  apply LinearMap.ext
  intro x
  simp only [pull_add,LinearMap.add_apply,pull_eqn,shift,vec_xor,smul_add]
  ac_rfl

theorem eqn_zero : eqn 0 = 0 := by
  apply (pull_zero _).mp
  apply LinearMap.ext
  intro x
  simp [pull_eqn,vec_zero]

private theorem vec_inj_bit {m n : ℕ} (e : vec m = vec n) {i : ℕ} (hi : i < 4) :
    m.testBit i = n.testBit i := by
  have d : digit i m = digit i n := congrFun e ⟨i,hi⟩
  unfold digit at d
  cases r : m.testBit i <;> cases s : n.testBit i <;>
    simp_all only [Bool.false_eq_true,ite_true,ite_false,zero_ne_one,one_ne_zero]

theorem eqn_inj {m n : ℕ} (hm : m < 4096) (hn : n < 4096) (h : eqn m = eqn n) :
    m = n := by
  have a : vec m = vec n := by rw [← pull_first,h,pull_first]
  have b : vec (m >>> 4) = vec (n >>> 4) := by rw [← pull_second,h,pull_second]
  have c : vec (m >>> 8) = vec (n >>> 8) := by rw [← pull_third,h,pull_third]
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases p : i < 4
  · exact vec_inj_bit a p
  by_cases q : i < 8
  · have v := vec_inj_bit b (i:=i-4) (by omega)
    rwa [Nat.testBit_shiftRight,Nat.testBit_shiftRight,show 4+(i-4)=i by omega] at v
  by_cases z : i < 12
  · have v := vec_inj_bit c (i:=i-8) (by omega)
    rwa [Nat.testBit_shiftRight,Nat.testBit_shiftRight,show 8+(i-8)=i by omega] at v
  have d : 4096 ≤ 2^i := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (show 12 ≤ i by omega)
  rw [Nat.testBit_lt_two_pow (hm.trans_le d),Nat.testBit_lt_two_pow (hn.trans_le d)]

theorem eqn_all (l : Geo.D Box) : ∃ m : ℕ, m < 4096 ∧ l = eqn m := by
  obtain ⟨inst,c⟩ := binary_size (Geo.D Box)
  have card : Fintype.card (Geo.D Box) = 4096 := by
    rw [c,finrank_linearMap_self,finrank_linearMap,vdim]
    simp [Block.Trip]
  have b : Function.Bijective (fun m : Fin 4096 => eqn m.val) :=
    (Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun m n h => Fin.ext (eqn_inj m.isLt n.isLt h),by rw [card,Fintype.card_fin]⟩
  obtain ⟨m,t⟩ := b.surjective l
  exact ⟨m,m.isLt,t.symm⟩
end

-- LinksColumns
/-! Check invertibility on the transpose by evaluating all inputs simultaneously. -/
section
variable {n : ℕ}

def columns (u : Fin n → Fin n → F) : MatL (Fin n → F) (Fin n → F) :=
  ∑ i, (LinearMap.proj i : Geo.D (Fin n → F)).smulRight (u i)

def rows (u : Fin n → Fin n → F) : MatL (Fin n → F) (Fin n → F) :=
  LinearMap.pi (fun j => ∑ i, u j i • (LinearMap.proj i : Geo.D (Fin n → F)))

theorem columns_apply (u : Fin n → Fin n → F) (x : Fin n → F) :
    columns u x = ∑ i, x i • u i := by
  simp [columns,LinearMap.sum_apply]

theorem rows_apply (u : Fin n → Fin n → F) (x : Fin n → F) (i : Fin n) :
    rows u x i = ∑ j, u i j * x j := by
  simp [rows,LinearMap.sum_apply]

theorem columns_bijective (u : Fin n → Fin n → F) (h : Function.Injective (rows u)) :
    Function.Bijective (columns u) := by
  apply Finite.injective_iff_bijective.mp
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  have pairing (y : Fin n → F) : ∑ i, x i * rows u y i = ∑ j, columns u x j * y j := by
    simp only [rows_apply,columns_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
      Finset.mul_sum,Finset.sum_mul,mul_assoc]
    rw [Finset.sum_comm]
  funext i
  obtain ⟨y,hy⟩ := (Finite.injective_iff_bijective.mp h).surjective (Pi.single i 1)
  have k := pairing y
  rw [hy,hx] at k
  simpa [Pi.single_apply] using k

def bigCols (r : ℕ) : Fin 4 → V := ![vec r,vec (r >>> 4),vec (r >>> 8),vec (r >>> 12)]

def tiny (x : ℕ) : Block.Trip := fun i => digit i.val x

def smallCols (s : ℕ) : Fin 3 → Block.Trip := ![tiny s,tiny (s >>> 3),tiny (s >>> 6)]

private theorem quad_read (x : V) (m : ℕ) :
    let k := (x 0).val + 2*(x 1).val + 4*(x 2).val + 8*(x 3).val
    digit k (quad m) = ∑ i : Fin 4, vec m i * x i := by
  have t : ∀ a b c d : F,
      let k := a.val + 2*b.val + 4*c.val + 8*d.val
      digit k 0xaaaa = a ∧ digit k 0xcccc = b ∧ digit k 0xf0f0 = c ∧ digit k 0xff00 = d :=
    by decide +kernel
  obtain ⟨a,b,c,d⟩ := t (x 0) (x 1) (x 2) (x 3)
  simp only [quad,mix,digit_xor,select_digit,a,b,c,d,Fin.sum_univ_four]
  rfl

theorem big_bijective (r s : ℕ) (h : ok r s = true) : Function.Bijective (columns (bigCols r)) := by
  have q := eq_of_beq (Bool.and_eq_true_iff.mp h).1
  apply columns_bijective
  apply (injective_iff_map_eq_zero _).mpr
  intro x zero
  let k := (x 0).val + 2*(x 1).val + 4*(x 2).val + 8*(x 3).val
  have z (i : Fin 4) : (∑ j, bigCols r i j * x j) = 0 :=
    (rows_apply _ _ _).symm.trans (congrFun zero i)
  have w : digit k 0xfffe = 0 := by
    rw [← q,digit_or,digit_or,digit_or]
    exact ⟨⟨⟨(quad_read x _).trans (z 0),(quad_read x _).trans (z 1)⟩,
      (quad_read x _).trans (z 2)⟩,(quad_read x _).trans (z 3)⟩
  have t : ∀ a b c d : F, digit (a.val + 2*b.val + 4*c.val + 8*d.val) 0xfffe = 0 →
      a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by decide +kernel
  obtain ⟨a,b,c,d⟩ := t (x 0) (x 1) (x 2) (x 3) w
  funext i
  fin_cases i
  · exact a
  · exact b
  · exact c
  exact d

theorem small_bijective (r s : ℕ) (h : ok r s = true) :
    Function.Bijective (columns (smallCols s)) := by
  obtain ⟨e,v⟩ := panel_change (eq_of_beq (Bool.and_eq_true_iff.mp h).2)
  have t : rows (smallCols s) = (small s).linear := by
    apply LinearMap.ext
    intro x
    funext i
    rw [rows_apply,Fin.sum_univ_three]
    fin_cases i <;> rfl
  apply columns_bijective
  rw [t]
  exact fun x y h => e.injective ((v x).symm.trans (h.trans (v y)))

theorem right_vec (r x : ℕ) : vec (right r x) = columns (bigCols r) (vec x) := by
  rw [columns_apply,Fin.sum_univ_four]
  funext i
  change digit i.val (right r x) = _
  simp only [right,mix,digit_xor,select_digit,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  rfl
end

end Audit43.Binary.Eight.Links
end

noncomputable section
namespace Audit43.Binary.Eight.Global
open Module Expansion Costing Twenty Nineteen Eighteen TwentyOne TwentyTwo TwentyThree Square Fixed
open scoped Classical
open Geo RowEnd Coverage Light Finset

-- SevenReadyTransport
/-! The rectangular certificates survive arbitrary row and column changes. -/
section
variable {P : Submodule F Box}

theorem boxCount_map (P : Submodule F Box) (e : Box ≃ₗ[F] Box)
    (r : ∀ x, rho (e x) = rho x) (i : ℕ) :
    boxCount (P.map e.toLinearMap) i = boxCount P i := by
  let f := (e.submoduleMap P).toEquiv
  let g := Equiv.subtypeEquiv f
    (p:=fun x : P => rho x.val = i)
    (q:=fun y : P.map e.toLinearMap => rho y.val = i)
    (fun x => (congrArg (· = i) (r x.val).symm).to_iff)
  exact (Nat.card_congr g).symm

theorem Ready.map (h : Ready P) (e : Box ≃ₗ[F] Box)
    (C : V ≃ₗ[F] V) (D : Block.Trip ≃ₗ[F] Block.Trip)
    (act : ∀ x : Box, e x = D.toLinearMap.comp (x.comp C.toLinearMap)) :
    Ready (P.map e.toLinearMap) := by
  have r (x) : rho (e x) = rho x := by
    rw [act]
    exact (change_rank D (pre C.toLinearMap x)).trans (pre_rho C.surjective x)
  have v (x : Box) (t : V) : e x t = D (x (C t)) := by rw [act]; rfl
  have mem (x) (m : x ∈ P) : e x ∈ P.map e.toLinearMap :=
    Submodule.mem_map.mpr ⟨x,m,rfl⟩
  rcases h with ⟨many,k,inj,sub,full,g,n,small⟩|⟨j,inj,sub,ok⟩
  · left
    refine ⟨many.trans_eq (boxCount_map P e r 3).symm,e.toLinearMap.comp k,
      e.injective.comp inj,fun x => mem _ (sub x),?_,g.comp D.symm.toLinearMap,?_,?_⟩
    · intro t ht
      apply C.injective
      rw [map_zero]
      apply full
      intro x
      apply D.injective
      rw [map_zero,← v]
      exact ht x
    · intro z
      apply n
      apply LinearMap.ext
      intro t
      have h : g (D.symm (D t)) = 0 := DFunLike.congr_fun z (D t)
      rwa [LinearEquiv.symm_apply_apply] at h
    intro x
    apply LinearMap.ext
    intro t
    change g (D.symm (e (k x) t)) = 0
    rw [v,LinearEquiv.symm_apply_apply]
    exact DFunLike.congr_fun (small x) (C t)
  right
  refine ⟨e.toLinearMap.comp j,e.injective.comp inj,fun x => mem _ (sub x),?_⟩
  rcases ok with bid|⟨⟨t,nt,z⟩,g,m,a⟩
  · have eq : rho ∘ e.toLinearMap.comp j = rho ∘ j := funext fun x => r (j x)
    exact .inl (eq.symm ▸ bid)
  have nz : C.symm t ≠ 0 := fun q => nt (C.symm.injective (q.trans (map_zero _).symm))
  refine .inr ⟨⟨C.symm t,nz,?_⟩,g,m,fun x => (r (j x)).trans (a x)⟩
  intro x
  change e (j x) (C.symm t) = 0
  rw [v,LinearEquiv.apply_symm_apply,z,map_zero]
end

-- SevenReadyDual
/-! Apply a change of coordinates to equations by precomposing each functional. -/
section
theorem equationCount_map (W : Submodule F (Geo.D Box))
    (u : Geo.D Box ≃ₗ[F] Geo.D Box) (r : ∀ l, rho (pull (u l)) = rho (pull l)) (i : ℕ) :
    equationCount (W.map u.toLinearMap) i = equationCount W i := by
  let f := (u.submoduleMap W).toEquiv
  let g := Equiv.subtypeEquiv f
    (p:=fun l : W => rho (pull l.val) = i)
    (q:=fun l : W.map u.toLinearMap => rho (pull l.val) = i)
    (fun l => (congrArg (· = i) (r l.val).symm).to_iff)
  exact (Nat.card_congr g).symm

variable (e : Box ≃ₗ[F] Box) (C : V ≃ₗ[F] V) (D : Block.Trip ≃ₗ[F] Block.Trip)
    (act : ∀ x : Box, e x = D.toLinearMap.comp (x.comp C.toLinearMap))
include act

theorem action_pull (l : Geo.D Box) :
    pull (e.dualMap l) = C.toLinearMap.comp ((pull l).comp D.toLinearMap) := by
  have t : e.dualMap l = (l.comp (changeOut D)).comp (pre C.toLinearMap) := by
    apply LinearMap.ext
    intro x
    rw [LinearEquiv.dualMap_apply,act]
    rfl
  rw [t,pull_pre,change_dual]

theorem action_rho (l : Geo.D Box) : rho (pull (e.dualMap l)) = rho (pull l) := by
  rw [action_pull e C D act,rho,LinearMap.range_comp,← LinearMap.range_domRestrict]
  have inj : Function.Injective (C.toLinearMap.domRestrict ((pull l).comp D.toLinearMap).range) :=
    fun _ _ h => Subtype.ext (C.injective h)
  rw [LinearMap.finrank_range_of_inj inj,LinearMap.range_comp_of_range_eq_top _
    (LinearMap.range_eq_top.mpr D.surjective)]

theorem equationCount_dual (W : Submodule F (Geo.D Box)) (i : ℕ) :
    equationCount (W.map e.dualMap.toLinearMap) i = equationCount W i :=
  equationCount_map W e.dualMap (action_rho e C D act) i
end

end Audit43.Binary.Eight.Global
end

-- LinksMotion
/-! Interpret the two packed matrices as an honest change of coordinates. -/
noncomputable section
namespace Audit43.Binary.Eight.Links
open Module Expansion Costing Twenty Nineteen Eighteen TwentyOne TwentyTwo TwentyThree Square Fixed
open scoped Classical
open Geo RowEnd Coverage

private theorem nibble (i : ℕ) : Nat.testBit 15 i = decide (i < 4) :=
  Nat.testBit_two_pow_sub_one 4 i

theorem join_first (a b c : ℕ) : vec (joinRows a b c) = vec a := by
  funext i
  fin_cases i <;> simp [vec,joinRows,digit,nibble,Nat.testBit_shiftLeft]

theorem join_second (a b c : ℕ) : vec (joinRows a b c >>> 4) = vec b := by
  funext i
  fin_cases i <;> simp [vec,joinRows,digit,nibble,Nat.testBit_shiftLeft,Nat.testBit_shiftRight]

theorem join_third (a b c : ℕ) : vec (joinRows a b c >>> 8) = vec c := by
  funext i
  fin_cases i <;> simp [vec,joinRows,digit,nibble,Nat.testBit_shiftLeft,Nat.testBit_shiftRight]

theorem line_vec (p : Panel) (x : ℕ) :
    vec (p.line x) = tiny x 0 • vec p.u + tiny x 1 • vec p.v + tiny x 2 • vec p.w := by
  funext i
  change digit i.val (p.line x) = _
  rw [panel_line,rowBit_apply]
  rfl

private theorem line_packed (r m x : ℕ) :
    let p : Panel := ⟨right r m,right r (m >>> 4),right r (m >>> 8)⟩
    vec (p.line x) = columns (bigCols r) (pull (eqn m) (tiny x)) := by
  simp only [line_vec,right_vec,pull_eqn,map_add,map_smul]

theorem pull_move (r s m : ℕ) :
    pull (eqn (move r s m)) =
      (columns (bigCols r)).comp ((pull (eqn m)).comp (columns (smallCols s))) := by
  have a : columns (smallCols s) Block.e0 = tiny s := by
    rw [columns_apply,Fin.sum_univ_three]
    simp [Block.e0,smallCols]
  have b : columns (smallCols s) Block.e1 = tiny (s >>> 3) := by
    rw [columns_apply,Fin.sum_univ_three]
    simp [Block.e1,smallCols]
  have c : columns (smallCols s) Block.e2 = tiny (s >>> 6) := by
    rw [columns_apply,Fin.sum_univ_three]
    simp [Block.e2,smallCols]
  let k := (columns (bigCols r)).comp ((pull (eqn m)).comp (columns (smallCols s)))
  have u : pull (eqn (move r s m)) Block.e0 = k Block.e0 := by
    rw [pull_first,move,join_first]
    exact (line_packed r m s).trans
      (congrArg (fun x => columns (bigCols r) (pull (eqn m) x)) a.symm)
  have v : pull (eqn (move r s m)) Block.e1 = k Block.e1 := by
    rw [pull_second,move,join_second]
    exact (line_packed r m (s >>> 3)).trans
      (congrArg (fun x => columns (bigCols r) (pull (eqn m) x)) b.symm)
  have w : pull (eqn (move r s m)) Block.e2 = k Block.e2 := by
    rw [pull_third,move,join_third]
    exact (line_packed r m (s >>> 6)).trans
      (congrArg (fun x => columns (bigCols r) (pull (eqn m) x)) c.symm)
  apply LinearMap.ext
  intro x
  have decomp : x 0 • Block.e0 + x 1 • Block.e1 + x 2 • Block.e2 = x := by
    ext i
    fin_cases i <;> simp [Block.e0,Block.e1,Block.e2]
  rw [← decomp]
  simp only [map_add,map_smul,u,v,w]
  rfl

theorem motion (r s : ℕ) (h : ok r s = true) :
    ∃ (e : Box ≃ₗ[F] Box) (C : V ≃ₗ[F] V) (D : Block.Trip ≃ₗ[F] Block.Trip),
      (∀ x : Box, e x = D.toLinearMap.comp (x.comp C.toLinearMap)) ∧
      ∀ m, eqn (move r s m) = e.dualMap (eqn m) := by
  let C := LinearEquiv.ofBijective _ (big_bijective r s h)
  let D := LinearEquiv.ofBijective _ (small_bijective r s h)
  let e : Box ≃ₗ[F] Box := C.symm.arrowCongr D
  have act (x : Box) : e x = D.toLinearMap.comp (x.comp C.toLinearMap) := rfl
  refine ⟨e,C,D,act,fun m => pull_ext ?_⟩
  rw [Global.action_pull e C D act]
  exact pull_move r s m

end Audit43.Binary.Eight.Links
end

-- LinksPacked9
/-! Explicit witnesses for all nonzero extensions of a pair of equations. -/
noncomputable section
namespace Audit43.Binary.Eight.Links

set_option maxRecDepth 20000
set_option maxHeartbeats 5000000

def packed9 : ℕ := 0x8a324812487524812487324812481f2481248132481244e92481244c92481244c32481244af2481244ad2481244a32481244962481244582431244382431244362431244c52381244c22381244a2238124495238124486238124b86428012b84428012b43428012a87428012a85428012a4b428012a49428012a414280128ae4280128ad4280128a74280128a542801284b42801284942801284542801284342801284b423012aa74080129a74080129a64080129a54080129a44080129624080129614080129604080128a74080128a54080128a340801286b40801286940801286340801282f40801282b4080128234080128ad40201288f40201288a40201282f14801282e14801282d14801282c14801282b14801282a14801282714801282614801282514801282414801282314801282214801280e14801280d14801280b14801280714801280614801268a1480126891480126881480126821480126811480126801480126091480126081480126021480124831480124811480124231480124221480122c61480122c51480122c414801228c14801282f14001282e14001282d14001282c14001282b14001282a14001282914001282814001282714001282614001282514001282414001282314001282114001280f14001280e14001280d14001280c14001280b14001280a14001280914001280714001280514001280314001280114001268c14001268914001268814001268414001268114001264814001264114001260814001260114001248d14001248c14001248814001248414001246814001246414001244814001242814001242414001240814001228814001228414001224814001224714001224514001220814001284312401284212401284112401284012401280712401280612401280412401280212401280112401248512401248412401248012401244812401244612401244512401244212401244112401240812401240312401240212401240112401228412401228112401224812401224412401224312401220812401244812001244612001244512001240812001224812001224112001220412001220312001248510401248410401248010401246810401246110401246010401228410401228110401228010401226810401226410401226310401226210401226010401224810401224210401224110401224010401268304801260b04801260a04801260204801260104801218c04801218804801218004801212804801212404801212004801210804801210404801284302401280702401280602401280202401280102401270802401270202401270102401228802401224802401224102401220802401220102401218002401214802401214002401210802401210402401204802401204302401280402301280102301240802301240102301214802301210802301210402301204802301258624800148624800158e24000158c24000158824000158424000158224000158024000148e24000148c2400014882400014842400014822400014802400014782400014742400014722400014702400014682400014622400014602400018461240018441240018401240018141240018121240014881240014821240014801240014181240014121240012801240012481240012401240012381240014881200014821200014801200014181200014121200014101200012481200012441200012401200012341200012301200018460240018440240018420240018400240018140240018120240018100240018040240018020240014c80240014c20240014c0024001488024001482024001480024001418024001412024001410024001408024001402024001380024001348024001340024001308024001304024001280024001248024001240024001218024001210024001208024001182024001180024001148024001146024001144024001140024001082024001048024001046024001488020001418020001412020001408020001402020001400020001348020001344020001304020001300020001148020001144020001142020001140020001048020001044020001480012001428012001420012001408012001402012001400012001248012001240012001204012001200012001148012001140012001124012001120012001104012001048012001040012001024012001020012001248010001204010001200010001124010001102010001100010001024010001480002001184002001180002001148002001140002001128002001124002001120002001084002001080002001048002001040002001018002001014002001010002001008002001004002001

end Audit43.Binary.Eight.Links
end

noncomputable section
namespace Audit43.Binary.Eight.Links
open Module Expansion Costing Twenty Nineteen Eighteen TwentyOne TwentyTwo TwentyThree Square Fixed
open scoped Classical
open Geo RowEnd Coverage Light Finset

-- LinksStream
/-! Concatenating fixed-width entries preserves each of the listed equations. -/
section
def stream (n : ℕ) (l : List ℕ) : ℕ :=
  l.foldr (fun t z => t % 2^(12*n) + 2^(12*n) * z) 0

theorem mask_fields {n a b : ℕ} (h : a % 2^(12*n) = b % 2^(12*n))
    {i : ℕ} (hi : i < n) : field a i = field b i := by
  have e (x : ℕ) : field (x % 2^(12*n)) i = field x i := by
    have d : 2^(12*i) * 4096 ∣ (2:ℕ)^(12*n) := by
      rw [show (4096:ℕ) = 2^12 by decide,← pow_add]
      exact pow_dvd_pow _ (by omega)
    have k := Nat.mod_mod_of_dvd x d
    unfold field
    rw [Nat.shiftRight_eq_div_pow,Nat.shiftRight_eq_div_pow,
      ← Nat.mod_mul_right_div_self,← Nat.mod_mul_right_div_self,k]
  rw [← e a,h,e]

theorem stream_member (n : ℕ) (l : List ℕ) (j : ℕ) (h : j < l.length) :
    ∃ t ∈ l, zeros n (stream n l >>> (12*n*j)) = zeros n t := by
  induction l generalizing j with
  | nil => simp at h
  | cons a l ih =>
    cases j with
    | zero =>
      refine ⟨a,List.mem_cons_self,?_⟩
      rw [Nat.mul_zero,Nat.shiftRight_zero]
      have same : stream n (a::l) % 2^(12*n) = a % 2^(12*n) := by
        change (a % _ + _ * stream n l) % _ = _
        rw [Nat.add_mul_mod_self_left,Nat.mod_mod]
      unfold zeros
      congr 1
      exact funext fun i => by rw [mask_fields same i.isLt]
    | succ j =>
      obtain ⟨t,m,k⟩ := ih j (by simpa using h)
      refine ⟨t,List.mem_cons_of_mem _ m,?_⟩
      have step : stream n (a::l) >>> (12*n) = stream n l := by
        rw [Nat.shiftRight_eq_div_pow]
        change (a % _ + _ * stream n l) / _ = _
        have p : 0 < (2:ℕ)^(12*n) := by positivity
        rw [Nat.add_mul_div_left _ _ p,Nat.div_eq_of_lt (Nat.mod_lt _ p),zero_add]
      rwa [Nat.mul_succ,add_comm,Nat.shiftRight_add,step]

set_option maxRecDepth 5000 in
theorem stream9_eq : packed9 = stream 3 table9 := by decide +kernel

theorem size9 : table9.length = 380 := by decide +kernel

theorem target9 {j : ℕ} (h : j < 380) :
    ∃ t ∈ table9, zeros 3 (packed9 >>> (36*j)) = zeros 3 t := by
  rw [stream9_eq]
  exact stream_member 3 table9 j (by rw [size9]; exact h)
end

-- LinksCarry
/-! Moving a basis of equations suffices. Equality of subspaces follows by dimension. -/
section
def Stable (P : Submodule F Box → Prop) : Prop :=
  ∀ A, P A → ∀ (e : Box ≃ₗ[F] Box) (C : V ≃ₗ[F] V) (D : Block.Trip ≃ₗ[F] Block.Trip),
    (∀ x : Box, e x = D.toLinearMap.comp (x.comp C.toLinearMap)) → P (A.map e.toLinearMap)

theorem Stable.below {P : Submodule F Box → Prop} (h : Stable P) (d : ℕ) :
    Stable (Below P d) :=
  fun _ g e C D a => g.map e (fun B p => h B p e C D a)

theorem carry {n t r s : ℕ} {A : Submodule F Box} {P : Submodule F Box → Prop}
    (stable : Stable P) (p : P (zeros n t)) (h : ok r s = true)
    (size : finrank F A + n = 12)
    (row : ∀ (x : Box), x ∈ zeros n t → ∀ y : Box,
      (∀ m, eqn m y = eqn (move r s m) x) → y ∈ A) : P A := by
  obtain ⟨e,C,D,a,act⟩ := motion r s h
  have sub : (zeros n t).map e.toLinearMap ≤ A := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := Submodule.mem_map.mp hy
    exact row x hx _ (fun m => by rw [act]; rfl)
  have u := (e.submoduleMap (zeros n t)).finrank_eq
  have v := zeros_bound n t
  have eq := Submodule.eq_of_le_of_finrank_le sub (by omega)
  exact eq ▸ stable _ p e C D a

theorem kill_triple {x : Box} {t n : ℕ} (h : x ∈ zeros n t) (d : 3 ≤ n) (i : ℕ) :
    eqn (triple t i) x = 0 := by
  have f := zeros_iff.mp h
  have g (j : ℕ) (hj : j < n) : eqn (if i.testBit j then field t j else 0) x = 0 := by
    split
    · exact f j hj
    rw [eqn_zero]; rfl
  simp only [triple,Panel.line,eqn_xor,LinearMap.add_apply]
  rw [g 0 (by omega),g 1 (by omega),g 2 (by omega),add_zero,add_zero]

theorem orbit_kill {x : Box} {a b z m : ℕ}
    (u : eqn a x = 0) (v : eqn b x = 0) (g : eqn z x = 0)
    (h : (orbit a b z).testBit m = true) : eqn m x = 0 := by
  simp only [orbit,Nat.testBit_or,Bool.or_eq_true,mark_bit] at h
  rcases h with ((rfl|rfl)|rfl)|rfl <;>
    simp only [eqn_xor,LinearMap.add_apply,u,v,g,add_zero]
end

end Audit43.Binary.Eight.Links
end

noncomputable section
namespace Audit43.Binary.Eight.Links
open Module Expansion Costing Twenty Nineteen Eighteen TwentyOne TwentyTwo TwentyThree Square Fixed
open scoped Classical
open Geo RowEnd Coverage

-- LinksPencils
/-! Read the 24 column-packed pencils as pairs of row-packed equations. -/
section
def pairs24 : List (ℕ × ℕ) :=
  [(1,2),(1,16),(1,18),(1,32),(1,36),(1,288),(1,292),(1,576),
   (1,584),(18,35),(18,36),(18,72),(18,260),(18,288),(18,292),
   (18,320),(18,328),(18,1026),(18,1032),(18,1059),(18,1064),
   (292,568),(292,579),(292,584)]

def agrees (f : Fin 4 → ℕ) (m : ℕ) : Bool :=
  decide (∀ i : Fin 4, digit 0 (f i) = digit i.val m ∧
    digit 1 (f i) = digit i.val (m >>> 4) ∧ digit 2 (f i) = digit i.val (m >>> 8))

theorem bit_eqn (f : Fin 4 → ℕ) (m : ℕ) (h : agrees f m = true) : bitEquation f = eqn m := by
  apply pull_ext
  apply LinearMap.ext
  intro x
  funext i
  obtain ⟨a,b,c⟩ := of_decide_eq_true h i
  rw [pull_bitEquation,rowBit_apply,a,b,c,pull_eqn]
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,vec,mul_comm]

private theorem pair_bound : ∀ i : Fin 24,
    let s := Light.pencils24[i.val]'(by change i.val < 24; exact i.isLt)
    let p := pairs24[i.val]'(by change i.val < 24; exact i.isLt)
    agrees s.col p.1 = true ∧ agrees (fun j => s.col j / 8) p.2 = true ∧
    p.1 < 4096 ∧ p.2 < 4096 ∧ p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ p.1 ≠ p.2 := by
  decide +kernel

theorem pencil_pair (s : Pencil) (m : s ∈ Light.pencils24) :
    ∃ p ∈ pairs24, s.left = eqn p.1 ∧ s.right = eqn p.2 ∧
      p.1 < 4096 ∧ p.2 < 4096 ∧ p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ p.1 ≠ p.2 := by
  obtain ⟨i,h,rfl⟩ := List.mem_iff_getElem.mp m
  obtain ⟨a,b,c⟩ := pair_bound ⟨i,h⟩
  exact ⟨_,List.getElem_mem (l:=pairs24) (n:=i) h,bit_eqn _ _ a,bit_eqn _ _ b,c⟩
end

-- LinksExtension
/-! Every codimension-one child is obtained by appending one twelve-bit equation. -/
section
variable {A B : Submodule F Box} {a b : ℕ}

theorem extension (sub : A ≤ B) (d : finrank F B = finrank F A + 1) :
    ∃ m : ℕ, m < 4096 ∧ A = B ⊓ (eqn m).ker ∧ ¬ B ≤ (eqn m).ker := by
  have need : ∃ l ∈ A.dualAnnihilator, ¬ B ≤ l.ker := by
    by_contra! no
    have back : B ≤ A := by
      intro x m
      rw [← Subspace.dualAnnihilator_dualCoannihilator_eq (W:=A),Submodule.mem_dualCoannihilator]
      exact fun l h => LinearMap.mem_ker.mp (no l h m)
    have small := Submodule.finrank_mono back
    omega
  obtain ⟨l,m,n⟩ := need
  obtain ⟨k,h,rfl⟩ := eqn_all l
  refine ⟨k,h,?_,n⟩
  have inc : A ≤ (eqn k).ker :=
    fun x mx => LinearMap.mem_ker.mpr ((Submodule.mem_dualAnnihilator _).mp m x mx)
  have s := le_inf sub inc
  have lt : (B ⊓ (eqn k).ker : Submodule F Box) < B :=
    lt_of_le_not_ge inf_le_left fun p => n (p.trans inf_le_right)
  have u := Submodule.finrank_lt_finrank_of_lt lt
  have v := Submodule.finrank_mono s
  exact Submodule.eq_of_le_of_finrank_eq s (by omega)

theorem pencil_dim (ha : a < 4096) (hb : b < 4096) (na : a ≠ 0) (nb : b ≠ 0) (ne : a ≠ b) :
    finrank F ((eqn a).ker ⊓ (eqn b).ker : Submodule F Box) = 10 := by
  have x : eqn a ≠ 0 := fun h => na (eqn_inj ha (by decide) (h.trans eqn_zero.symm))
  have y : eqn b ≠ 0 := fun h => nb (eqn_inj hb (by decide) (h.trans eqn_zero.symm))
  have z : eqn a ≠ eqn b := fun h => ne (eqn_inj ha hb h)
  obtain ⟨v,h,k⟩ := RowEnd.separate_dual x z
  have lt : ((eqn a).ker ⊓ (eqn b).ker : Submodule F Box) < (eqn b).ker := by
    apply lt_of_le_not_ge inf_le_right
    intro p
    exact one_ne_zero (h.symm.trans (LinearMap.mem_ker.mp (p (LinearMap.mem_ker.mpr k)).1))
  have hi := Submodule.finrank_lt_finrank_of_lt lt
  have da := Dual.finrank_ker_add_one_of_ne_zero (K:=F) (V₁:=Box) (f:=eqn a) x
  have db := Dual.finrank_ker_add_one_of_ne_zero (K:=F) (V₁:=Box) (f:=eqn b) y
  have t := Submodule.finrank_sup_add_finrank_inf_eq (eqn a).ker (eqn b).ker
  have w := Submodule.finrank_le ((eqn a).ker ⊔ (eqn b).ker : Submodule F Box)
  have dim : finrank F Box = 12 := by rw [finrank_linearMap,vdim]; simp [Block.Trip]
  omega

theorem extension9 (ha : a < 4096) (hb : b < 4096) (na : a ≠ 0) (nb : b ≠ 0) (ne : a ≠ b)
    (sub : A ≤ (eqn a).ker ⊓ (eqn b).ker) (d : finrank F A = 9) :
    ∃ m : ℕ, m < 4096 ∧ A = (eqn a).ker ⊓ (eqn b).ker ⊓ (eqn m).ker ∧
      ¬ ((eqn a).ker ⊓ (eqn b).ker ≤ (eqn m).ker) :=
  extension sub (by rw [pencil_dim ha hb na nb ne,d])
end

end Audit43.Binary.Eight.Links
end

-- LinksRows9_0
/-! Explicit witnesses for all nonzero extensions of a pair of equations. -/
noncomputable section
namespace Audit43.Binary.Eight.Links

set_option maxRecDepth 20000
set_option maxHeartbeats 5000000

def matches9_0 : List ℕ :=
  [0x44401118421004,0x44403118421008,0x62c0131ac1300c,0x44405118421010,0x44407118421014,0x44409118421018,
    0x7640717ac3101c,0x42c0531ac13020,0x72807139612024,0x62c0931ac13028,0x62c0731ac1302c,0x54c05339c23030,
    0x6680711b632034,0x44c09339c23038,0x44c07339c2303c,0x4440b118421040,0x4280b17a412044,0x4440d118421048,
    0x6280d17a41204c,0x4680b11b632050,0x6280b139612054,0x7680d11b632058,0x7280d13961205c,0x4440b119621060,
    0x64c0b37b623064,0x5440d119621068,0x54c0d37b62306c,0x4680b119532070,0x54c0b139523074,0x5680d119532078,
    0x44c0d13952307c,0x4440f118421080,0x44411118421084,0x4280f178d12088,0x54411318d2108c,0x4440f119621090,
    0x64411119621094,0x74c0f37b623098,0x54c1137b62309c,0x4680f11b6320a0,0x6681111b6320a4,0x5280f1396120a8,
    0x728111396120ac,0x42c0f31ac130b0,0x4641117ac310b4,0x6640f17ac310b8,0x62c1131ac130bc,0x42c0b319d130c0,
    0x5640d339d310c4,0x52c0d319d130c8,0x4640b339d310cc,0x4440b318d210d0,0x74c0d378f230d4,0x4440d318d210d8,
    0x74c0b378f230dc,0x4680b158f320e0,0x5280d178d120e4,0x4680d158f320e8,0x5280b178d120ec,0x42c0b31ac130f0,
    0x4640d17ac310f4,0x62c0d31ac130f8,0x6640b17ac310fc,0x56404a7ac31100,0x64406a19621104,0x76408a7ac31108,
    0x76406a7ac3110c,0x56405a3ac31110,0x64407a19621114,0x76409a3ac31118,0x76407a3ac3111c,0x44413118421120,
    0x44415118421124,0x44417118421128,0x62c14b1ac1312c,0x7641317ac31130,0x66814a1b632134,0x5641717ac31138,
    0x5641517ac3113c,0x44419118421140,0x4641933b531144,0x4441b118421148,0x7641b33b53114c,0x5441915a521150,
    0x4641917b531154,0x7441b15a521158,0x7641b17b53115c,0x44419119621160,0x7641913a731164,0x5441b119621168,
    0x5641b13a73116c,0x44419319621170,0x7641937a731174,0x5441b319621178,0x5641b37a73117c,0x4441d118421180,
    0x4441f118421184,0x4641d339d31188,0x5441f118d2118c,0x4441d119621190,0x6441f119621194,0x5641d139d31198,
    0x5441f318d2119c,0x5441d15a5211a0,0x4441f15a5211a4,0x6641d17b5311a8,0x7641f17b5311ac,0x4641d31bf311b0,
    0x5641f17ac311b4,0x7641d17ac311b8,0x7641f33b5311bc,0x44419318d211c0,0x5641b139d311c4,0x4441b318d211c8,
    0x46419139d311cc,0x44419118d211d0,0x4641b339d311d4,0x4441b118d211d8,0x56419339d311dc,0x44419118e211e0,
    0x7641b138f311e4,0x4441b118e211e8,0x76419138f311ec,0x44419318e211f0,0x5641b17ac311f4,0x4441b318e211f8,
    0x7641917ac311fc,0x42c04b1ac13200,0x72806a59612204,0x62c08b1ac13208,0x62c06b1ac1320c,0x42c1331ac13210,
    0x42815139612214,0x62c1731ac13218,0x62c1531ac1321c,0x42c0591ac13220,0x72807a59612224,0x62c0991ac13228,
    0x62c0791ac1322c,0x72813339612230,0x52815339612234,0x62817339612238,0x76415959d3123c,0x52c1935b513240,
    0x5281917a412244,0x62c1b35b513248,0x7281b17a41224c,0x52819159612250,0x62819139612254,0x4281b159612258,
    0x7281b13961225c,0x52c1915b513260,0x52c1913a513264,0x62c1b15b513268,0x72c1b13a51326c,0x52819359612270,
    0x72819339612274,0x4281b359612278,0x6281b33961227c,0x5281d359612280,0x7281f359612284,0x4281d339612288,
    0x6281f33961228c,0x42c1d31ac13290,0x42c1f15b513294,0x62c1d17bf13298,0x62c1f31ac1329c,0x5281d1596122a0,
    0x7281f1596122a4,0x5281d1396122a8,0x7281f1396122ac,0x52c1d35b5132b0,0x42c1f35b5132b4,0x62c1d33bf132b8,
    0x52c1f35bf132bc,0x42c19119d132c0,0x4281b338d122c4,0x52c1b119d132c8,0x42819338d122cc,0x42c1931ac132d0,
    0x7281b178e122d4,0x62c1b31ac132d8,0x72819178e122dc,0x42c19319d132e0,0x4281b178d122e4,0x52c1b319d132e8,
    0x42819178d122ec,0x52c19358f132f0,0x7281b338e122f4,0x52c1b358f132f8,0x72819338e122fc,0x54c04b59c23300,
    0x66806a1b632304,0x44c08b59c23308,0x44c06b59c2330c,0x74c13339c23310,0x6681511b632314,0x64c17339c23318,
    0x64c15339c2331c,0x76413a3ac31320,0x6681531b632324,0x56417a3ac31328,0x56415a3ac3132c,0x54c05959c23330,
    0x66807a1b632334,0x44c09959c23338,0x44c07959c2333c,0x56819158432340,0x44c19339523344,0x5681b158432348,
    0x54c1b33952334c,0x4681911b632350,0x64c1937b623354,0x7681b11b632358,0x54c1b37b62335c,0x4681931b632360,
    0x64c1913b623364,0x7681b31b632368,0x54c1b13b62336c,0x46819119532370,0x54c19139523374,0x5681b119532378,
    0x44c1b13952337c,0x5681d158f32380,0x54c1f339c23384,0x44c1d339c23388,0x6681f158f3238c,0x4681d31b632390,
    0x6681f31b632394,0x74c1d13b623398,0x54c1f13b62339c,0x4681d11b6323a0,0x6681f11b6323a4,0x74c1d37b6233a8,
    0x54c1f37b6233ac,0x5681d358f323b0,0x74c1f378f233b4,0x44c1d378f233b8,0x6681f358f323bc,0x5681915ae323c0,
    0x54c1b339c233c4,0x7681b15ae323c8,0x44c19339c233cc,0x56819358f323d0,0x74c1b138f233d4,0x5681b358f323d8,
    0x74c19138f233dc,0x56819158f323e0,0x74c1b378f233e4,0x5681b158f323e8,0x74c19378f233ec,0x4681931ae323f0,
    0x74c1b33ae233f4,0x6681b31ae323f8,0x54c1933ae233fc,0x4440ab3a421400,0x4280aa7a412404,0x6440cb3a421408,
    0x6280ca7a41240c,0x54418a3a421410,0x46418b5b531414,0x7441aa3a421418,0x7641ab5b53141c,0x52c18b3b513420,
    0x52818a7a412424,0x62c1ab3b513428,0x7281aa7a41242c,0x56818a38432430,0x44c18b59523434,0x5681aa38432438,
    0x54c1ab5952343c,0x4440b97a421440,0x4280ba3a412444,0x6440d97a421448,0x6280da3a41244c,0x5441997a521450,
    0x4641995b531454,0x7441b97a521458,0x7641b95b53145c,0x52c1997b513460,0x52c1993b513464,0x62c1b97b513468,
    0x62c1b93b51346c,0x56819a78432470,0x44c19959523474,0x5681ba78432478,0x54c1b95952347c,0x44421118421480,
    0x46821158432484,0x46821138432488,0x4682117843248c,0x4682111a432490,0x4282115a412494,0x6282113a412498,
    0x6282117a41249c,0x4442111a4214a0,0x4442115a4214a4,0x6442113a4214a8,0x64c2117a4234ac,0x42c2191ac134b0,
    0x44c21959c234b4,0x6642193ac314b8,0x7442197bc214bc,0x468213184324c0,0x468213584324c4,0x468213784324c8,
    0x468213384324cc,0x4682131a4324d0,0x4282135a4124d4,0x6282137a4124d8,0x6282133a4124dc,0x4442131a4214e0,
    0x4442135a4214e4,0x6442137a4214e8,0x64c2133a4234ec,0x42c20b1ac134f0,0x44c20b59c234f4,0x66420b7ac314f8,
    0x74420b3bc214fc,0x4680aa1b632500,0x6280aa59612504,0x7680ca1b632508,0x7280ca5961250c,0x54418a3a521510,
    0x46418a7b531514,0x7441aa3a521518,0x7641aa7b53151c,0x42818b1b712520,0x62818a59612524,0x7281ab1b712528,
    0x7281aa5961252c,0x46818a1b632530,0x64c18b7b623534,0x7681aa1b632538,0x54c1ab7b62353c,0x54419a7a521540,
    0x46419a3b531544,0x7441ba7a521548,0x7641ba3b53154c,0x4680ba1b632550,0x6280ba59612554,0x7680da1b632558,
    0x7280da5961255c,0x46819a1b632560,0x64c1993b623564,0x7681ba1b632568,0x54c1b93b62356c,0x4281991b712570,
    0x62819a59612574,0x7281b91b712578,0x7281ba5961257c,0x44421918d21580,0x74c21958f23584,0x44c21938f23588,
    0x72c21978f1358c,0x42c2191bf13590,0x56421959d31594,0x56421939d31598,0x42c2197bf1359c,0x4682111b6325a0,
    0x5442115a5215a4,0x528211396125a8,0x6642117b5315ac,0x42c2111a7135b0,0x5642115a5315b4,0x6642113a5315b8,
    0x7642117a5315bc,0x42c20b1bf135c0,0x56420b59d315c4,0x56420b79d315c8,0x42c20b3bf135cc,0x44420b18d215d0,
    0x54420b58d215d4,0x44c20b78f235d8,0x72c20b38f135dc,0x42c2131a7135e0,0x5642135a5315e4,0x6642137a5315e8,
    0x7642133a5315ec,0x4682131b6325f0,0x628213596125f4,0x7682137b6325f8,0x728213396125fc,0x4440aa19621600,
    0x64c0ab7b623604,0x5440ca19621608,0x54c0cb7b62360c,0x44418a19621610,0x76418a5a731614,0x5441aa19621618,
    0x5641aa5a73161c,0x42c18a1a513620,0x52c18a5b513624,0x62c1aa1a513628,0x62c1aa5b51362c,0x46818b1b632630,
    0x74c18a79623634,0x7681ab1b632638,0x64c1aa7962363c,0x42c19a1a513640,0x52c19a5b513644,0x62c1ba1a513648,
    0x62c1ba5b51364c,0x4681991b632650,0x74c19a39623654,0x7681b91b632658,0x64c1ba3962365c,0x4440ba19621660,
    0x64c0b93b623664,0x5440da19621668,0x54c0d93b62366c,0x44419a19621670,0x64419a59621674,0x5441ba19621678,
    0x7441ba5962167c,0x46421918f31680,0x76821958f32684,0x42821938d12688,0x52821978d1268c,0x44421119621690,
    0x52c2115b513694,0x74c2113b623698,0x54c2197be2369c,0x42c21919d136a0,0x52c21959d136a4,0x7642193bf316a8,
    0x4642197bf316ac,0x42c2111a5136b0,0x52c2115a5136b4,0x62c2113a5136b8,0x5642117a7316bc,0x42c20b19d136c0,
    0x64c20b5ae236c4,0x76420b7bf316c8,0x46420b3bf316cc,0x42c2131a5136d0,0x52c2135a5136d4,0x62c2137a5136d8,
    0x72c2133a5136dc,0x46420b18f316e0,0x76820b58f326e4,0x42820b78d126e8,0x52820b38d126ec,0x444213196216f0,
    0x52c2135b5136f4,0x74c2137b6236f8,0x54c20b3be236fc,0x4680aa19532700,0x54c0aa59523704,0x5680ca19532708,
    0x44c0ca5952370c,0x44418a1b721710,0x64418b79621714,0x7441aa1b721718,0x7441ab7962171c,0x52818b39612720,
    0x72818b59612724,0x4281ab39612728,0x6281ab5961272c,0x46818a19532730,0x54c18a59523734,0x5681aa19532738,
    0x44c1aa5952373c,0x46819a19532740,0x54c19a59523744,0x5681ba19532748,0x44c1ba5952374c,0x42c1991a713750,
    0x72819959612754,0x62c1b91a713758,0x6281b95961275c,0x44419a1b721760,0x64419939621764,0x7441ba1b721768,
    0x7441b93962176c,0x4680ba19532770,0x54c0ba59523774,0x5680da19532778,0x44c0da5952377c,0x42c21918e13780,
    0x66421958e31784,0x42c21938e13788,0x62c21978e1378c,0x44421919f21790,0x74421959f21794,0x54421939f21798,
    0x64421979f2179c,0x4682191bd327a0,0x72821959f127a4,0x52821939f127a8,0x62821979f127ac,0x468211195327b0,
    0x54c211595237b4,0x54c211395237b8,0x44c211795237bc,0x468213195327c0,0x54c213595237c4,0x7282137b7127c8,
    0x44c213395237cc,0x46820b1bd327d0,0x72820b59f127d4,0x52820b79f127d8,0x62820b39f127dc,0x44420b19f217e0,
    0x74420b59f217e4,0x54420b79f217e8,0x64420b39f217ec,0x42c20b18e137f0,0x66420b58e317f4,0x42c20b78e137f8,
    0x62c20b38e137fc,0x4440eb18d21800,0x52810a78d12804,0x4280ea78d12808,0x54410b18d2180c,0x4441ca18d21810,
    0x4641eb59d31814,0x5441cb79621818,0x7441eb7962181c,0x5281cb39612820,0x7281eb39612824,0x4281cb59612828,
    0x6281eb5961282c,0x5681ca38f32830,0x54c1eb59c23834,0x44c1cb59c23838,0x6681ea38f3283c,0x46820a18432840,
    0x46820a38432844,0x46820a58432848,0x46820a7843284c,0x44421a18d21850,0x74c21a38f23854,0x44c21a58f23858,
    0x72c21a78f1385c,0x44421a18e21860,0x52821a38d12864,0x46821a58f32868,0x76821a78f3286c,0x42c21a18e13870,
    0x66421a38e31874,0x46421a58e31878,0x62c21a78e1387c,0x4440f918d21880,0x52811a38d12884,0x4280fa38d12888,
    0x54411918d2188c,0x4441da18d21890,0x4641f959d31894,0x5441d939621898,0x7441f93962189c,0x42c1d919d138a0,
    0x4281fa38d128a4,0x4281d9596128a8,0x6281f9596128ac,0x5681da78f328b0,0x54c1f959c238b4,0x44c1d959c238b8,
    0x6681fa78f328bc,0x46821a184328c0,0x46821a784328c4,0x46821a584328c8,0x42821a384128cc,0x44420a18d218d0,
    0x74c20a78f238d4,0x44c20a58f238d8,0x74c20a38f238dc,0x44420a18e218e0,0x52820a78d128e4,0x46820a58f328e8,
    0x76820a38f328ec,0x46420a18e318f0,0x66420a78e318f4,0x42c20a58e138f8,0x62c20a38e138fc,0x4440ea19621900,
    0x64410a19621904,0x74c0eb7b623908,0x54c10b7b62390c,0x4441ca19621910,0x6441ea19621914,0x5641ca59d31918,
    0x5441eb18d2191c,0x42c1cb1ac13920,0x62c1ea7bf13924,0x72c1ca5b513928,0x62c1eb1ac1392c,0x4681cb1b632930,
    0x6681eb1b632934,0x74c1cb5ae23938,0x5681ea3ae3293c,0x46820a1a432940,0x46820a3a432944,0x62820a5a412948,
    0x62820a7a41294c,0x42c21a1bf13950,0x56421a39d31954,0x56421a59d31958,0x42c21a7bf1395c,0x44420a19621960,
    0x64c20a3b623964,0x72c20a5b513968,0x54c21a7be2396c,0x44421a19f21970,0x74421a39f21974,0x54421a59f21978,
    0x64421a79f2197c,0x4441da19621980,0x6441fa19621984,0x5441da59621988,0x7441fa5962198c,0x4440fa19621990,
    0x64411a19621994,0x74c0f93b623998,0x54c1193b62399c,0x4681d91b6329a0,0x6681f91b6329a4,0x74c1d95ae239a8,
    0x5681fa7ae329ac,0x42c1d91ac139b0,0x62c1fa3bf139b4,0x72c1da5b5139b8,0x62c1f91ac139bc,0x42c20a1bf139c0,
    0x72c20a7bf139c4,0x56420a59d319c8,0x46420a39d319cc,0x42821a1a4129d0,0x46821a7a4329d4,0x62821a5a4129d8,
    0x62821a3a4129dc,0x44420a19f219e0,0x74420a79f219e4,0x54420a59f219e8,0x64420a39f219ec,0x44421a196219f0,
    0x64c21a7b6239f4,0x54421a596219f8,0x54c20a3be239fc,0x4680ea1b632a00,0x66810a1b632a04,0x5280ea59612a08,
    0x72810a59612a0c,0x5441ca3a521a10,0x4441ea3a521a14,0x6641ca7b531a18,0x7641ea7b531a1c,0x5281cb38d12a20,
    0x42c1ea79d13a24,0x5281ca59612a28,0x7281ea59612a2c,0x4681ca1b632a30,0x6681ea1b632a34,0x74c1cb7b623a38,
    0x54c1eb7b623a3c,0x44c20a1a423a40,0x44420a3a421a44,0x64420a5a421a48,0x64420a7a421a4c,0x46820a1b632a50,
    0x54420a3a521a54,0x52820a59612a58,0x66420a7b531a5c,0x44c21a1ae23a60,0x52c21a39d13a64,0x64c21a5ae23a68,
    0x46421a7bf31a6c,0x42821a19f12a70,0x72821a39f12a74,0x52821a59f12a78,0x62821a79f12a7c,0x5281d978d12a80,
    0x42c1fa39d13a84,0x5281da59612a88,0x7281fa59612a8c,0x4681da1b632a90,0x6681fa1b632a94,0x74c1d93b623a98,
    0x54c1f93b623a9c,0x4680fa1b632aa0,0x66811a1b632aa4,0x5280fa59612aa8,0x72811a59612aac,0x5441da7a521ab0,
    0x4441fa7a521ab4,0x6641da3b531ab8,0x7641fa3b531abc,0x44c20a1ae23ac0,0x52c20a79d13ac4,0x64c20a5ae23ac8,
    0x42c20a39d13acc,0x42820a19f12ad0,0x72820a79f12ad4,0x52820a59f12ad8,0x62820a39f12adc,0x44c21a1a423ae0,
    0x44421a7a421ae4,0x64421a5a421ae8,0x64421a3a421aec,0x46821a1b632af0,0x54421a7a521af4,0x52821a59612af8,
    0x66421a3b531afc,0x42c0eb1ac13b00,0x46410a7ac31b04,0x6640ea7ac31b08,0x62c10b1ac13b0c,0x5641cb3bf31b10,
    0x5641ea7ac31b14,0x7641ca7ac31b18,0x7641eb5b531b1c,0x52c1cb3b513b20,0x42c1eb3b513b24,0x72c1cb7bf13b28,
    0x52c1eb3bf13b2c,0x5681cb38f32b30,0x74c1eb78f23b34,0x44c1cb78f23b38,0x6681eb38f32b3c,0x42821a1bc12b40,
    0x46421a3ac31b44,0x72821a5bc12b48,0x74421a7bc21b4c,0x46420a1a531b50,0x56420a3a531b54,0x62c20a5a713b58,
    0x76420a7a531b5c,0x42c20a1a513b60,0x52c20a3a513b64,0x62c20a5a513b68,0x56420a7a731b6c,0x46820a19532b70,
    0x54c20a39523b74,0x54c20a59523b78,0x44c20a79523b7c,0x5681d978f32b80,0x74c1f938f23b84,0x44c1d938f23b88,
    0x6681f978f32b8c,0x52c1d97b513b90,0x42c1f97b513b94,0x72c1d93b513b98,0x62c1f93b513b9c,0x5441d97a521ba0,
    0x5641fa3ac31ba4,0x7641da3ac31ba8,0x7641f95b531bac,0x42c0f91ac13bb0,0x46411a3ac31bb4,0x6640fa3ac31bb8,
    0x62c1191ac13bbc,0x46821a19532bc0,0x74421a7b721bc4,0x54c21a59523bc8,0x44c21a39523bcc,0x42c21a1a513bd0,
    0x52c21a7a513bd4,0x66421a5a731bd8,0x56421a3a731bdc,0x46421a1a531be0,0x56421a7a531be4,0x62c21a5a713be8,
    0x76421a3a531bec,0x46420a1ac31bf0,0x46420a7ac31bf4,0x72820a5bc12bf8,0x74420a3bc21bfc,0x42c0ab19d13c00,
    0x5640cb59d31c04,0x52c0cb19d13c08,0x4640ab59d31c0c,0x44418b18d21c10,0x5641aa59d31c14,0x4441ab18d21c18,
    0x46418a59d31c1c,0x52818b38d12c20,0x42c1aa79d13c24,0x5281ab38d12c28,0x52c18a79d13c2c,0x56818a3ae32c30,
    0x54c1ab59c23c34,0x7681aa3ae32c38,0x44c18b59c23c3c,0x46820b18432c40,0x46820b38432c44,0x46820b78432c48,
    0x46820b58432c4c,0x42c2131bf13c50,0x56421339d31c54,0x56421379d31c58,0x42c2135bf13c5c,0x42c21319d13c60,
    0x7642133bf31c64,0x7642137bf31c68,0x44c2135ae23c6c,0x42820b1b712c70,0x54c20b39523c74,0x56820b79532c78,
    0x44c20b59523c7c,0x46821918432c80,0x46821978432c84,0x44c21938423c88,0x42821958412c8c,0x42c2111bf13c90,
    0x72c2117bf13c94,0x56421139d31c98,0x46421159d31c9c,0x42c21119d13ca0,0x7642117bf31ca4,0x64c2113ae23ca8,
    0x42c21159d13cac,0x4442191b721cb0,0x7442197b721cb4,0x54c21939523cb8,0x44c21959523cbc,0x42c0b919d13cc0,
    0x5640d959d31cc4,0x52c0d919d13cc8,0x4640b959d31ccc,0x44419918d21cd0,0x5641ba59d31cd4,0x4441b918d21cd8,
    0x46419a59d31cdc,0x52c19a7bf13ce0,0x42c1ba39d13ce4,0x62c1ba7bf13ce8,0x52c19a39d13cec,0x56819a7ae32cf0,
    0x54c1b959c23cf4,0x7681ba7ae32cf8,0x44c19959c23cfc,0x4440ab18d21d00,0x74c0cb78f23d04,0x4440cb18d21d08,
    0x74c0ab78f23d0c,0x44418a18d21d10,0x4641ab59d31d14,0x4441aa18d21d18,0x56418b59d31d1c,0x42c18b1ac13d20,
    0x7281aa78e12d24,0x62c1ab1ac13d28,0x72818a78e12d2c,0x56818b38f32d30,0x74c1aa58f23d34,0x5681ab38f32d38,
    0x74c18a58f23d3c,0x42820b1a412d40,0x42820b3a412d44,0x62820b7a412d48,0x62820b5a412d4c,0x44421318d21d50,
    0x54421338d21d54,0x44c21378f23d58,0x74c21358f23d5c,0x42c20b1a513d60,0x52c20b3a513d64,0x66420b7a731d68,
    0x72c20b5a513d6c,0x4682131bd32d70,0x72821339f12d74,0x52821379f12d78,0x62821359f12d7c,0x44421118d21d80,
    0x54421178d21d84,0x44c21138f23d88,0x74c21158f23d8c,0x4282191a412d90,0x4682197a432d94,0x6282193a412d98,
    0x6282195a412d9c,0x42821119f12da0,0x72821179f12da4,0x52821139f12da8,0x62821159f12dac,0x42c2191a513db0,
    0x7642197a731db4,0x6642193a731db8,0x72c2195a513dbc,0x44419a18d21dc0,0x4641b959d31dc4,0x4441ba18d21dc8,
    0x56419959d31dcc,0x4440b918d21dd0,0x74c0d938f23dd4,0x4440d918d21dd8,0x74c0b938f23ddc,0x56819978f32de0,
    0x74c1ba58f23de4,0x5681b978f32de8,0x74c19a58f23dec,0x42c1991ac13df0,0x7281ba38e12df4,0x62c1b91ac13df8,
    0x72819a38e12dfc,0x4680aa38f32e00,0x5280ca78d12e04,0x4680ca38f32e08,0x5280aa78d12e0c,0x44418a18e21e10,
    0x7641aa58f31e14,0x4441aa18e21e18,0x76418a58f31e1c,0x42c18b19d13e20,0x4281aa78d12e24,0x52c1ab19d13e28,
    0x42818a78d12e2c,0x56818a38f32e30,0x74c1ab78f23e34,0x5681aa38f32e38,0x74c18b78f23e3c,0x44c20b1a423e40,
    0x44420b3a421e44,0x64420b7a421e48,0x64420b5a421e4c,0x42c20b1a713e50,0x56420b3a531e54,0x66420b7a531e58,
    0x52c20b5a713e5c,0x44421318e21e60,0x52821338d12e64,0x42821378d12e68,0x76821358f32e6c,0x44421319f21e70,
    0x74421339f21e74,0x54421379f21e78,0x64421359f21e7c,0x44421118e21e80,0x52821178d12e84,0x42821138d12e88,
    0x76821158f32e8c,0x44421119f21e90,0x74421179f21e94,0x54421139f21e98,0x64421159f21e9c,0x44c2191a423ea0,
    0x4442197a421ea4,0x6442193a421ea8,0x6442195a421eac,0x42c2191a713eb0,0x5642197a531eb4,0x6642193a531eb8,
    0x52c2195a713ebc,0x42c19919d13ec0,0x4281ba38d12ec4,0x52c1b919d13ec8,0x42819a38d12ecc,0x56819a78f32ed0,
    0x74c1b938f23ed4,0x5681ba78f32ed8,0x74c19938f23edc,0x4680ba78f32ee0,0x5280da38d12ee4,0x4680da78f32ee8,
    0x5280ba38d12eec,0x44419a18e21ef0,0x7641ba58f31ef4,0x4441ba18e21ef8,0x76419a58f31efc,0x42c0ab1ac13f00,
    0x4640ca7ac31f04,0x62c0cb1ac13f08,0x6640aa7ac31f0c,0x46418b18f31f10,0x5641aa7ac31f14,0x4641ab18f31f18,
    0x76418a7ac31f1c,0x52c18b38f13f20,0x7281ab58e12f24,0x52c1ab38f13f28,0x72818b58e12f2c,0x46818b1ae32f30,
    0x74c1ab5ae23f34,0x6681ab1ae32f38,0x54c18b5ae23f3c,0x42c2131ac13f40,0x44c21339c23f44,0x6642137ac31f48,
    0x7442135bc21f4c,0x46820b1b632f50,0x62820b39612f54,0x64420b7a521f58,0x72820b59612f5c,0x44c2131be23f60,
    0x52c20b3b513f64,0x74c20b7b623f68,0x54c2135be23f6c,0x42c21318e13f70,0x66421338e31f74,0x42c21378e13f78,
    0x62c21358e13f7c,0x42c21118e13f80,0x66421178e31f84,0x42c21138e13f88,0x62c21158e13f8c,0x44c2111be23f90,
    0x52c2197b513f94,0x74c2193b623f98,0x54c2115be23f9c,0x4682191b632fa0,0x5442197a521fa4,0x52821939612fa8,
    0x72821959612fac,0x4642111ac31fb0,0x4642117ac31fb4,0x7282113bc12fb8,0x7442115bc21fbc,0x4681991ae32fc0,
    0x74c1b95ae23fc4,0x6681b91ae32fc8,0x54c1995ae23fcc,0x52c19978f13fd0,0x7281b958e12fd4,0x52c1b978f13fd8,
    0x72819958e12fdc,0x46419918f31fe0,0x5641ba3ac31fe4,0x4641b918f31fe8,0x76419a3ac31fec,0x42c0b91ac13ff0,
    0x4640da3ac31ff4,0x62c0d91ac13ff8,0x6640ba3ac31ffc]

theorem row9_0 : row9 packed9 1 2 matches9_0 = true := by decide +kernel

def matches9_1 : List ℕ :=
  [0x28405118421002,0x3a4051373a1004,0x2a40517bce1006,0x2a405372961008,0x3840531c5f100a,0x3840511479100c,
    0x3a40533fa6100e,0x230052a8521020,0x2b0051a8521022,0x44423118421024,0x62c232b9471026,0x42c230f2961028,
    0x44c231d296102a,0x74c231dfa6102c,0x72c232bfa6102e,0x334050b73a1040,0x668231e9471042,0x394053d73a1044,
    0x628232e9471046,0x664231373a1048,0x728230ec5f104a,0x644231173a104c,0x768233ec5f104e,0x234052fbce1060,
    0x66423339471062,0x64423119471064,0x294053dbce1066,0x528230e29c1068,0x54c233dfda106a,0x5642317bce106c,
    0x568233e29c106e,0x234050f2961080,0x46423372961082,0x62c230b73a1084,0x54c233d7d81086,0x294051d2961088,
    0x4442331296108a,0x64c233d73a108c,0x52c230b7d8108e,0x330050ec5f10a0,0x52c232f5b210a2,0x7442331c5f10a4,
    0x64c231db8c10a6,0x54c23195b210a8,0x3b0053ec5f10aa,0x62c232bb8c10ac,0x72c230bd5b10ae,0x330052e47910c0,
    0x728232abe310c2,0x628230a73a10c4,0x52c232fbce10c6,0x644231147910c8,0x54c233dbce10ca,0x3b0053e47910cc,
    0x768233abe310ce,0x334052bfa610e0,0x7642333fa610e2,0x7442331d5b10e4,0x54423157d810e6,0x56423337d810e8,
    0x7642313d5b10ea,0x74c231dbe310ec,0x394051dfa610ee,0x44425118421100,0x44427118421102,0x564271373a1104,
    0x5642717bce1106,0x76427372961108,0x7442731c5f110a,0x5442711479110c,0x7642733fa6110e,0x628272a8521120,
    0x468271a8521122,0x44429118421124,0x42c292b9471126,0x52c290f2961128,0x54c291d296112a,0x64c291dfa6112c,
    0x52c292bfa6112e,0x52c270b73a1140,0x768291e9471142,0x64c273d73a1144,0x528292e9471146,0x664291373a1148,
    0x628290ec5f114a,0x644291173a114c,0x468293ec5f114e,0x72c272fbce1160,0x46429339471162,0x64429119471164,
    0x74c273dbce1166,0x428290e29c1168,0x64c293dfda116a,0x4642917bce116c,0x668293e29c116e,0x52c270f2961180,
    0x76429372961182,0x62c290b73a1184,0x64c293d7d81186,0x54c271d2961188,0x6442931296118a,0x54c293d73a118c,
    0x52c290b7d8118e,0x428270ec5f11a0,0x62c292f5b211a2,0x5442931c5f11a4,0x74c291db8c11a6,0x54c29195b211a8,
    0x668273ec5f11aa,0x42c292bb8c11ac,0x72c290bd5b11ae,0x628272e47911c0,0x528292abe311c2,0x628290a73a11c4,
    0x62c292fbce11c6,0x644291147911c8,0x64c293dbce11ca,0x668273e47911cc,0x568293abe311ce,0x72c272bfa611e0,
    0x5642933fa611e2,0x5442931d5b11e4,0x44429157d811e6,0x76429337d811e8,0x7642913d5b11ea,0x64c291dbe311ec,
    0x44c271dfa611ee,0x4442b118421200,0x4282b2a8521202,0x4442d118421204,0x5642d178521206,0x5442d115b21208,
    0x5642d175b2120a,0x4642d13ea2120c,0x4442d15ea2120e,0x4442b318521220,0x4442b35ea21222,0x5442d318521224,
    0x4442d358421226,0x4642d374b21228,0x5642d335a2122a,0x4442d31ea2122c,0x4442d35ea2122e,0x5282d0a8521240,
    0x5282d2a8521242,0x5682d1a8521244,0x5682d3a8521246,0x4442f118421248,0x4682f3eea2124a,0x4282f0eea2124c,
    0x6642f17852124e,0x52c2d0f8521260,0x4282d2e8421262,0x54c2d398521264,0x4682d1e8421266,0x6442f318521268,
    0x4682f1aea2126a,0x7682f3a5b2126c,0x4282f2aea2126e,0x5282d0a5b21280,0x52c2d2f5b21282,0x6282f0a8521284,
    0x6282f2a8521286,0x54c2d195b21288,0x54c2d3d5b2128a,0x6682f1a852128c,0x6682f3a852128e,0x42c2d0f4b212a0,
    0x42c2d2b4b212a2,0x44c2f3dea212a4,0x4282f2e84212a6,0x44c2d394b212a8,0x44c2d1d4b212aa,0x42c2f0bea212ac,
    0x4682f1e84212ae,0x4282d0aea212c0,0x4282d2aea212c2,0x4442f15ea212c4,0x4442f11ea212c6,0x4642f17ea212c8,
    0x4642f13ea212ca,0x4682d1aea212cc,0x44c2d3dea212ce,0x42c2d0fea212e0,0x42c2d2bea212e2,0x62c2f0f85212e4,
    0x74c2f195b212e6,0x64c2f3985212e8,0x72c2f2f5b212ea,0x44c2d39ea212ec,0x44c2d1dea212ee,0x4282b0a8531300,
    0x6682b3abe31302,0x5642d138531304,0x4442d159531306,0x5442d157831308,0x4642d13783130a,0x4642d17ac3130c,
    0x4642d17be3130e,0x64c2b39be31320,0x7442b358531322,0x6642d379531324,0x6442d358531326,0x6642d337831328,
    0x7642d37783132a,0x7442d31be3132c,0x7642d33be3132e,0x5282d0a8531340,0x62c2d2f9531342,0x5682d1a8531344,
    0x64c2d3d9531346,0x6442f118531348,0x44c2f39be3134a,0x6642f13853134c,0x42c2f2bbe3134e,0x4282d0e9531360,
    0x72c2d2b8531362,0x6682d3e9531364,0x44c2d1d8531366,0x64c2f1dac31368,0x5442f35853136a,0x62c2f2f9e3136c,
    0x62c2f0fac3136e,0x52c2d0f7831380,0x62c2d2b7831382,0x6282f0a8531384,0x5682f3ebe31386,0x54c2d1d7831388,
    0x7682d3e783138a,0x6682f1a853138c,0x5282f2ebe3138e,0x4282d0a78313a0,0x6282d2a78313a2,0x4682f3abe313a4,
    0x5682f3aac313a6,0x6682d3a78313a8,0x4682d1a78313aa,0x5282f2aac313ac,0x4282f2abe313ae,0x42c2d0fac313c0,
    0x7282d2abe313c2,0x4642f37ac313c4,0x54c2f1d78313c6,0x7442f15be313c8,0x5442f31ac313ca,0x44c2d1dac313cc,
    0x7682d3abe313ce,0x42c2d0fbe313e0,0x72c2d2bbe313e2,0x4642f33be313e4,0x42c2f2b85313e6,0x5442f35be313e8,
    0x74c2f1d85313ea,0x74c2d39be313ec,0x44c2d1dbe313ee,0x4682b1a42f1400,0x4642d13f241402,0x4282b2a42f1404,
    0x4442d15f241406,0x4642d1342f1408,0x4442d11c28140a,0x4442d1542f140c,0x4642d17c28140e,0x42c2d0bf241420,
    0x4682d1af241422,0x4282d2af241424,0x44c2d3df241426,0x52c2f0f42f1428,0x54c2f1d42f142a,0x52c2f2b42f142c,
    0x54c2f3942f142e,0x4642b3742f1440,0x4642d37f241442,0x44c2b1d42f1444,0x4642d33f241446,0x4642d3742f1448,
    0x4442d31c28144a,0x4642d3342f144c,0x4642d33c28144e,0x4282d0ef241460,0x44c2d39f241462,0x42c2d2bf241464,
    0x44c2d1df241466,0x52c2f0b42f1468,0x54c2f3d42f146a,0x4282f2e428146c,0x4682f1e428146e,0x42c2d0b42f1480,
    0x4442f114281482,0x4282d2a42f1484,0x5642f1342f1486,0x4682d1a42f1488,0x5442f1542f148a,0x44c2d3d42f148c,
    0x7642f3372b148e,0x4282d0ac2814a0,0x44c2f1942814a2,0x4282d2ac2814a4,0x5682f3e42f14a6,0x5282f0e42f14a8,
    0x4682d1ac2814aa,0x72c2f0b72b14ac,0x4682d3ac2814ae,0x42c2d0f42f14c0,0x5642f3342f14c2,0x42c2d2b42f14c4,
    0x5642f3742f14c6,0x44c2d3942f14c8,0x6642f1372a14ca,0x44c2d1d42f14cc,0x5442f3142f14ce,0x42c2d0fc2814e0,
    0x64c2f1d72a14e2,0x42c2d2bc2814e4,0x5682f1a42f14e6,0x72c2f2b72b14e8,0x44c2d39c2814ea,0x5282f2a42f14ec,
    0x44c2d1dc2814ee,0x4642b1373a1500,0x5442d158371502,0x74c2b3d73a1504,0x4442d118371506,0x5642d1773a1508,
    0x4642d17c3a150a,0x4642d1373a150c,0x5442d11c3a150e,0x5282d0e8371520,0x54c2d1d8371522,0x7282d2e8371524,
    0x7682d3e8371526,0x4682f3ec3a1528,0x4282f2ec3a152a,0x6682f1ec3a152c,0x6282f0ec3a152e,0x5282b0ec3a1540,
    0x6642d37c351542,0x5682b1ec3a1544,0x7642d33c351546,0x7642d3363b1548,0x7642d33c3a154a,0x7442d3163f154c,
    0x7442d31c3a154e,0x42c2d0b8371560,0x74c2d3d8371562,0x72c2d2f8371564,0x44c2d198371566,0x7682f1ac3a1568,
    0x5682f1a73a156a,0x5282f0a73a156c,0x7282f0ac3a156e,0x4282d0e63b1580,0x44c2f3dc3a1582,0x72c2d2b63b1584,
    0x74c2f19c3a1586,0x44c2d1d63b1588,0x42c2f2fc3a158a,0x6682d3e63b158c,0x72c2f0bc3a158e,0x4282d0ec3a15a0,
    0x64c2f3d73a15a2,0x6282d2ec3a15a4,0x54c2f1973a15a6,0x62c2f2f73a15a8,0x4682d1ec3a15aa,0x52c2f0b73a15ac,
    0x6682d3ec3a15ae,0x42c2d0b73a15c0,0x64c2f1dc3a15c2,0x72c2d2f73a15c4,0x5442f1173a15c6,0x74c2d3d73a15c8,
    0x5642f1373a15ca,0x4682d1a73a15cc,0x4642f1773a15ce,0x52c2d0bc3a15e0,0x6442f15c3a15e2,0x62c2d2fc3a15e4,
    0x7442f11c3a15e6,0x7642f13c3a15e8,0x64c2d3dc3a15ea,0x6642f17c3a15ec,0x54c2d19c3a15ee,0x4682b1abdf1600,
    0x5642d179571602,0x5442d119571604,0x4642b17bce1606,0x4642d176ec1608,0x4442d11bdf160a,0x5642d17bce160c,
    0x4442d116ec160e,0x52c2d0f9571620,0x5682d1e8571622,0x54c2d399571624,0x5282d2e8571626,0x54c2f1dbdf1628,
    0x52c2f0fbdf162a,0x44c2f196ec162c,0x54c2f39bdf162e,0x5282d0a9571640,0x5682d3a9571642,0x5682d1a9571644,
    0x5282d2a9571646,0x74c2f3dbce1648,0x7642f17957164a,0x72c2f2fbce164c,0x4442f31a64164e,0x4642b37bdf1660,
    0x5442d358571662,0x5442d319571664,0x44c2b1dbdf1666,0x4642d336ec1668,0x4642d37bdf166a,0x4442d35bdf166c,
    0x4442d316ec166e,0x4282d0e6ec1680,0x4642f376ec1682,0x5682f3ebdf1684,0x4282d2e6ec1686,0x4682d1e6ec1688,
    0x4442f356ec168a,0x5282f2ebdf168c,0x4682d3e6ec168e,0x4282d0abdf16a0,0x7642f17bce16a2,0x4682f1e6ec16a4,
    0x52c2d2fbce16a6,0x5442f15bdf16a8,0x4682d1abdf16aa,0x54c2d3dbce16ac,0x4282f0e6ec16ae,0x42c2d0fbdf16c0,
    0x62c2f2f85716c2,0x5642f37bdf16c4,0x4282d2ebdf16c6,0x5442f35bdf16c8,0x44c2d39bdf16ca,0x44c2d1dbdf16cc,
    0x4282f0a6ec16ce,0x42c2d0b6ec16e0,0x5682f3abdf16e2,0x5682f1abdf16e4,0x42c2d2f6ec16e6,0x44c2d3d6ec16e8,
    0x4442f156ec16ea,0x5282f2abdf16ec,0x44c2d196ec16ee,0x4442b119471700,0x4642d178561702,0x4442d119471704,
    0x6682b3abde1706,0x4642d134de1708,0x5442d11bde170a,0x4642d17bde170c,0x5642d174b8170e,0x4282d0e8561720,
    0x5682d1e9471722,0x6682d3e8561724,0x7282d2e9471726,0x74c2f1dbde1728,0x7642f33947172a,0x42c2f2bbde172c,
    0x6442f35947172e,0x4282d0a9471740,0x7682d3ee741742,0x4682d1a9471744,0x7282d2ee741746,0x5442f119471748,
    0x52c2f0bade174a,0x62c2f2fade174c,0x54c2f19ade174e,0x64c2b39bde1760,0x7442d359471762,0x7442d35e741764,
    0x7282b2e9471766,0x7642d374b81768,0x7442d31bde176a,0x7642d33bde176c,0x7442d354b8176e,0x4282d0a4b81780,
    0x7682f1ebde1782,0x5282f0a9471784,0x72c2d2f4b81786,0x44c2d194b81788,0x7282f0ebde178a,0x5682f1a947178c,
    0x6682d3a4b8178e,0x5282d0abde17a0,0x72c2f2b94717a2,0x5642f13ade17a4,0x72c2d2fade17a6,0x4442f15ade17a8,
    0x44c2d19ade17aa,0x7682d3abde17ac,0x44c2f1d94717ae,0x42c2d0fbde17c0,0x4642f33bde17c2,0x5642f37bde17c4,
    0x72c2d2bbde17c6,0x5442f35bde17c8,0x74c2d39bde17ca,0x44c2d1dbde17cc,0x4442f31bde17ce,0x52c2d0f4b817e0,
    0x6282f2e94717e2,0x6682f1abde17e4,0x62c2d2b4de17e6,0x64c2d394de17e8,0x4682f1e94717ea,0x7282f2aade17ec,
    0x54c2d1d4b817ee,0x4642b1326e1800,0x5642d172871802,0x4642d1726e1804,0x5642d132c91806,0x4442b1529c1808,
    0x4642d13286180a,0x4642d1326e180c,0x5442d1529c180e,0x42c2d0f2961820,0x44c2d1d2961822,0x5442f312961824,
    0x5642f332961826,0x42c2d2b2961828,0x4682d3e296182a,0x74c2f3d29c182c,0x5642f37296182e,0x4282d0e26e1840,
    0x4282f2a2861842,0x4682d1e26e1844,0x72c2f0b2c91846,0x4282d2e26e1848,0x74c2f3d2c9184a,0x4682d3e26e184c,
    0x4682f1a286184e,0x52c2d0b2c91860,0x52c2f2b2961862,0x54c2f392961864,0x5682d1a2c91866,0x52c2d2f29c1868,
    0x52c2f0f296186a,0x54c2f1d296186c,0x54c2d3d29c186e,0x4642b372961880,0x4642d332961882,0x4442d3526e1884,
    0x5642d3729c1886,0x44c2b1d2961888,0x4642d37296188a,0x4642d3726e188c,0x5642d332c9188e,0x42c2d0b28618a0,
    0x44c2d3d28618a2,0x42c2f2f26e18a4,0x44c2f1926e18a6,0x52c2d2f28718a8,0x4682d1a28618aa,0x42c2f0b26e18ac,
    0x44c2f3d26e18ae,0x42c2d0b26e18c0,0x7682f3e29c18c2,0x44c2d3d26e18c4,0x7282f0e29c18c6,0x42c2d2f26e18c8,
    0x5282f0e29618ca,0x4682d1a26e18cc,0x5682f3e29618ce,0x5282d0e29c18e0,0x7642f3729c18e2,0x7442f3129c18e4,
    0x5682d3e29c18e6,0x52c2d2b2c918e8,0x42c2f0b28618ea,0x7642f332c918ec,0x54c2d1d2c918ee,0x4642b1336b1900,
    0x5442d113f51902,0x4442d1536b1904,0x5642d1739e1906,0x5442b153f51908,0x4442d153f5190a,0x5642d1336b190c,
    0x4442d1139e190e,0x52c2d0b3f51920,0x54c2d193f51922,0x6642f173f51924,0x6442f153f51926,0x62c2d2f3f51928,
    0x64c2d3d3f5192a,0x7282f0e36b192c,0x7442f113f5192e,0x4282d0e36b1940,0x62c2f0f3f51942,0x44c2d1d36b1944,
    0x64c2f1d3f51946,0x72c2d2b36b1948,0x4442f3136b194a,0x6682d3e36b194c,0x4642f3336b194e,0x52c2d0f39e1960,
    0x6282f0e3f51962,0x6682f1e3f51964,0x54c2d1d39e1966,0x6282d2a39d1968,0x4282f2e3f5196a,0x4682f3e3f5196c,
    0x64c2d3939e196e,0x5282b0e3f51980,0x6642d373f51982,0x6442d3536b1984,0x6442d3139d1986,0x54c2b1d3f51988,
    0x6442d353f5198a,0x7442d3136b198c,0x7642d3739e198e,0x4282d0e3f519a0,0x6682d3e3f519a2,0x4282f2a36b19a4,
    0x6682f1a36b19a6,0x6282d2e3f519a8,0x44c2d1d3f519aa,0x4642f373f519ac,0x4682f3a36b19ae,0x52c2d0b36b19c0,
    0x7442f1536b19c2,0x7682d3a36b19c4,0x6642f1336b19c6,0x7282d2a36b19c8,0x42c2f2f3f519ca,0x5682d1a36b19cc,
    0x74c2f193f519ce,0x4282d0a39e19e0,0x74c2f1d36b19e2,0x42c2f2b36b19e4,0x74c2d3d39e19e6,0x72c2d2f39e19e8,
    0x44c2f3936b19ea,0x72c2f0f36b19ec,0x44c2d1939e19ee,0x42c2b0bc4e1a00,0x5642d175f71a02,0x4442d11c4e1a04,
    0x5642d13f8d1a06,0x5442d115f71a08,0x4442b15c4e1a0a,0x5642d17f8d1a0c,0x4442d15c4e1a0e,0x42c2d0b6d41a20,
    0x5682d1e5f71a22,0x52c2f0fd4f1a24,0x62c2f0bf8d1a26,0x44c2d3d6d41a28,0x5282d2e5f71a2a,0x54c2f39d4f1a2c,
    0x64c2f3df8d1a2e,0x42c2d0bc4e1a40,0x4642f17c4e1a42,0x4682d1ad4f1a44,0x4442f15c4e1a46,0x4442f3186a1a48,
    0x4282d2ac4e1a4a,0x4442f11c4e1a4c,0x4682d3ac4e1a4e,0x52c2d0bf8d1a60,0x4682f1ec4e1a62,0x5282f0ed4f1a64,
    0x5682d1af8d1a66,0x5682f3ed4f1a68,0x52c2d2ff8d1a6a,0x54c2d3df8d1a6c,0x4282f2ec4e1a6e,0x5282d0a5f71a80,
    0x54c2d3d5f71a82,0x42c2f0bc4e1a84,0x44c2f3dc4e1a86,0x54c2d195f71a88,0x52c2d2f5f71a8a,0x44c2f19c4e1a8c,
    0x42c2f2fc4e1a8e,0x4442b31c4e1aa0,0x5642d335f71aa2,0x4442d31c4e1aa4,0x5642d37f8d1aa6,0x4642d336d41aa8,
    0x4642b33c4e1aaa,0x5442d35f8d1aac,0x4642d33c4e1aae,0x5282d0ef8d1ac0,0x4682f3ac4e1ac2,0x5282f0ad4f1ac4,
    0x5682d3ef8d1ac6,0x5682f1ad4f1ac8,0x5282d2ef8d1aca,0x5682d1ef8d1acc,0x4282f2ac4e1ace,0x4282d0ed4f1ae0,
    0x4642f33c4e1ae2,0x4682d3ed4f1ae4,0x64c2f195f71ae6,0x5642f37d4f1ae8,0x4282d2ec4e1aea,0x4442f31c4e1aec,
    0x4682d1ec4e1aee,0x4442b11c4f1b00,0x5442d116e51b02,0x4442d11c4f1b04,0x5442d15ead1b06,0x4642d176e51b08,
    0x6682b3ac4f1b0a,0x4642d13ead1b0c,0x5642d17d4e1b0e,0x5282d0a6e51b20,0x54c2d196e51b22,0x42c2f0fd4e1b24,
    0x62c2f2fead1b26,0x7682d3a6e51b28,0x62c2d2f6e51b2a,0x74c2f39d4e1b2c,0x54c2f19ead1b2e,0x4282d0ac4f1b40,
    0x4642f17d4e1b42,0x44c2d19c4f1b44,0x5442f15c4f1b46,0x4642f13c4f1b48,0x6282d2ac4f1b4a,0x4442f11c4f1b4c,
    0x6682d3ac4f1b4e,0x5282d0eead1b60,0x4682f1ed4e1b62,0x6282f0ec5f1b64,0x54c2d1dead1b66,0x4682f3ec5f1b68,
    0x62c2d2bead1b6a,0x64c2d39ead1b6c,0x6282f2ed4e1b6e,0x42c2d0f6e51b80,0x74c2d396e51b82,0x42c2f0bc4f1b84,
    0x72c2f2bead1b86,0x4682d1a4b71b88,0x6282d2a4b71b8a,0x44c2f19c4f1b8c,0x72c2f2fc4f1b8e,0x6442b31c5f1ba0,
    0x6642d376e51ba2,0x7442d31c5f1ba4,0x6642d33ead1ba6,0x6442d314b71ba8,0x7282b2ed4e1baa,0x6442d31ead1bac,
    0x6642d33d4e1bae,0x42c2d0bead1bc0,0x6682f3ac4f1bc2,0x4282f0ac4f1bc4,0x74c2d3dead1bc6,0x4682f1ac4f1bc8,
    0x6282d2aead1bca,0x4682d1aead1bcc,0x6282f2ac4f1bce,0x4282d0ec5f1be0,0x7642f33d4e1be2,0x6682d3ec5f1be4,
    0x6442f35d4e1be6,0x7642f37c4f1be8,0x7282d2ed4e1bea,0x5442f31c5f1bec,0x5682d1ed4e1bee,0x44c2b19fda1c00,
    0x5642d13a851c02,0x4642d174691c04,0x5642d17fda1c06,0x5442d1157f1c08,0x5442d11fda1c0a,0x4642b17fda1c0c,
    0x5442d15a851c0e,0x52c2d0ba851c20,0x54c2d19a851c22,0x5682f1afd91c24,0x6282f2efda1c26,0x6682f1efda1c28,
    0x5282f2afd91c2a,0x5282d2aa851c2c,0x54c2d3da851c2e,0x42c2d0f4691c40,0x64c2f3dfda1c42,0x5682d1e57f1c44,
    0x62c2f2ffda1c46,0x44c2d394691c48,0x62c2f0bfda1c4a,0x5282d2e57f1c4c,0x64c2f19fda1c4e,0x4282d0afd91c60,
    0x5442f11fd91c62,0x4642f33ce81c64,0x5682d1efda1c66,0x5642f17fd91c68,0x4682d3afd91c6a,0x5282d2efda1c6c,
    0x4442f35ce81c6e,0x4282d0a4681c80,0x54c2f39fd91c82,0x4682d3a4691c84,0x52c2f0ffd91c86,0x4682d1a4691c88,
    0x52c2f2bfd91c8a,0x4282d2a4691c8c,0x54c2f1dfd91c8e,0x52c2d0bfda1ca0,0x6442f15fda1ca2,0x6642f13fda1ca4,
    0x54c2d3dfda1ca6,0x6642f17fda1ca8,0x4682d1efd91caa,0x52c2d2ffda1cac,0x5442f35fd91cae,0x42c2b0ffd91cc0,
    0x5442d31a851cc2,0x4442d354681cc4,0x5642d33fda1cc6,0x4442d314691cc8,0x4442d35fd91cca,0x4442b35fd91ccc,
    0x5642d33a851cce,0x5282d0ea851ce0,0x5682d3ea851ce2,0x6682f1afda1ce4,0x6282f2afda1ce6,0x5682f1efd91ce8,
    0x5282f2efd91cea,0x52c2d2ba851cec,0x54c2d1da851cee,0x4442b114791d00,0x4442d15b861d02,0x4442d155691d04,
    0x4642d13b8c1d06,0x4442d114791d08,0x5642d17b8c1d0a,0x74c2b3db8c1d0c,0x5642d13b861d0e,0x42c2d0bb841d20,
    0x44c2d1db861d22,0x44c2f19b8c1d24,0x42c2f0bb8c1d26,0x74c2f3db8c1d28,0x72c2f2fb8c1d2a,0x72c2d2bb861d2c,
    0x74c2d3db841d2e,0x5282d0e4791d40,0x7442f314791d42,0x5682d1e4791d44,0x7642f334791d46,0x7682d3e4791d48,
    0x6682f1ab861d4a,0x7282d2e4791d4c,0x6682f3ab8c1d4e,0x42c2d0bb8c1d60,0x4642f13b8c1d62,0x4442f11b8c1d64,
    0x4682d1ab8c1d66,0x74c2f1db861d68,0x74c2d3db8c1d6a,0x72c2d2fb8c1d6c,0x5642f17b8c1d6e,0x42c2d0b4791d80,
    0x5442f114791d82,0x7682d3a5691d84,0x7682f1eb861d86,0x44c2d194791d88,0x7282f2eb8c1d8a,0x7282d2a5691d8c,
    0x5682f1eb8c1d8e,0x5282d0a8bd1da0,0x54c2f194791da2,0x7442f158bd1da4,0x7682d3a8bd1da6,0x52c2f0b4791da8,
    0x54c2d1db8c1daa,0x62c2d2bb8c1dac,0x6642f33b8c1dae,0x7682b3e4791dc0,0x6442d35b861dc2,0x6642d334791dc4,
    0x6442d358bd1dc6,0x6442d314791dc8,0x6642d33b8c1dca,0x7282b2e4791dcc,0x6642d33b841dce,0x5282d0ab861de0,
    0x7682d3ab861de2,0x6282f2e4791de4,0x4682f1e4791de6,0x4282f0e4791de8,0x6682f3e4791dea,0x7282d2ab861dec,
    0x5682d1ab861dee,0x42c2b0b7d81e00,0x4642d17fb61e02,0x5642d1395e1e04,0x5642d137d81e06,0x5442d157d81e08,
    0x5442d1595e1e0a,0x5442d158f51e0c,0x44c2b3d7d81e0e,0x42c2d0ffb61e20,0x4682d1efb61e22,0x6682f1a7d81e24,
    0x5642f37fb61e26,0x6282f2a7d81e28,0x5442f31fb61e2a,0x44c2d39fb61e2c,0x42c2d2bfb61e2e,0x5282d0a95e1e40,
    0x5282f2efb61e42,0x5682d1a95e1e44,0x62c2f0b7d81e46,0x5682f1efb61e48,0x5682d3a95e1e4a,0x64c2f3d7d81e4c,
    0x5282d2a95e1e4e,0x52c2d0b7d81e60,0x52c2f2ffb61e62,0x6642f137d81e64,0x5682d1a7d81e66,0x54c2d3d7d81e68,
    0x6442f1578d1e6a,0x6442f157d81e6c,0x5282d2a7d81e6e,0x5282d0e78d1e80,0x52c2f2bfb61e82,0x54c2f1dfb61e84,
    0x5682d3e78d1e86,0x54c2d1d7d81e88,0x6642f337d81e8a,0x52c2f0ffb61e8c,0x52c2d2b7d81e8e,0x52c2d0f95e1ea0,
    0x6682f3e78d1ea2,0x5682d3e95e1ea4,0x6282f0e78d1ea6,0x62c2f2b7d81ea8,0x54c2d1d95e1eaa,0x64c2f1d7d81eac,
    0x52c2d2b95e1eae,0x5282d0e8f51ec0,0x44c2d3dfb61ec2,0x7682f3e7c91ec4,0x7282f0e7c91ec6,0x5642f17fb61ec8,
    0x54c2f3d49f1eca,0x54c2d1d8f51ecc,0x42c2d2ffb61ece,0x42c2b0ffb61ee0,0x4442d35fb61ee2,0x5642d3795e1ee4,
    0x5642d3778d1ee6,0x5642d337d81ee8,0x5642d3395e1eea,0x4642d37fb61eec,0x4642b337d81eee,0x4642b13d5b1f00,
    0x5442d15ea71f02,0x5642d13d5b1f04,0x5442d116c91f06,0x5642d135bd1f08,0x4442d15d5b1f0a,0x4642d13ea71f0c,
    0x6282b2ad5b1f0e,0x5282d0efb71f20,0x44c2d1dfa61f22,0x7282f0ed5b1f24,0x7682f3ad791f26,0x5642f33fa61f28,
    0x5282f0ad791f2a,0x7682d3eea71f2c,0x72c2d2bfa61f2e,0x52c2d0bd5b1f40,0x7442f15d5b1f42,0x5682d1ad5b1f44,
    0x5282f2e5bd1f46,0x7282f0e5bd1f48,0x7682d3ad5b1f4a,0x7682f1e5bd1f4c,0x7282d2ad5b1f4e,0x4282d0e5bd1f60,
    0x74c2f39d791f62,0x64c2f3dea71f64,0x4682d1e5bd1f66,0x74c2d395bd1f68,0x4442f315bd1f6a,0x52c2f0bea71f6c,
    0x6282d2e5bd1f6e,0x5282d0a5bd1f80,0x52c2f2bfa61f82,0x64c2f1dfa61f84,0x64c2d397c81f86,0x5682d1a5bd1f88,
    0x6442f115bd1f8a,0x64c2f19d5b1f8c,0x62c2d2b7c81f8e,0x4282d0ed5b1fa0,0x6682f1a5bd1fa2,0x6682d3ed5b1fa4,
    0x5682f1aea71fa6,0x5642f37d5b1fa8,0x4682d1ad791faa,0x4442f31d5b1fac,0x6282d2ad791fae,0x42c2d0bea71fc0,
    0x74c2d3dea71fc2,0x74c2f1d5bd1fc4,0x4682f3ad5b1fc6,0x6682f1ad5b1fc8,0x4282f2ad5b1fca,0x44c2d19ea71fcc,
    0x6282d2aea71fce,0x6442b31d5b1fe0,0x7642d33fa61fe2,0x7442d31d5b1fe4,0x7642d335bd1fe6,0x7442d315bd1fe8,
    0x6442d31d791fea,0x6442d31fb71fec,0x6642b33fa61fee]

theorem row9_1 : row9 packed9 1 16 matches9_1 = true := by decide +kernel

def matches9_2 : List ℕ :=
  [0x2c405118421002,0x3a40733e341004,0x2840717d751006,0x28407112f41008,0x3840737695100a,0x28407339b5100c,
    0x3840731e94100e,0x44431118421020,0x7643111eb31022,0x44433118421024,0x6643335b531026,0x76433157e31028,
    0x5643337592102a,0x46433138e2102c,0x6643311eb3102e,0x44435118421040,0x7643535b531042,0x4443517d431044,
    0x74435179531046,0x44437118421048,0x6643733d52104a,0x5443717943104c,0x6443717953104e,0x44435159621060,
    0x7643531c631062,0x7443513e631064,0x4643533e621066,0x54437159621068,0x4643733e62106a,0x6643731c63106c,
    0x7443715e72106e,0x44435354921080,0x64435315821082,0x54437354921084,0x64437315821086,0x46435374921088,
    0x6643537592108a,0x64437315f2108c,0x7643737592108e,0x46435157e310a0,0x64435317d210a2,0x54437177d310a4,
    0x76437177c210a6,0x66435177c210a8,0x44435177a310aa,0x56437157e310ac,0x44437116c210ae,0x44435359d210c0,
    0x7643511eb310c2,0x7643711eb310c4,0x4443733bf310c6,0x54437359d210c8,0x6443713c9310ca,0x4443533bf310cc,
    0x7443537af310ce,0x4443535ca210e0,0x64435319e210e2,0x5443737ad310e4,0x46437138e210e6,0x6443713f9310e8,
    0x74437319e210ea,0x7443533ac310ec,0x46435138e210ee,0x2c426b18521100,0x5e42791d731102,0x44439118421104,
    0x7643935b531106,0x64439336831108,0x56439157e3110a,0x5643911eb3110c,0x46439138e2110e,0x4443b118421120,
    0x7643b11eb31122,0x4443d118421124,0x5643d31c631126,0x6643d157e31128,0x4443d116c2112a,0x4643d138e2112c,
    0x6643d11eb3112e,0x4443f118421140,0x7443f15a521142,0x4643f33d521144,0x6443f179531146,0x44441118421148,
    0x5644135b53114a,0x4444117943114c,0x7444117953114e,0x4643f31c631160,0x7443f15e721162,0x6643f33e621164,
    0x4443f33f631166,0x6644133e621168,0x5444133f63116a,0x5444115e62116c,0x5644131c63116e,0x4443f315821180,
    0x7443f354921182,0x44441315821184,0x64441354921186,0x5643f375921188,0x7643f37492118a,0x4644137592118c,
    0x44441315f2118e,0x5643f157e311a0,0x7443f1579211a2,0x44441177d311a4,0x66441177c211a6,0x7643f177c211a8,
    0x4443f3368311aa,0x46441157e311ac,0x44441116c211ae,0x4443f11fb211c0,0x7643f11eb311c2,0x7644111eb311c4,
    0x4444137af311c6,0x5444133c9311c8,0x64441359d211ca,0x5443f37af311cc,0x7443f13c9311ce,0x4443f11ca211e0,
    0x7443f35ca211e2,0x5444133ac311e4,0x46441138e211e6,0x54441319e211e8,0x76441159f311ea,0x6443f37ad311ec,
    0x4643f138e211ee,0x44443118421200,0x46443177c21202,0x44445118421204,0x5444515a521206,0x56445177c21208,
    0x44445116c2120a,0x5644513fa2120c,0x46445138e2120e,0x46443375921220,0x4644333e621222,0x4644533e621224,
    0x5644533d521226,0x56445375921228,0x4444535492122a,0x4444535ca2122c,0x44445359d2122e,0x44447118421240,
    0x6444711a521242,0x4644733e621244,0x46447179421246,0x44449118421248,0x6444915a52124a,0x5444935d62124c,
    0x5644917942124e,0x6444715e721260,0x44447159621262,0x6644733d521264,0x6644737e521266,0x6644933d521268,
    0x5444915962126a,0x7444915e72126c,0x4444915e62126e,0x64447155e21280,0x64447317d21282,0x66449135f21284,
    0x76449135c21286,0x46447134921288,0x66447135f2128a,0x64449317d2128c,0x6644933782128e,0x44447116c212a0,
    0x644473158212a2,0x76449177c212a4,0x644493158212a6,0x464473749212a8,0x66447177c212aa,0x64449315f212ac,
    0x764493759212ae,0x4444731f9212c0,0x4444735ca212c2,0x4444935ca212c4,0x5444911fb212c6,0x6644913fa212c8,
    0x74449319e212ca,0x6644717fa212cc,0x6644713fa212ce,0x4444711ca212e0,0x44447359d212e2,0x46449178e212e4,
    0x46449138e212e6,0x7644913e9212e8,0x54449359d212ea,0x46447178e212ec,0x46447138e212ee,0x4644311eb31300,
    0x56443157e31302,0x54445139531304,0x5444513e631306,0x56445157e31308,0x46445117c3130a,0x5644511eb3130c,
    0x5444513f93130e,0x6644335b531320,0x7644331c631322,0x6644531c631324,0x6444533f631326,0x74445376c31328,
    0x6444533683132a,0x6444537ad3132c,0x6444533ac3132e,0x4644731c631340,0x5644735a631342,0x64447179531344,
    0x74447139531346,0x5444933f631348,0x4444917d43134a,0x7444917953134c,0x5644931c63134e,0x4644731a531360,
    0x5644735b531362,0x7444713e631364,0x6444717d631366,0x5644935b531368,0x5644931a53136a,0x4644931d53136c,
    0x6644935f43136e,0x66447155f31380,0x76447115d31382,0x44449376c31384,0x64449337e31386,0x44447336831388,
    0x74447337e3138a,0x4444933683138c,0x54449134a3138e,0x46447315b313a0,0x56447157e313a2,0x764491569313a4,
    0x44449177d313a6,0x54447177a313a8,0x64447374a313aa,0x74449374a313ac,0x46449157e313ae,0x4644711fb313c0,
    0x7644711eb313c2,0x7644911eb313c4,0x5444933ac313c6,0x46449318e313c8,0x6444913c9313ca,0x4444733ac313cc,
    0x7444713c9313ce,0x6644735bf313e0,0x7644711db313e2,0x4444933be313e4,0x4444937af313e6,0x6444913f9313e8,
    0x5444933c9313ea,0x5444737af313ec,0x4444733c9313ee,0x4444b118421400,0x4444d118421402,0x4444b17d431404,
    0x5444d17d431406,0x4444f118421408,0x4644f17e42140a,0x5444f17943140c,0x4444f15a42140e,0x44451118421420,
    0x4645113c421422,0x7445117d431424,0x46451179421426,0x44453118421428,0x7445317f43142a,0x6445317943142c,
    0x4445315a42142e,0x4644b37d421440,0x4644d37d421442,0x4644b35f431444,0x5644d35f431446,0x5644f319431448,
    0x4644f35f43144a,0x5644f37d42144c,0x5644f35a43144e,0x7445137c431460,0x4645137d421462,0x7445133d431464,
    0x7645135f431466,0x7645335f431468,0x6645331943146a,0x6645335a43146c,0x5645337d42146e,0x44455118421480,
    0x64455119421482,0x44455158421484,0x76455159431486,0x4645533c421488,0x6645533d42148a,0x4445517843148c,
    0x7445517943148e,0x4445511a4214a0,0x7645511a4314a2,0x4445515a4214a4,0x6445535f4214a6,0x6645533f4214a8,
    0x4645533e4214aa,0x7445517a4314ac,0x4445517b4314ae,0x464553184314c0,0x764553194314c2,0x464553584314c4,
    0x764553594314c6,0x4645517c4214c8,0x7445517d4314ca,0x4645513c4214cc,0x7445513d4314ce,0x4445511e4214e0,
    0x7645531a4314e2,0x4645535b4314e4,0x7645535a4314e6,0x6645537b4214e8,0x4645517e4214ea,0x7445513e4314ec,
    0x4645533a4214ee,0x4444b11a521500,0x4444d11a521502,0x5444b179531504,0x4444d179531506,0x5444f139531508,
    0x4444f11a52150a,0x4444f17953150c,0x5444f15a52150e,0x4445111a521520,0x76451118531522,0x64451179531524,
    0x5645117e521526,0x64453139531528,0x4445311a52152a,0x7445317953152c,0x5445315a52152e,0x7644d37e521540,
    0x7644b37e521542,0x7644d35b531544,0x6644b35b531546,0x6644f31a531548,0x6644f33d52154a,0x6644f35b53154c,
    0x7644f31d53154e,0x7645137e521560,0x5445137a531562,0x5645135b531564,0x7445135f521566,0x6645333d521568,
    0x5645331a53156a,0x4645331d53156c,0x5645335b53156e,0x46455118531580,0x7645531d531582,0x54455158521584,
    0x6645535d531586,0x46455138521588,0x6645533d52158a,0x5645517852158c,0x6445517953158e,0x4445511a5215a0,
    0x6445511b5215a2,0x5445515a5215a4,0x7445535f5215a6,0x6645533f5215a8,0x4445513b5315aa,0x7645537f5215ac,
    0x5645537e5215ae,0x464553195315c0,0x764553185315c2,0x564553595315c4,0x7445515c5215c6,0x5445517d5315c8,
    0x764553785215ca,0x464553395215cc,0x7445513c5315ce,0x4645531a5315e0,0x7645531b5315e2,0x5445515f5215e4,
    0x6645535b5315e6,0x7645517e5215e8,0x5645537b5215ea,0x6645533a5215ec,0x4645533b5215ee,0x4444b13d731600,
    0x5444d13d731602,0x4444d159621604,0x4444b159621606,0x5444f15d621608,0x4444f15e62160a,0x5644f17b62160c,
    0x5444f15962160e,0x7445113d731620,0x76451119731622,0x46451179621624,0x44451159621626,0x5445315d621628,
    0x4445315e62162a,0x5645317962162c,0x5445315962162e,0x7445137f731640,0x7645131a731642,0x4645133e621644,
    0x4445135d621646,0x4645333e621648,0x4645333c62164a,0x5645333962164c,0x7645331f73164e,0x4644b31a731660,
    0x5644d31a731662,0x4644d33e621664,0x4644b33e621666,0x5444f35d621668,0x4644f33e62166a,0x4644f31f73166c,
    0x5644f33962166e,0x44455118621680,0x76455119731682,0x64455159621684,0x4445535c621686,0x4645533c621688,
    0x6645533d62168a,0x6645517962168c,0x4445517873168e,0x4645531f7316a0,0x7645531e7316a2,0x6445535f6216a4,
    0x4645535f7316a6,0x6645533f6216a8,0x4645533e6216aa,0x4445537f7316ac,0x6645517b6216ae,0x4645531b7316c0,
    0x7645531a7316c2,0x7645535a7316c4,0x4445515e6216c6,0x6645537b6216c8,0x4645537a6216ca,0x4445513f7316cc,
    0x6645513f6216ce,0x464553187316e0,0x6445511d6216e2,0x6445515d6216e4,0x444553586216e6,0x4645517c6216e8,
    0x664553796216ea,0x7445513d7316ec,0x4645513c6216ee,0x4444b13e631700,0x5444d13e631702,0x5444d15e721704,
    0x5444b15e721706,0x5444f17d631708,0x4444f15e72170a,0x4444f13e63170c,0x5644f11c63170e,0x7445113e631720,
    0x7645111c631722,0x6645115b631724,0x5445115e721726,0x6445317d631728,0x4445315e72172a,0x7445313e63172c,
    0x6645311f63172e,0x4645131c631740,0x5445137e631742,0x4445133f631744,0x5645135a631746,0x5445333f631748,
    0x5645335e63174a,0x4645335a63174c,0x5645331c63174e,0x6644d31c631760,0x7644b31c631762,0x7444b33f631764,
    0x6444d33f631766,0x6444f33f631768,0x7644f33c72176a,0x6644f31c63176c,0x7644f35a63176e,0x4645531c631780,
    0x64455119721782,0x74455159721784,0x5645535c631786,0x4645533c721788,0x6645533d72178a,0x7645537d72178c,
    0x5645537c72178e,0x4645531f6317a0,0x7645531e6317a2,0x6645535e6317a4,0x5445515a7217a6,0x7445533e6317a8,
    0x4445533f6317aa,0x5645537e7217ac,0x6445537e6317ae,0x4445511f7217c0,0x7645511f6317c2,0x7445515e7217c4,
    0x5645535a6317c6,0x7645537a7217c8,0x5445517e6317ca,0x4445513e6317cc,0x6645513e7217ce,0x444553197217e0,
    0x764553186317e2,0x7445515c7217e4,0x564553596317e6,0x5445517d6317e8,0x7645517c7217ea,0x7445513c6317ec,
    0x4645513d7217ee,0x4444b134a31800,0x5444d134a31802,0x5644f134921804,0x5444f134a31806,0x4644b174821808,
    0x4644d17482180a,0x4644f17482180c,0x5644f174b2180e,0x74451134a31820,0x46451134921822,0x76453154f31824,
    0x64453134a31826,0x44451154921828,0x4645117482182a,0x56453174b2182c,0x4645317482182e,0x44455314c21840,
    0x64455314d21842,0x46455134821844,0x66455134921846,0x44455354c21848,0x76455354d3184a,0x4645517482184c,
    0x74455374d3184e,0x46455114b31860,0x64455314f21862,0x74455134a31864,0x44455134b31866,0x46455354f31868,
    0x64455354f2186a,0x66455174b2186c,0x44455174b3186e,0x4644b374921880,0x4644d374921882,0x5644f374921884,
    0x5444f374a31886,0x4444b354921888,0x4444d35492188a,0x5444f35492188c,0x5444f334a3188e,0x74451374a318a0,
    0x464513749218a2,0x44453354c218a4,0x564533749218a6,0x444513549218a8,0x76451354f318aa,0x544533549218ac,
    0x64453334a318ae,0x44455114c218c0,0x76455114d318c2,0x464553748218c4,0x664553749218c6,0x464553548318c8,
    0x644553549218ca,0x464553348218cc,0x744553349318ce,0x46455114f318e0,0x76455114e318e2,0x74455374a318e4,
    0x46455374a218e6,0x46455154f318e8,0x76455354a318ea,0x74455334a318ec,0x46455134e218ee,0x4644b115d31900,
    0x5644d115d31902,0x4644f135821904,0x4644f155f31906,0x5644b155f31908,0x4644d155f3190a,0x4644f115d3190c,
    0x4644f135f2190e,0x74451135a31920,0x76451115d31922,0x76453155f31924,0x44453155e21926,0x54451155e21928,
    0x66451155f3192a,0x46453135f2192c,0x76453115d3192e,0x44455115821940,0x76455115931942,0x46455135821944,
    0x74455335d31946,0x56455355c31948,0x66455355d3194a,0x56455375c2194c,0x7645517592194e,0x44455115a21960,
    0x64455315f21962,0x66455335f21964,0x44455135b31966,0x54455355e21968,0x66455155a3196a,0x64455375e3196c,
    0x56455175a2196e,0x7644d375921980,0x7644b375921982,0x7644f315b31984,0x6644f375921986,0x7444d355e21988,
    0x7444b355e2198a,0x6444f315f2198c,0x7444f35582198e,0x764513759219a0,0x644513158219a2,0x664533759219a4,
    0x644533158219a6,0x664513358219a8,0x74451355e219aa,0x64453315f219ac,0x744533558219ae,0x46455115d319c0,
    0x644553158219c2,0x564553759219c4,0x644553758319c6,0x564553559319c8,0x744553558219ca,0x46455135d219cc,
    0x664553358219ce,0x46455315a319e0,0x76455315b319e2,0x76455375a219e4,0x54455375a319e6,0x56455355a319e8,
    0x66455155f319ea,0x66455335a219ec,0x46455135f219ee,0x4444b116c21a00,0x4444d116c21a02,0x5444f177d31a04,
    0x5644f157e31a06,0x5644d157e31a08,0x4644b157e31a0a,0x5444f177a31a0c,0x4444f116c21a0e,0x44451116c21a20,
    0x76451117c31a22,0x66453157e31a24,0x46453136821a26,0x76451157e31a28,0x74451177a31a2a,0x64453177a31a2c,
    0x44453116c21a2e,0x46455117831a40,0x76455117931a42,0x46455136821a44,0x74455337d31a46,0x76455157931a48,
    0x46455357c31a4a,0x66455176921a4c,0x44455177831a4e,0x46455317f31a60,0x64455316f21a62,0x74455337e31a64,
    0x46455336e21a66,0x64455156b21a68,0x44455356e21a6a,0x44455177b31a6c,0x74455177a31a6e,0x74451377b31a80,
    0x76451317f31a82,0x56453336f21a84,0x64453337e31a86,0x46451336f21a88,0x74451337e31a8a,0x56453336921a8c,
    0x76453317f31a8e,0x4644b317f31aa0,0x5644d317f31aa2,0x4644f376821aa4,0x5444f337e31aa6,0x5444d337e31aa8,
    0x4444b337e31aaa,0x4644f317f31aac,0x4444f356821aae,0x44455116e21ac0,0x76455117e31ac2,0x66455176f21ac4,
    0x46455376a21ac6,0x76455157e31ac8,0x46455157f31aca,0x46455136e21acc,0x66455136f21ace,0x44455116c21ae0,
    0x76455117d31ae2,0x46455376821ae4,0x74455177d31ae6,0x76455157d31ae8,0x44455356821aea,0x74455137d31aec,
    0x44455137c31aee,0x4444b117f21b00,0x4444d117f21b02,0x4644f177c21b04,0x5644f156e31b06,0x5644d177c21b08,
    0x5644b177c21b0a,0x4444f117f21b0c,0x4444f157921b0e,0x44451117f21b20,0x46451137f21b22,0x66453156e31b24,
    0x46453177c21b26,0x56451177c21b28,0x54451157921b2a,0x44453117f21b2c,0x44453157921b2e,0x46455316c31b40,
    0x64455317d21b42,0x44455336c31b44,0x74455136931b46,0x74455157921b48,0x56455156831b4a,0x64455376d31b4c,
    0x54455376c31b4e,0x46455116b31b60,0x64455317f21b62,0x66455337f21b64,0x46455137a21b66,0x66455156a31b68,
    0x54455357e21b6a,0x54455176b31b6c,0x76455177b21b6e,0x46451316d31b80,0x64451317d21b82,0x44453376a31b84,
    0x56453356e31b86,0x44451336831b88,0x66451337821b8a,0x44453336831b8c,0x66453337821b8e,0x6444d317d21ba0,
    0x6444b317d21ba2,0x7444f376a31ba4,0x7644f316831ba6,0x7444b336831ba8,0x6444d336831baa,0x7444f336831bac,
    0x7644f356a31bae,0x44455117f21bc0,0x64455117e21bc2,0x76455177e21bc4,0x54455376a31bc6,0x74455157e21bc8,
    0x56455356a31bca,0x46455137f21bcc,0x66455137e21bce,0x46455116d31be0,0x76455116c31be2,0x54455176d31be4,
    0x76455177c21be6,0x74455357821be8,0x56455156d31bea,0x74455336831bec,0x46455337921bee,0x4444b11fb21c00,
    0x4444d11fb21c02,0x5644f179d21c04,0x5444f11fb21c06,0x4644f15c831c08,0x5644f17fb21c0a,0x4644b15c831c0c,
    0x5644d15c831c0e,0x4445111fb21c20,0x7645111fb31c22,0x7645311fb31c24,0x5445311fb21c26,0x5645317fb21c28,
    0x7645315c831c2a,0x7445117fb31c2c,0x7645115c831c2e,0x46455318c31c40,0x7645511d931c42,0x4645513c821c44,
    0x74455339d31c46,0x4645517c821c48,0x6645517d921c4a,0x4645515c831c4c,0x64455359d21c4e,0x4645511fb31c60,
    0x6445511fb21c62,0x7445533ae31c64,0x4445533bf31c66,0x6645517fb21c68,0x4445537bf31c6a,0x4645535bf31c6c,
    0x7645535ae31c6e,0x4445531c821c80,0x7645531d931c82,0x46455178c21c84,0x66455179d21c86,0x46455138c21c88,
    0x6645533d921c8a,0x4645535c831c8c,0x6445535d921c8e,0x4445531ea21ca0,0x7645531ea31ca2,0x6645517bf21ca4,
    0x4645537ea21ca6,0x7445513ae31ca8,0x4645513ae21caa,0x4645535fb31cac,0x6445535fb21cae,0x4444b31ea21cc0,
    0x4444d31ea21cc2,0x5444f359d21cc4,0x4444f33bf31cc6,0x5444f35d921cc8,0x5644f31ae31cca,0x4444b359d21ccc,
    0x4444d359d21cce,0x4445131ea21ce0,0x7645131ae31ce2,0x54453359d21ce4,0x7445333bf31ce6,0x5445335d921ce8,
    0x7445337bf31cea,0x44451359d21cec,0x7645135bf31cee,0x4644b11eb31d00,0x5644d11eb31d02,0x5444f13c931d04,
    0x4644f11eb31d06,0x4644f138d21d08,0x5644f17fa21d0a,0x5644b17fa21d0c,0x5644d17fa21d0e,0x7445113c931d20,
    0x7645111eb31d22,0x7645311eb31d24,0x5445311eb21d26,0x5645317fa21d28,0x46453138d21d2a,0x5445115c921d2c,
    0x5645117fa21d2e,0x4445511d821d40,0x76455318d31d42,0x4445513d831d44,0x7445513c931d46,0x5645517d821d48,
    0x76455378d21d4a,0x5645515d831d4c,0x7445515c921d4e,0x4645511eb31d60,0x6445511eb21d62,0x7445533be31d64,
    0x4645513fa21d66,0x7645517eb21d68,0x5445537af31d6a,0x5645515eb31d6c,0x6645515fa31d6e,0x46455118d31d80,
    0x6445531d821d82,0x5445537c931d84,0x76455179c21d86,0x4445533c931d88,0x6645533d821d8a,0x5645535c931d8c,
    0x7445535d821d8e,0x4645531fa31da0,0x7645511af31da2,0x6445537eb31da4,0x5645517af21da6,0x6645533fa21da8,
    0x4645513af21daa,0x5445535eb21dac,0x6645515af31dae,0x7444d37af31dc0,0x6444b37af31dc2,0x7444f33be31dc4,
    0x7444f37c931dc6,0x7444f37af31dc8,0x6444f33c931dca,0x6444d33c931dcc,0x7444b33c931dce,0x46451318d31de0,
    0x5445137af31de2,0x4445333be31de4,0x5645331fa31de6,0x4445337af31de8,0x5445333c931dea,0x66451338d21dec,
    0x4445133c931dee,0x4644b138e21e00,0x4644d138e21e02,0x4644f13e821e04,0x4444f11ca21e06,0x4644f138e21e08,
    0x4644f15f831e0a,0x4644d178e21e0c,0x4644b178e21e0e,0x4445111ca21e20,0x46451138e21e22,0x46453178e21e24,
    0x4445311ca21e26,0x7645315f831e28,0x46453138e21e2a,0x46451178e21e2c,0x4445115e821e2e,0x4445531ac21e40,
    0x7645531ad31e42,0x4645513e821e44,0x7445533ad31e46,0x7445537ad31e48,0x4445517f831e4a,0x6445535bd21e4c,
    0x4645515f831e4e,0x4445511ca21e60,0x7645511da31e62,0x7445513da31e64,0x4445513cb31e66,0x44455378f31e68,
    0x74455379e31e6a,0x7645515da31e6c,0x4645515cb31e6e,0x4445531ca21e80,0x6445531db21e82,0x7445537da31e84,
    0x46455178e21e86,0x46455138e21e88,0x66455139f21e8a,0x76455159e31e8c,0x4445535ca21e8e,0x4445531e821ea0,
    0x6445531f921ea2,0x4645517ac21ea4,0x7445517ad31ea6,0x6645513bd21ea8,0x4645533e821eaa,0x7645515ad31eac,
    0x4645515bc31eae,0x7445137ad31ec0,0x4645137bd21ec2,0x5445331f921ec4,0x6645331e931ec6,0x4445335ca21ec8,
    0x6445337ad31eca,0x46451338e21ecc,0x4445135ca21ece,0x4444b37ad31ee0,0x5444d37ad31ee2,0x5444f31f921ee4,
    0x4644f338e21ee6,0x4444f35ca21ee8,0x5444f37ad31eea,0x4444d35ca21eec,0x4444b35ca21eee,0x4444b13f931f00,
    0x5444d13f931f02,0x5444f13f931f04,0x4644f11db31f06,0x5644f15db31f08,0x5644f13bc21f0a,0x4644d159f31f0c,
    0x5644b159f31f0e,0x7445113f931f20,0x7645111db31f22,0x6445313f931f24,0x5645317ad21f26,0x5645313bc21f28,
    0x6645315db31f2a,0x66451159f31f2c,0x54451158f21f2e,0x4645511e831f40,0x6445531ad21f42,0x4445533ac31f44,
    0x7445513f931f46,0x6445537bd31f48,0x5645517f821f4a,0x7445535ad21f4c,0x5445535bc21f4e,0x44455319e21f60,
    0x76455318e31f62,0x66455338f21f64,0x4445513db31f66,0x5445517db31f68,0x64455378e31f6a,0x6645515ca31f6c,
    0x5645515db31f6e,0x44455118f21f80,0x6445531da21f82,0x76455179e21f84,0x56455178f21f86,0x46455138f21f88,
    0x66455139e21f8a,0x66455159f31f8c,0x56455158e31f8e,0x4445531e921fa0,0x7645511ac31fa2,0x5645517ad21fa4,
    0x7645537f821fa6,0x6645513bc21fa8,0x4645513ad21faa,0x6645535e831fac,0x5645515bd31fae,0x7645137ad21fc0,
    0x64451319e21fc2,0x6445331da21fc4,0x5445333ac31fc6,0x5445337bd31fc8,0x74453319e21fca,0x4445133ac31fcc,
    0x6645133ad21fce,0x6444d319e21fe0,0x6444b319e21fe2,0x6444f31da21fe4,0x6444f33ac31fe6,0x6444f37bd31fe8,
    0x7444f319e21fea,0x7444b33ac31fec,0x6444d33ac31fee]

theorem row9_2 : row9 packed9 1 18 matches9_2 = true := by decide +kernel

def matches9_3 : List ℕ :=
  [0x18c0531ac13002,0x3880b31d342004,0x3880b11e742006,0x1880b351b42008,0x1880b115e4200a,0x1880b35894200c,
    0x3880b31f84200e,0x170052ad931010,0x28431118421012,0x28435118241014,0x2843531a641016,0x38435153d41018,
    0x38435317a4101a,0x3843515fc4101c,0x28435119f4101e,0x1500b2ec124040,0x330350eb314042,0x44457118421044,
    0x528570ed512046,0x44459118421048,0x528592e591204a,0x5445935d42104c,0x6445931c62104e,0x1500b0ae524050,
    0x330352aa714052,0x628572ea612054,0x728572ac712056,0x44459118521058,0x6445935a72105a,0x528590efb1205c,
    0x6445911d72105e,0x1500b0e1f24080,0x330352e3914082,0x64459316821084,0x74459116b21086,0x428570a4b12088,
    0x64457356e2108a,0x64459356e2108c,0x74459116d2108e,0x3500b2a7f24090,0x230350a6914092,0x628592ea612094,
    0x54459155b21096,0x628570a6912098,0x74457317c2109a,0x728592ebd1209c,0x74459317c2109e,0x1500b2acd240c0,
    0x330350ab8140c2,0x628592ae6120c4,0x428590ed5120c6,0x74459119f210c8,0x728590e7e120ca,0x4445711fb210cc,
    0x64457119f210ce,0x1500b0ebe240d0,0x330352eda140d2,0x7445915e9210d4,0x4445915fa210d6,0x628592a6c120d8,
    0x528590e5e120da,0x5445715fa210dc,0x728572ebc120de,0x1882a8c8421100,0x28442a1e621102,0x2844aa1a241104,
    0x3844aa5c641106,0x2844aa53f41108,0x2844aa1694110a,0x2844aa5de4110c,0x2844aa1bd4110e,0x1882b8c7c21110,
    0x28443a15821112,0x3844ba59241114,0x2844ba18641116,0x2844ba53d41118,0x3844ba1784111a,0x3844ba59b4111c,
    0x2844ba19f4111e,0x4445b118421140,0x4445d118421142,0x4445f118421144,0x7445f15e621146,0x44461118421148,
    0x7446135a72114a,0x7446115e62114c,0x6446115d62114e,0x4445b118521150,0x4445d118521152,0x5445f118521154,
    0x6445f31c621156,0x44461118521158,0x5446131b42115a,0x4446135d42115c,0x6446131c62115e,0x6445b317c21180,
    0x6445d317c21182,0x74461357821184,0x64461357b21186,0x4445f355f21188,0x7445f317c2118a,0x64461317f2118c,
    0x74461317c2118e,0x7445b356e21190,0x7445d356e21192,0x64461316821194,0x44461155b21196,0x4445f155b21198,
    0x7445f356e2119a,0x74461356e2119c,0x44461155e2119e,0x6445b119f211c0,0x6445d119f211c2,0x4446135c9211c4,
    0x5446111fb211c6,0x74461119f211c8,0x4446131af211ca,0x4445f11fb211cc,0x6445f119f211ce,0x5445b15fa211d0,
    0x5445d15fa211d2,0x6446115e9211d4,0x5446115fa211d6,0x54461119c211d8,0x6446111ad211da,0x4445f15fa211dc,
    0x6445f15e9211de,0x1502a546912200,0x1502b54c712202,0x6285b2ac712204,0x5285b0ed512206,0x6285b0a6912208,
    0x6285b2a6c1220a,0x7285b2ebc1220c,0x4285b0ad81220e,0x23042624f12210,0x23043628512212,0x6285d2ac712214,
    0x5285d0ed512216,0x6285d0a6912218,0x6285d2a6c1221a,0x7285d2ebc1221c,0x4285d0ad81221e,0x2304a669314240,
    0x3304b628314242,0x5285f2ac512244,0x4285f0ed512246,0x728610a6912248,0x428610a581224a,0x428612ad81224c,
    0x428610ad81224e,0x2304a629614250,0x3304b628714252,0x7285f2ac712254,0x7285f2ea612256,0x528610a4b12258,
    0x428612e4b1225a,0x428610efb1225c,0x428610afa1225e,0x2304a622f14280,0x2304b663b14282,0x428610e9412284,
    0x428612e9412286,0x4285f2e5912288,0x4285f0e5e1228a,0x728610e8e1228c,0x528610e8d1228e,0x2304a626b14290,
    0x2304b626814292,0x728612ea712294,0x728612ea612296,0x6285f0a6912298,0x6285f2a6c1229a,0x628612ebc1229c,
    0x628612ebd1229e,0x3304a629a142c0,0x3304b629a142c2,0x528612ac5122c4,0x528610ed5122c6,0x428610a4c122c8,
    0x628610e7e122ca,0x5285f2ad8122cc,0x5285f0ad8122ce,0x3304a66ac142d0,0x2304b66f8142d2,0x728612ac7122d4,
    0x728612ad6122d6,0x428610e4f122d8,0x628612a6c122da,0x6285f2ebc122dc,0x7285f2ebd122de,0x44463118421300,
    0x5446315fa21302,0x44465118421304,0x44465118621306,0x54465115a21308,0x44465155b2130a,0x4446511fb2130c,
    0x44465119f2130e,0x64463317c21310,0x74463356e21312,0x6446531b421314,0x6446531c621316,0x74465356e21318,
    0x74465317c2131a,0x74465358e2131c,0x6446531db2131e,0x528650aa512340,0x728652ea612342,0x44467118421344,
    0x528672ea612346,0x44469118421348,0x6446935952134a,0x628692ad81234c,0x428690ad81234e,0x428650ed512350,
    0x728652ac712352,0x528672ac712354,0x428670ed512356,0x44469118521358,0x7446931b42135a,0x6446931c42135c,
    0x4446931c62135e,0x428650e7e12380,0x628652a4912382,0x44469357b21384,0x528692ea612386,0x428670a4b12388,
    0x54467317c2138a,0x428692ebc1238c,0x54469317c2138e,0x428650a6912390,0x628652a6c12392,0x44469155b21394,
    0x628692e9412396,0x54467356e21398,0x44467155b2139a,0x728690e8e1239c,0x54469356e2139e,0x528650ad8123c0,
    0x628652ebc123c2,0x728692ac5123c4,0x5446911fb213c6,0x74469119f213c8,0x428690e5e123ca,0x428672ebc123cc,
    0x64467119f213ce,0x428650e8d123d0,0x628652a9f123d2,0x5446915fa213d4,0x528690ed5123d6,0x54469119c213d8,
    0x428692a6c123da,0x6446715e9213dc,0x4446715fa213de,0x4446b118421400,0x4446d118421402,0x4446b15e421404,
    0x4446d15e421406,0x4446f118421408,0x4446f15e42140a,0x4446f15842140c,0x5446f15b42140e,0x4286d0af412410,
    0x44471118421412,0x4286d2ac412414,0x4447115e421416,0x44473118421418,0x4447315e42141a,0x4447315842141c,
    0x5447315b42141e,0x4446b31b421440,0x4446d31b421442,0x4446b35d421444,0x4446d35d421446,0x5446f35d421448,
    0x5446f31b42144a,0x4446f31c42144c,0x5446f35b42144e,0x4286d0ec412450,0x4447131b421452,0x4286d2e9412454,
    0x4447135d421456,0x5447335d421458,0x5447331b42145a,0x4447331c42145c,0x5447335b42145e,0x4286f0ec412480,
    0x428730ec412482,0x4286f2ec412484,0x428732ec412486,0x44475118421488,0x6447511a42148a,0x4447531c42148c,
    0x528750ed41248e,0x4286f0ee412490,0x428730ee412492,0x4286f2aa412494,0x428732aa412496,0x5447535d421498,
    0x7447511b42149a,0x628750ee41249c,0x728750ef41249e,0x5286f0e94124c0,0x528730e94124c2,0x5286f2e94124c4,
    0x528732e94124c6,0x428752ac4124c8,0x6447515e4214ca,0x444753584214cc,0x528752e94124ce,0x5286f0af4124d0,
    0x528730af4124d2,0x4286f2ae4124d4,0x428732ae4124d6,0x5447515d4214d8,0x7447531b4214da,0x628752ea4124dc,
    0x7447535b4214de,0x4446b118521500,0x4446d118521502,0x6286b2ae612504,0x5446d15f521506,0x4446f118521508,
    0x5446f15f52150a,0x4446f11d52150c,0x4446f15b52150e,0x4286d0ad612510,0x44471118521512,0x6286d2ae612514,
    0x628712ae612516,0x44473118521518,0x5447315f52151a,0x4447311d52151c,0x4447315b52151e,0x4286d0ec612540,
    0x4447131c521542,0x6286d2ea612544,0x628712ea612546,0x54473319521548,0x4447335e52154a,0x4447335952154c,
    0x4447331f52154e,0x4446b31c521550,0x4446d31c521552,0x6286b2ea612554,0x5446d359521556,0x5446f319521558,
    0x4446f35e52155a,0x4446f35952155c,0x4446f31f52155e,0x4286f0ec612580,0x428730ec612582,0x6286f2ec612584,
    0x628732ec612586,0x44475118521588,0x6447535e52158a,0x5447531c52158c,0x728750ed61258e,0x4286f0ee612590,
    0x428730ee612592,0x6286f2ee612594,0x628732ee612596,0x54475119521598,0x728752ef61259a,0x4447515952159c,
    0x6447531f52159e,0x5286f0af6125c0,0x528730af6125c2,0x6286f2ea6125c4,0x628732ea6125c6,0x628752ae6125c8,
    0x7447515f5215ca,0x428752ea6125cc,0x528750af6125ce,0x5286f0ad6125d0,0x528730ad6125d2,0x7286f2ad6125d4,
    0x728732ad6125d6,0x428750e86125d8,0x528752ad6125da,0x544753585215dc,0x728750ad6125de,0x4446b118621600,
    0x4446d118621602,0x4446d15e621604,0x4446b15e621606,0x5446f15d621608,0x4446f15e62160a,0x4446f15a62160c,
    0x5446f11d62160e,0x4286d0aa512610,0x44471118621612,0x4447115e621614,0x4286d2ac512616,0x5447315d621618,
    0x4447315e62161a,0x4447315a62161c,0x5447311d62161e,0x5286b0ed512640,0x6446d31c621642,0x6446d359621644,
    0x5286b2e9512646,0x7446f319621648,0x7446f31b62164a,0x6446f35a62164c,0x6446f31c62164e,0x5286d0ed512650,
    0x528710ed512652,0x528712e9512654,0x5286d2e9512656,0x74473319621658,0x7447331b62165a,0x6447335a62165c,
    0x6447331c62165e,0x5286f0ed512680,0x528730ed512682,0x428732a8512684,0x4286f2a8512686,0x44475118621688,
    0x6447511a62168a,0x528750ed51268c,0x4447531c62168e,0x4286f0aa512690,0x428730aa512692,0x428732ee512694,
    0x4286f2ee512696,0x628750aa512698,0x7447511b62169a,0x728752ab51269c,0x628750ee51269e,0x5286f0ac5126c0,
    0x528730ac5126c2,0x528732ac5126c4,0x5286f2ac5126c6,0x528752ac5126c8,0x4447515e6216ca,0x428752e95126cc,
    0x528752e85126ce,0x4286f0eb5126d0,0x428730eb5126d2,0x428732eb5126d4,0x4286f2eb5126d6,0x7447515d6216d8,
    0x628750eb5126da,0x628752eb5126dc,0x744753596216de,0x4446b11b721700,0x4446d11b721702,0x5446d15f721704,
    0x6286b2ac712706,0x4446f118721708,0x5446f11b72170a,0x5446f11e72170c,0x4446f11d72170e,0x4286d0a9712710,
    0x4447111b721712,0x628712ac712714,0x6286d2ac712716,0x44473118721718,0x5447311b72171a,0x5447311e72171c,
    0x4447311d72171e,0x5286d0e9712740,0x64471318721742,0x728712ec712744,0x7286d2ec712746,0x64473318721748,
    0x6447331a72174a,0x7447335a72174c,0x7447335872174e,0x6446b318721750,0x6446d318721752,0x7446d35a721754,
    0x7286b2ec712756,0x6446f318721758,0x6446f31a72175a,0x7446f35a72175c,0x7446f35872175e,0x5286f0a9712780,
    0x528730a9712782,0x628732ec712784,0x6286f2ec712786,0x428752ec712788,0x528750a971278a,0x728750ed71278c,
    0x5447531c72178e,0x5286f0ab712790,0x528730ab712792,0x628732aa712794,0x6286f2aa712796,0x628750aa712798,
    0x7447511b72179a,0x528750ef71279c,0x428752aa71279e,0x4286f0af7127c0,0x428730af7127c2,0x628732af7127c4,
    0x6286f2af7127c6,0x728752ae7127c8,0x628752af7127ca,0x428752eb7127cc,0x528752ea7127ce,0x4286f0e97127d0,
    0x428730e97127d2,0x728732ac7127d4,0x7286f2ac7127d6,0x528752ac7127d8,0x428750e97127da,0x5447535a7217dc,
    0x728750ac7127de,0x4286b0a4b12800,0x4446d114f21802,0x5446f154d21804,0x5446f154f21806,0x4286b2a4912808,
    0x4446d154f2180a,0x4446f15482180c,0x5446f114f2180e,0x4286d0a4b12810,0x428710a4b12812,0x54473154d21814,
    0x54473154f21816,0x4286d2a4912818,0x428712a491281a,0x4447315482181c,0x54473114f2181e,0x5286f0a4912840,
    0x528730a4912842,0x44475354c21844,0x528750a4912846,0x5286f2a4912848,0x528732a491284a,0x4447515482184c,
    0x528752a491284e,0x5286f0a4b12850,0x528730a4b12852,0x628750a4a12854,0x728750a4b12856,0x5286f2e4f12858,
    0x528732e4f1285a,0x5447515492185c,0x728750e4f1285e,0x4286b0e4b12880,0x4446d314921882,0x5446f314921884,
    0x4446f314a21886,0x4286b2e4b12888,0x4446d354c2188a,0x5446f35492188c,0x4446f314e2188e,0x4286d0e4b12890,
    0x428710e4b12892,0x54473314921894,0x44473314a21896,0x4286d2e4b12898,0x428712e4b1289a,0x5447335492189c,
    0x44473314e2189e,0x4286f0a4c128c0,0x428730a4c128c2,0x428750e48128c4,0x528752a4d128c6,0x5286f2a4d128c8,
    0x528732a4d128ca,0x428750a4c128cc,0x528750a4d128ce,0x5286f0e4b128d0,0x528730e4b128d2,0x628750e4a128d4,
    0x728750e4b128d6,0x5286f2e4b128d8,0x528732e4b128da,0x54475114d218dc,0x728752e4b128de,0x4286b0a6912900,
    0x4446d115a21902,0x5446f155d21904,0x4446f155e21906,0x5446b155b21908,0x5446d155b2190a,0x5446f115c2190c,
    0x4446f155b2190e,0x4286d0a6912910,0x428710a6912912,0x54473155d21914,0x44473155e21916,0x6286d2a6c12918,
    0x54471155b2191a,0x54473115c2191c,0x44473155b2191e,0x5286f0a6912940,0x528730a6912942,0x428750a6812944,
    0x528750a6912946,0x6286f2e6c12948,0x628732e6c1294a,0x628750e6c1294c,0x74475155a2194e,0x4286f0a6a12950,
    0x428730a6a12952,0x628750a6a12954,0x74475355f21956,0x6286f2a6a12958,0x628732a6a1295a,0x428752a6a1295c,
    0x64475155b2195e,0x4286d0e6a12980,0x428710e6a12982,0x54473355d21984,0x54473355f21986,0x6286d2e6c12988,
    0x54471355f2198a,0x5447335582198c,0x54473355a2198e,0x4286b0e6a12990,0x4446d315a21992,0x5446f355d21994,
    0x5446f355f21996,0x5446b355f21998,0x5446d355f2199a,0x5446f35582199c,0x5446f355a2199e,0x4286f0e6a129c0,
    0x428730e6a129c2,0x628750e6a129c4,0x74475155f219c6,0x6286f2a6e129c8,0x628732a6e129ca,0x428752e6a129cc,
    0x64475355b219ce,0x4286f0a6c129d0,0x428730a6c129d2,0x428752a6c129d4,0x64475155e219d6,0x6286f2a6c129d8,
    0x628732a6c129da,0x544753558219dc,0x74475355a219de,0x4446b116d21a00,0x4446d116d21a02,0x4446f156c21a04,
    0x5446f116b21a06,0x4446d156c21a08,0x4286b2a5c12a0a,0x5446f116f21a0c,0x5446f116d21a0e,0x4286d0a5812a10,
    0x44471116d21a12,0x44473156c21a14,0x54473116b21a16,0x428712a5c12a18,0x4286d2a5c12a1a,0x54473116f21a1c,
    0x54473116d21a1e,0x4286f0a5812a40,0x428730a5812a42,0x428750a5812a44,0x64475356e21a46,0x528732a5912a48,
    0x5286f2a5912a4a,0x64475316e21a4c,0x44475316c21a4e,0x4286f0e5e12a50,0x428730e5e12a52,0x54475356d21a54,
    0x74475116b21a56,0x528732a5b12a58,0x5286f2a5b12a5a,0x74475316f21a5c,0x628750e5e12a5e,0x6446b316821a80,
    0x6446d316821a82,0x6446f316821a84,0x6446f356e21a86,0x6446d356e21a88,0x6446b356e21a8a,0x6446f316e21a8c,
    0x7446f316d21a8e,0x5286d0e5e12a90,0x64471316821a92,0x64473316821a94,0x64473356e21a96,0x64471356e21a98,
    0x5286d2e5912a9a,0x64473316e21a9c,0x74473316d21a9e,0x4286f0e5912ac0,0x428730e5912ac2,0x64475316821ac4,
    0x428750e5912ac6,0x428732e5912ac8,0x4286f2e5912aca,0x428752e5912acc,0x64475116c21ace,0x5286f0e5a12ad0,
    0x528730e5a12ad2,0x728750e5a12ad4,0x54475316b21ad6,0x428732e5b12ad8,0x4286f2e5b12ada,0x628752e5b12adc,
    0x74475116d21ade,0x4286b0a7d12b00,0x4446d117821b02,0x5446f157d21b04,0x4446f117a21b06,0x5446d157921b08,
    0x6286b2a7912b0a,0x5446f117e21b0c,0x4446f157921b0e,0x4286d0a7d12b10,0x428710a7d12b12,0x54473157d21b14,
    0x44473117a21b16,0x628712a7912b18,0x6286d2a7912b1a,0x54473117e21b1c,0x44473157921b1e,0x5286f0a7912b40,
    0x528730a7912b42,0x44475117821b44,0x528750a7912b46,0x728732a7912b48,0x7286f2a7912b4a,0x728752a7912b4c,
    0x54475317c21b4e,0x4286f0e7e12b50,0x428730e7e12b52,0x54475357d21b54,0x74475357f21b56,0x728732e7f12b58,
    0x7286f2e7f12b5a,0x64475317f21b5c,0x428750e7e12b5e,0x5286d0e7e12b80,0x64471317c21b82,0x74473357d21b84,
    0x74473357f21b86,0x74471357b21b88,0x7286d2e7812b8a,0x64473357b21b8c,0x74473317c21b8e,0x6446b317c21b90,
    0x6446d317c21b92,0x7446f357d21b94,0x7446f357f21b96,0x7446d357b21b98,0x7446b357b21b9a,0x6446f357b21b9c,
    0x7446f317c21b9e,0x4286f0e7b12bc0,0x428730e7b12bc2,0x74475157d21bc4,0x628750e7b12bc6,0x728732e7a12bc8,
    0x7286f2e7a12bca,0x44475357b21bcc,0x528752e7a12bce,0x4286f0a7d12bd0,0x428730a7d12bd2,0x528750e7812bd4,
    0x44475317a21bd6,0x728732e7812bd8,0x7286f2e7812bda,0x628750a7d12bdc,0x74475357821bde,0x4446b11fb21c00,
    0x4446d11fb21c02,0x4446f158c21c04,0x5446f11fb21c06,0x5446f119d21c08,0x5446f15fb21c0a,0x4446b15fb21c0c,
    0x4446d15fb21c0e,0x4286d0abf12c10,0x4447111fb21c12,0x44473158c21c14,0x5447311fb21c16,0x54473119d21c18,
    0x5447315fb21c1a,0x4286d2aea12c1c,0x4447115fb21c1e,0x5286f0ad912c40,0x528730ad912c42,0x428752e8c12c44,
    0x528750ad912c46,0x4447515c821c48,0x6447515ea21c4a,0x5286f2ad912c4c,0x528732ad912c4e,0x5286f0ebf12c50,
    0x528730ebf12c52,0x628752eae12c54,0x7447511fb21c56,0x628752aea12c58,0x7447515fb21c5a,0x4286f2eae12c5c,
    0x428732eae12c5e,0x4286f0ec812c80,0x428730ec812c82,0x44475158c21c84,0x6447531ea21c86,0x4447535c821c88,
    0x528752ed912c8a,0x5286f2ed912c8c,0x528732ed912c8e,0x5286f0abf12c90,0x528730abf12c92,0x5447531d921c94,
    0x728750efb12c96,0x5447535d921c98,0x728750abf12c9a,0x4286f2aae12c9c,0x428732aae12c9e,0x4286b0efb12cc0,
    0x4446d31d921cc2,0x5446f31d921cc4,0x5446f31fb21cc6,0x5446f35d921cc8,0x4446f31ae21cca,0x4446b35d921ccc,
    0x4446d35d921cce,0x4286d0efb12cd0,0x428710efb12cd2,0x5447331d921cd4,0x5447331fb21cd6,0x5447335d921cd8,
    0x4447331ae21cda,0x4286d2eae12cdc,0x4447135d921cde,0x4446b119c21d00,0x4446d119c21d02,0x4446f11d821d04,
    0x5446f11eb21d06,0x5446f15d821d08,0x5446f15fa21d0a,0x5446b15fa21d0c,0x5446d15fa21d0e,0x4286d0aac12d10,
    0x44471119c21d12,0x4447311d821d14,0x5447311eb21d16,0x5447315d821d18,0x5447315fa21d1a,0x6286d2a9f12d1c,
    0x5447115fa21d1e,0x4286f0eac12d40,0x428730eac12d42,0x44475359c21d44,0x528752ebd12d46,0x5447515d821d48,
    0x7447515fa21d4a,0x7286f2ebd12d4c,0x728732ebd12d4e,0x4286f0e8e12d50,0x428730e8e12d52,0x628752e8e12d54,
    0x7447535af21d56,0x428750e8e12d58,0x6447531af21d5a,0x6286f2e8e12d5c,0x628732e8e12d5e,0x5286f0edb12d80,
    0x528730edb12d82,0x5447531c921d84,0x728752a9f12d86,0x4447535c921d88,0x6447511af21d8a,0x7286f2a9f12d8c,
    0x728732a9f12d8e,0x4286f0aac12d90,0x428730aac12d92,0x428752aac12d94,0x6447531fa21d96,0x54475119c21d98,
    0x7447511be21d9a,0x6286f2ee812d9c,0x628732ee812d9e,0x4286d0e8e12dc0,0x428710e8e12dc2,0x44473359c21dc4,
    0x5447335af21dc6,0x54473319c21dc8,0x4447331af21dca,0x6286d2ebd12dcc,0x628712ebd12dce,0x4286b0e8e12dd0,
    0x4446d319c21dd2,0x4446f359c21dd4,0x5446f35af21dd6,0x5446f319c21dd8,0x4446f31af21dda,0x6286b2ebd12ddc,
    0x5446d35c921dde,0x4446b119f21e00,0x4446d119f21e02,0x4446f15ac21e04,0x4446f11ca21e06,0x5446f119f21e08,
    0x4446f11ac21e0a,0x4446d15f921e0c,0x4286b2ad812e0e,0x4286d0ad812e10,0x44471119f21e12,0x4447315ac21e14,
    0x4447311ca21e16,0x54473119f21e18,0x4447311ac21e1a,0x428712ad812e1c,0x4286d2ad812e1e,0x4286f0ad812e40,
    0x428730ad812e42,0x428750ad812e44,0x6447511ca21e46,0x528750e8d12e48,0x428752ad812e4a,0x428732ad812e4c,
    0x4286f2ad812e4e,0x5286f0eaf12e50,0x528730eaf12e52,0x628750afa12e54,0x728750aeb12e56,0x728750eaf12e58,
    0x5447515f921e5a,0x428732afa12e5c,0x4286f2afa12e5e,0x4286f0a8d12e80,0x428730a8d12e82,0x6447531e821e84,
    0x4447531ca21e86,0x428750a8d12e88,0x6447511ac21e8a,0x528732a9c12e8c,0x5286f2a9c12e8e,0x5286f0efa12e90,
    0x528730efa12e92,0x728750efa12e94,0x5447531db21e96,0x54475119f21e98,0x728752efa12e9a,0x528732efa12e9c,
    0x5286f2efa12e9e,0x5286b0e8d12ec0,0x6446d31db21ec2,0x6446f31e821ec4,0x7446f31db21ec6,0x6446f35ca21ec8,
    0x7446f35f921eca,0x6446d358e21ecc,0x6446b358e21ece,0x5286d0e8d12ed0,0x528710e8d12ed2,0x6447331e821ed4,
    0x7447331db21ed6,0x6447335ca21ed8,0x7447335f921eda,0x64471358e21edc,0x5286d2efa12ede,0x4446b11ad21f00,
    0x4446d11ad21f02,0x5446f11e921f04,0x5446f158f21f06,0x5446f119e21f08,0x4446f15e921f0a,0x5446d15e921f0c,
    0x5446b15e921f0e,0x4286d0ae912f10,0x4447111ad21f12,0x5447311e921f14,0x54473158f21f16,0x54473119e21f18,
    0x4447315e921f1a,0x5447115e921f1c,0x6286d2af812f1e,0x5286f0ae912f40,0x528730ae912f42,0x428752ebc12f44,
    0x528752ead12f46,0x728752ae912f48,0x628752af812f4a,0x628732ebc12f4c,0x6286f2ebc12f4e,0x5286f0e8f12f50,
    0x528730e8f12f52,0x5447511e921f54,0x728752e8f12f56,0x528750e8f12f58,0x4447515e921f5a,0x728732e8f12f5c,
    0x7286f2e8f12f5e,0x5286f0a9e12f80,0x528730a9e12f82,0x7447515ad21f84,0x54475158f21f86,0x428750a8f12f88,
    0x6447511ad21f8a,0x628732a8f12f8c,0x6286f2a8f12f8e,0x4286f0aad12f90,0x428730aad12f92,0x528750ef812f94,
    0x4447531da21f96,0x54475119e21f98,0x7447511bc21f9a,0x728732abc12f9c,0x7286f2abc12f9e,0x5286d0e8f12fc0,
    0x528710e8f12fc2,0x6447335bc21fc4,0x64473359e21fc6,0x7447335da21fc8,0x6447335e921fca,0x728712ebc12fcc,
    0x7286d2ebc12fce,0x5286b0e8f12fd0,0x6446d31f821fd2,0x6446f35bc21fd4,0x6446f359e21fd6,0x7446f35da21fd8,
    0x6446f35e921fda,0x7446d359e21fdc,0x7286b2ebc12fde]

theorem row9_3 : row9 packed9 1 32 matches9_3 = true := by decide +kernel

end Audit43.Binary.Eight.Links
end

-- LinksRows9_1
/-! Explicit witnesses for all nonzero extensions of a pair of equations. -/
noncomputable section
namespace Audit43.Binary.Eight.Links

set_option maxRecDepth 20000
set_option maxHeartbeats 5000000

def matches9_4 : List ℕ :=
  [0x1e807139612002,0x3e80b31d342004,0x3e80b33e742006,0x1880d111842008,0x1c80d315a4200a,0x1c80d15ba4200c,
    0x1c80d11fa4200e,0x28423118421010,0x28433118421012,0x3e43535f351014,0x2e43537c651016,0x3c437153a51018,
    0x3e437356b5101a,0x3e437118b5101c,0x3e43715db5101e,0x150350e9124040,0x350351e8324042,0x2c45717d261044,
    0x44477118421046,0x44479118421048,0x6447933862104a,0x6447913c62104c,0x6447917e62104e,0x1d0350ee524050,
    0x3d0351a8724052,0x3e457178361054,0x5647711f521056,0x46479358521058,0x4647931a52105a,0x4647915d52105c,
    0x4647911f52105e,0x1c8590e1682080,0x4447b118421082,0x588590a9482084,0x7647b31a521086,0x1c8591a1e82088,
    0x4447b33862108a,0x6447b37a62108c,0x7c8593a9e8208e,0x1c8590e3682090,0x4447b119421092,0x7c8592eb682094,
    0x6447b15b421096,0x388591e3c82098,0x5647b13972109a,0x6647b17b72109c,0x788593ebc8209e,0x188592e54820c0,
    0x4647b15d5210c2,0x588590ed4820c4,0x7647b11f5210c6,0x6447b13c6210c8,0x7c8591e7e820ca,0x1c8593efe820cc,
    0x4447b17e6210ce,0x1c8590a56820d0,0x4447b31d4210d2,0x7c8592ad6820d4,0x6447b35f4210d6,0x6647b33c7210d8,
    0x788591a7c820da,0x3c8591ede820dc,0x5447b13f6210de,0x2a42ca18521100,0x2a444a1d521102,0x2844ca1a241104,
    0x2844ca38641106,0x3844ea52841108,0x3844ea1784110a,0x2a44ea1b94110c,0x3a44ea5f94110e,0x2842da1a421110,
    0x28445a1f421112,0x3a44da1e341114,0x2844da7e641116,0x2a44fa12941118,0x3a44fa5694111a,0x2844fa5b84111c,
    0x3a44fa7ad4111e,0x4447d118421140,0x6447d13c621142,0x4447f118421144,0x44481118421146,0x44483118421148,
    0x4648331a52114a,0x6448313c62114c,0x7448317e62114e,0x4647d11f521150,0x6447d37a621152,0x5647f11f521154,
    0x5648111f521156,0x6448337a621158,0x7448333862115a,0x5648315d52115c,0x4648311f52115e,0x44485118421180,
    0x44487118421182,0x7448515a421184,0x7448715a421186,0x56485178721188,0x5648717872118a,0x7648713a72118c,
    0x7648513a72118e,0x56485358521190,0x56487358521192,0x7648531a521194,0x7648731a521196,0x54485338621198,
    0x5448733862119a,0x6448737a62119c,0x6448537a62119e,0x5648515d5211c0,0x5648715d5211c2,0x7648511f5211c4,
    0x7648711f5211c6,0x6448713c6211c8,0x6448513c6211ca,0x5448517e6211cc,0x5448717e6211ce,0x4448531c4211d0,
    0x4448731c4211d2,0x7448535e4211d4,0x7448735e4211d6,0x7648737d7211d8,0x7648537d7211da,0x5648533f7211dc,
    0x5648733f7211de,0x1a85a9ed512200,0x1e85abea712202,0x6e85bbac712204,0x6e85b9ad712206,0x44489118421208,
    0x4648913a72120a,0x6448933a62120c,0x4648911f52120e,0x4448b118421210,0x4648b15d521212,0x7648b31a521214,
    0x7648b358521216,0x4448d118421218,0x5648d13a72121a,0x7448d33a62121c,0x4648d11f52121e,0x4448f118421240,
    0x6448f13c621242,0x4448f338621244,0x4448f37a621246,0x44491118421248,0x4449111a42124a,0x6449113c62124c,
    0x4449133a62124e,0x4648f11f521250,0x4648f15d521252,0x7648f31a521254,0x7648f358521256,0x6649113a721258,
    0x4649133c72125a,0x7649135a52125c,0x4649111f52125e,0x44493118421280,0x44493158421282,0x6449311a421284,
    0x76493358521286,0x4449333a621288,0x4449337a62128a,0x6449337862128c,0x6449333862128e,0x44493119421290,
    0x4649335b521292,0x76493319521294,0x6449315b421296,0x56493139721298,0x5449337b62129a,0x6649317b72129c,
    0x7449333962129e,0x4449331e4212c0,0x4649315d5212c2,0x7649311f5212c4,0x6449335c4212c6,0x7649337f7212c8,
    0x6449313c6212ca,0x4649333d7212cc,0x4449317e6212ce,0x4649311c5212d0,0x4449335f4212d2,0x6449331d4212d4,
    0x7649315e5212d6,0x7449317d6212d8,0x7449313d6212da,0x5649333c7212dc,0x5449317f6212de,0x28464a3f731300,
    0x3a464a79631302,0x44495118421304,0x4649515d521306,0x44497118421308,0x4649713a72130a,0x5449713f62130c,
    0x4649711f52130e,0x6649531a521310,0x76495358521312,0x7a465a7c631314,0x6a465a3f631316,0x7649733c721318,
    0x7649737d72131a,0x7449733a62131c,0x7649731a52131e,0x44499118421340,0x6449913c621342,0x7649931a521344,
    0x66499358521346,0x4449b118421348,0x5649b33c72134a,0x6449b13c62134c,0x7649b31a52134e,0x4649911f521350,
    0x5649915d521352,0x54499338621354,0x4449937a621356,0x7449b31d421358,0x7649b13972135a,0x4449b37a62135c,
    0x4649b11f52135e,0x4449d118421380,0x5449d158421382,0x6449d11a421384,0x7449d15a421386,0x4649d138721388,
    0x5649d17872138a,0x6649d17a72138c,0x7649d13a72138e,0x4649d31a521390,0x5649d35a521392,0x7649d318521394,
    0x6649d358521396,0x5449d33a621398,0x4449d37a62139a,0x6449d37862139c,0x7449d33862139e,0x4649d11d5213c0,
    0x5649d15d5213c2,0x7649d11f5213c4,0x6649d15f5213c6,0x6649d37e7213c8,0x6449d13c6213ca,0x4649d33c7213cc,
    0x5449d17e6213ce,0x4449d31e4213d0,0x5449d35e4213d2,0x6449d31c4213d4,0x7449d35c4213d6,0x6449d17d6213d8,
    0x6649d33f7213da,0x5449d13f6213dc,0x4649d37d7213de,0x2846ca19241400,0x4449f118421402,0x2846ca5c241404,
    0x4449f15b421406,0x444a1118421408,0x444a111a42140a,0x444a115842140c,0x544a115b42140e,0x444a3118421410,
    0x444a5118421412,0x444a315b421414,0x444a515b421416,0x444a7118421418,0x444a711a42141a,0x444a715842141c,
    0x544a715b42141e,0x2846da1a241440,0x4449f31d421442,0x2846da5e241444,0x4449f35f421446,0x444a135c421448,
    0x544a135f42144a,0x544a131d42144c,0x444a131e42144e,0x444a331d421450,0x444a531d421452,0x444a335f421454,
    0x444a535f421456,0x444a735c421458,0x544a735f42145a,0x544a731d42145c,0x444a731e42145e,0x444a9118421480,
    0x444ab118421482,0x644a911a421484,0x644ab11a421486,0x444ad118421488,0x644ad15a42148a,0x444ad31c42148c,
    0x644ad35e42148e,0x444a9119421490,0x444ab119421492,0x444a935d421494,0x444ab35d421496,0x544ad119421498,
    0x744ad15b42149a,0x544ad31d42149c,0x744ad35f42149e,0x444af1184214c0,0x444b11184214c2,0x644af11a4214c4,
    0x644b111a4214c6,0x444b31184214c8,0x644b315a4214ca,0x444b331c4214cc,0x644b335e4214ce,0x444af1194214d0,
    0x444b11194214d2,0x444af35d4214d4,0x444b135d4214d6,0x544b31194214d8,0x744b315b4214da,0x544b331d4214dc,
    0x744b335f4214de,0x2a46ca1e341500,0x4649f11f521502,0x3a46ca5a341504,0x5649f15d521506,0x564a115d521508,
    0x464a115e52150a,0x564a111c52150c,0x464a111f52150e,0x464a311f521510,0x464a511f521512,0x564a315d521514,
    0x564a515d521516,0x564a715d521518,0x464a715e52151a,0x564a711c52151c,0x464a711f52151e,0x464a331a521540,
    0x464a531a521542,0x564a3358521544,0x564a5358521546,0x464a7318521548,0x464a731a52154a,0x564a735852154c,
    0x564a735a52154e,0x2a46da1d341550,0x4649f31a521552,0x3a46da59341554,0x5649f358521556,0x464a1318521558,
    0x464a131a52155a,0x564a135852155c,0x564a135a52155e,0x664af35a521580,0x664b135a521582,0x764af31a521584,
    0x764b131a521586,0x464b3318521588,0x664b335a52158a,0x564b335852158c,0x764b331a52158e,0x464af11d521590,
    0x464b111d521592,0x764af11f521594,0x764b111f521596,0x564b315d521598,0x764b311f52159a,0x464b335952159c,
    0x664b331b52159e,0x464a911d5215c0,0x464ab11d5215c2,0x764a911f5215c4,0x764ab11f5215c6,0x564ad15d5215c8,
    0x764ad11f5215ca,0x464ad3595215cc,0x664ad31b5215ce,0x664a935a5215d0,0x664ab35a5215d2,0x764a931a5215d4,
    0x764ab31a5215d6,0x464ad3185215d8,0x664ad35a5215da,0x564ad3585215dc,0x764ad31a5215de,0x2846ca3b641600,
    0x4449f13c621602,0x4449f17e621604,0x2846ca7f641606,0x544a117d621608,0x444a117e62160a,0x544a113f62160c,
    0x444a113c62160e,0x544a313c621610,0x544a513c621612,0x544a517e621614,0x544a317e621616,0x444a717d621618,
    0x544a717e62161a,0x444a713f62161c,0x544a713c62161e,0x6449f338621640,0x6846da39641642,0x6846da7d641644,
    0x6449f37a621646,0x644a133a621648,0x644a133862164a,0x644a137862164c,0x644a137a62164e,0x744a5338621650,
    0x744a3338621652,0x744a337a621654,0x744a537a621656,0x744a733a621658,0x744a733862165a,0x744a737862165c,
    0x744a737a62165e,0x444b3338621680,0x644b337a621682,0x644b317e621684,0x444b313c621686,0x444af13c621688,
    0x444b113c62168a,0x644b133a62168c,0x644af33a62168e,0x444b317d621690,0x644b313f621692,0x644b317f621694,
    0x444b313d621696,0x544af13d621698,0x544b113d62169a,0x744b113f62169c,0x744af13f62169e,0x444ad37a6216c0,
    0x644ad3386216c2,0x644ad13c6216c4,0x444ad17e6216c6,0x644ab13c6216c8,0x644a913c6216ca,0x444a933a6216cc,
    0x444ab33a6216ce,0x444ad13f6216d0,0x644ad17d6216d2,0x644ad13d6216d4,0x444ad17f6216d6,0x744ab13d6216d8,
    0x744a913d6216da,0x544a913f6216dc,0x544ab13f6216de,0x2a46ca3d741700,0x4649f13a721702,0x5649f178721704,
    0x3a46ca79741706,0x564a1139721708,0x464a113a72170a,0x464a117b72170c,0x564a117872170e,0x564a313a721710,
    0x564a513a721712,0x464a5178721714,0x464a3178721716,0x464a7139721718,0x564a713a72171a,0x564a717b72171c,
    0x464a717872171e,0x764a533c721740,0x764a333c721742,0x664a337d721744,0x664a537d721746,0x764a737e721748,
    0x664a737d72174a,0x664a733c72174c,0x764a733f72174e,0x6649f33c721750,0x6a46da3b741752,0x7a46da7a741754,
    0x7649f37d721756,0x664a137e721758,0x764a137d72175a,0x764a133c72175c,0x664a133f72175e,0x464ad138721780,
    0x664ad17a721782,0x764ad13a721784,0x564ad33c721786,0x464a933c721788,0x464ab33c72178a,0x764ab13a72178c,
    0x764a913a72178e,0x464ad37d721790,0x664ad33f721792,0x764ad37f721794,0x564ad33d721796,0x564a9139721798,
    0x564ab13972179a,0x464ab37d72179c,0x464a937d72179e,0x464b333f7217c0,0x664b337d7217c2,0x764b333d7217c4,
    0x564b337f7217c6,0x764b11397217c8,0x764af1397217ca,0x664af37d7217cc,0x664b137d7217ce,0x464b317a7217d0,
    0x664b31387217d2,0x764b333c7217d4,0x564b313a7217d6,0x664b133c7217d8,0x664af33c7217da,0x564af13a7217dc,
    0x564b113a7217de,0x2846ea32c41800,0x444b5118421802,0x444b7118421804,0x564b7138721806,0x2a46ea52941808,
    0x464b517872180a,0x444b715842180c,0x564b717872180e,0x444b9118421810,0x444bb118421812,0x444bd118421814,
    0x464bd138721816,0x564b9178721818,0x564bb17872181a,0x444bd15842181c,0x464bd17872181e,0x444bf118421840,
    0x444c1118421842,0x444c3118421844,0x444c5118421846,0x444bf158421848,0x444c115842184a,0x444c315842184c,
    0x444c515842184e,0x664c1138721850,0x664bf138721852,0x764c3138721854,0x764c5138721856,0x664c1178721858,
    0x664bf17872185a,0x764c317872185c,0x764c517872185e,0x2846fa12841880,0x444b5378621882,0x564b7318521884,
    0x444b7378621886,0x2a46fa32d41888,0x464b535852188a,0x564b735852188c,0x444b733862188e,0x544b9378621890,
    0x544bb378621892,0x564bd318521894,0x544bd378621896,0x464b9358521898,0x464bb35852189a,0x564bd35852189c,
    0x544bd33862189e,0x644c13786218c0,0x644bf3786218c2,0x644c33786218c4,0x644c53786218c6,0x644c13386218c8,
    0x644bf3386218ca,0x644c33386218cc,0x644c53386218ce,0x464bf3185218d0,0x464c13185218d2,0x564c33185218d4,
    0x564c53185218d6,0x464bf3585218d8,0x464c13585218da,0x564c33585218dc,0x564c53585218de,0x2846ea33c41900,
    0x444b5119421902,0x444b7119421904,0x564b7139721906,0x3a46ea53941908,0x564b517972190a,0x544b715942190c,
    0x464b717972190e,0x444b9119421910,0x444bb119421912,0x444bd119421914,0x464bd139721916,0x464b9179721918,
    0x464bb17972191a,0x544bd15942191c,0x564bd17972191e,0x444bf119421940,0x444c1119421942,0x444c3119421944,
    0x444c5119421946,0x544bf159421948,0x544c115942194a,0x544c315942194c,0x544c515942194e,0x664c1139721950,
    0x664bf139721952,0x764c3139721954,0x764c5139721956,0x764c1179721958,0x764bf17972195a,0x664c317972195c,
    0x664c517972195e,0x544b9379621980,0x544bb379621982,0x564bd319521984,0x544bd379621986,0x564b9359521988,
    0x564bb35952198a,0x464bd35952198c,0x444bd33962198e,0x2846fa13841990,0x444b5379621992,0x564b7319521994,
    0x444b7379621996,0x3a46fa33d41998,0x564b535952199a,0x464b735952199c,0x544b733962199e,0x464bf3195219c0,
    0x464c13195219c2,0x564c33195219c4,0x564c53195219c6,0x564bf3595219c8,0x564c13595219ca,0x464c33595219cc,
    0x464c53595219ce,0x644c13796219d0,0x644bf3796219d2,0x644c33796219d4,0x644c53796219d6,0x744c13396219d8,
    0x744bf3396219da,0x744c33396219dc,0x744c53396219de,0x2a46ea16941a00,0x464b513a721a02,0x444b711a421a04,
    0x564b713a721a06,0x444b515a421a08,0x2846ea76c41a0a,0x564b717a721a0c,0x444b715a421a0e,0x564b913a721a10,
    0x564bb13a721a12,0x444bd11a421a14,0x464bd13a721a16,0x444bb15a421a18,0x444b915a421a1a,0x464bd17a721a1c,
    0x444bd15a421a1e,0x444bf11a421a40,0x444c111a421a42,0x444c311a421a44,0x444c511a421a46,0x444c115a421a48,
    0x444bf15a421a4a,0x444c515a421a4c,0x444c315a421a4e,0x664c113a721a50,0x664bf13a721a52,0x764c313a721a54,
    0x764c513a721a56,0x664bf17a721a58,0x664c117a721a5a,0x764c517a721a5c,0x764c317a721a5e,0x664b731a521a80,
    0x644b737a621a82,0x7a46fa76d41a84,0x764b531a521a86,0x644b733a621a88,0x664b735a521a8a,0x644b533a621a8c,
    0x6846fa56841a8e,0x664bd31a521a90,0x744bd37a621a92,0x764b931a521a94,0x764bb31a521a96,0x744bd33a621a98,
    0x664bd35a521a9a,0x744bb33a621a9c,0x744b933a621a9e,0x444c337a621ac0,0x444c537a621ac2,0x444c137a621ac4,
    0x444bf37a621ac6,0x444c533a621ac8,0x444c333a621aca,0x444bf33a621acc,0x444c133a621ace,0x664c331a521ad0,
    0x664c531a521ad2,0x764bf31a521ad4,0x764c131a521ad6,0x664c535a521ad8,0x664c335a521ada,0x764c135a521adc,
    0x764bf35a521ade,0x2a46ea17941b00,0x464b513b721b02,0x444b711b421b04,0x564b713b721b06,0x544b515b421b08,
    0x3846ea77c41b0a,0x464b717b721b0c,0x544b715b421b0e,0x564b913b721b10,0x564bb13b721b12,0x444bd11b421b14,
    0x464bd13b721b16,0x544bb15b421b18,0x544b915b421b1a,0x564bd17b721b1c,0x544bd15b421b1e,0x444bf11b421b40,
    0x444c111b421b42,0x444c311b421b44,0x444c511b421b46,0x544c115b421b48,0x544bf15b421b4a,0x544c515b421b4c,
    0x544c315b421b4e,0x664c113b721b50,0x664bf13b721b52,0x764c313b721b54,0x764c513b721b56,0x764bf17b721b58,
    0x764c117b721b5a,0x664c517b721b5c,0x664c317b721b5e,0x664bd31b521b80,0x744bd37b621b82,0x764b931b521b84,
    0x764bb31b521b86,0x644bd33b621b88,0x764bd35b521b8a,0x644bb33b621b8c,0x644b933b621b8e,0x664b731b521b90,
    0x644b737b621b92,0x7a46fa77d41b94,0x764b531b521b96,0x744b733b621b98,0x764b735b521b9a,0x744b533b621b9c,
    0x7846fa57841b9e,0x664c331b521bc0,0x664c531b521bc2,0x764bf31b521bc4,0x764c131b521bc6,0x764c535b521bc8,
    0x764c335b521bca,0x664c135b521bcc,0x664bf35b521bce,0x444c337b621bd0,0x444c537b621bd2,0x444c137b621bd4,
    0x444bf37b621bd6,0x544c533b621bd8,0x544c333b621bda,0x544bf33b621bdc,0x544c133b621bde,0x2846ea1a841c00,
    0x444b513e621c02,0x564b711d521c04,0x444b713e621c06,0x564b715d521c08,0x444b717e621c0a,0x2a46ea7fd41c0c,
    0x464b515d521c0e,0x544b913e621c10,0x544bb13e621c12,0x564bd11d521c14,0x544bd13e621c16,0x564bd15d521c18,
    0x544bd17e621c1a,0x464b915d521c1c,0x464bb15d521c1e,0x644c113e621c40,0x644bf13e621c42,0x644c313e621c44,
    0x644c513e621c46,0x644c317e621c48,0x644c517e621c4a,0x644c117e621c4c,0x644bf17e621c4e,0x464bf11d521c50,
    0x464c111d521c52,0x564c311d521c54,0x564c511d521c56,0x564c315d521c58,0x564c515d521c5a,0x464bf15d521c5c,
    0x464c115d521c5e,0x444bf31c421c80,0x444c131c421c82,0x444c331c421c84,0x444c531c421c86,0x444c335c421c88,
    0x444c535c421c8a,0x444bf35c421c8c,0x444c135c421c8e,0x664c137f721c90,0x664bf37f721c92,0x764c337f721c94,
    0x764c537f721c96,0x764c333f721c98,0x764c533f721c9a,0x664c133f721c9c,0x664bf33f721c9e,0x2846fa7ec41cc0,
    0x444b531c421cc2,0x444b731c421cc4,0x564b737f721cc6,0x444b735c421cc8,0x564b733f721cca,0x2a46fa5b941ccc,
    0x464b533f721cce,0x444b931c421cd0,0x444bb31c421cd2,0x444bd31c421cd4,0x464bd37f721cd6,0x444bd35c421cd8,
    0x464bd33f721cda,0x564b933f721cdc,0x564bb33f721cde,0x2846ea1b841d00,0x444b513f621d02,0x564b711c521d04,
    0x444b713f621d06,0x464b715c521d08,0x544b717f621d0a,0x3a46ea7ed41d0c,0x564b515c521d0e,0x544b913f621d10,
    0x544bb13f621d12,0x564bd11c521d14,0x544bd13f621d16,0x464bd15c521d18,0x444bd17f621d1a,0x564b915c521d1c,
    0x564bb15c521d1e,0x644c113f621d40,0x644bf13f621d42,0x644c313f621d44,0x644c513f621d46,0x744c317f621d48,
    0x744c517f621d4a,0x744c117f621d4c,0x744bf17f621d4e,0x464bf11c521d50,0x464c111c521d52,0x564c311c521d54,
    0x564c511c521d56,0x464c315c521d58,0x464c515c521d5a,0x564bf15c521d5c,0x564c115c521d5e,0x664c137e721d80,
    0x664bf37e721d82,0x764c337e721d84,0x764c537e721d86,0x664c333e721d88,0x664c533e721d8a,0x764c133e721d8c,
    0x764bf33e721d8e,0x444bf31d421d90,0x444c131d421d92,0x444c331d421d94,0x444c531d421d96,0x544c335d421d98,
    0x544c535d421d9a,0x544bf35d421d9c,0x544c135d421d9e,0x444b931d421dc0,0x444bb31d421dc2,0x444bd31d421dc4,
    0x464bd37e721dc6,0x544bd35d421dc8,0x564bd33e721dca,0x544b935d421dcc,0x544bb35d421dce,0x2846fa7fc41dd0,
    0x444b531d421dd2,0x444b731d421dd4,0x564b737e721dd6,0x544b735d421dd8,0x464b733e721dda,0x3846fa3fc41ddc,
    0x544b535d421dde,0x2a46ea3bd41e00,0x464b511f521e02,0x564b711f521e04,0x444b713c621e06,0x444b717c621e08,
    0x564b715f521e0a,0x444b517c621e0c,0x2846ea5e841e0e,0x464b911f521e10,0x464bb11f521e12,0x564bd11f521e14,
    0x544bd13c621e16,0x544bd17c621e18,0x564bd15f521e1a,0x544bb17c621e1c,0x544b917c621e1e,0x644c113c621e40,
    0x644bf13c621e42,0x644c313c621e44,0x644c513c621e46,0x644c517c621e48,0x644c317c621e4a,0x644bf17c621e4c,
    0x644c117c621e4e,0x464bf11f521e50,0x464c111f521e52,0x564c311f521e54,0x564c511f521e56,0x564c515f521e58,
    0x564c315f521e5a,0x464c115f521e5c,0x464bf15f521e5e,0x644c331e421e80,0x644c531e421e82,0x644bf31e421e84,
    0x644c131e421e86,0x644c135e421e88,0x644bf35e421e8a,0x644c535e421e8c,0x644c335e421e8e,0x464c337d721e90,
    0x464c537d721e92,0x564c137d721e94,0x564bf37d721e96,0x564bf33d721e98,0x564c133d721e9a,0x464c533d721e9c,
    0x464c333d721e9e,0x644b731e421ec0,0x664b737d721ec2,0x7a46fa1f941ec4,0x764b537d721ec6,0x644b535e421ec8,
    0x6846fa3ac41eca,0x664b733d721ecc,0x644b735e421ece,0x644bd31e421ed0,0x764bd37d721ed2,0x664b937d721ed4,
    0x664bb37d721ed6,0x644bb35e421ed8,0x644b935e421eda,0x764bd33d721edc,0x644bd35e421ede,0x2a46ea3ad41f00,
    0x464b511e521f02,0x564b711e521f04,0x444b713d621f06,0x544b717d621f08,0x464b715e521f0a,0x544b517d621f0c,
    0x3846ea5f841f0e,0x464b911e521f10,0x464bb11e521f12,0x564bd11e521f14,0x544bd13d621f16,0x444bd17d621f18,
    0x464bd15e521f1a,0x444bb17d621f1c,0x444b917d621f1e,0x644c113d621f40,0x644bf13d621f42,0x644c313d621f44,
    0x644c513d621f46,0x744c517d621f48,0x744c317d621f4a,0x744bf17d621f4c,0x744c117d621f4e,0x464bf11e521f50,
    0x464c111e521f52,0x564c311e521f54,0x564c511e521f56,0x464c515e521f58,0x464c315e521f5a,0x564c115e521f5c,
    0x564bf15e521f5e,0x464c337c721f80,0x464c537c721f82,0x564c137c721f84,0x564bf37c721f86,0x464bf33c721f88,
    0x464c133c721f8a,0x564c533c721f8c,0x564c333c721f8e,0x644c331f421f90,0x644c531f421f92,0x644bf31f421f94,
    0x644c131f421f96,0x744c135f421f98,0x744bf35f421f9a,0x744c535f421f9c,0x744c335f421f9e,0x644bd31f421fc0,
    0x764bd37c721fc2,0x644b931f421fc4,0x644bb31f421fc6,0x764bb33c721fc8,0x764b933c721fca,0x664bd33c721fcc,
    0x744bd35f421fce,0x644b731f421fd0,0x664b737c721fd2,0x6846fa7bc41fd4,0x644b531f421fd6,0x664b533c721fd8,
    0x6a46fa5e941fda,0x764b733c721fdc,0x744b735f421fde]

theorem row9_4 : row9 packed9 1 36 matches9_4 = true := by decide +kernel

def matches9_5 : List ℕ :=
  [0x28413118421002,0x2841931d251004,0x3a41935f651006,0x38419313851008,0x38419117f4100a,0x3a41935b85100c,
    0x2841931cb5100e,0x1c8272a8521010,0x2843b118421012,0x2843f118241014,0x3a43f15a741016,0x3843f113c41018,
    0x3843f316a5101a,0x3a43f15fc4101c,0x2843f119f4101e,0x4a82a8c8421020,0x4e442a7e621022,0x4c44ca1a241024,
    0x5e44ca58741026,0x5c44ca13e41028,0x4e44ca5684102a,0x5e44ca5de4102c,0x4c44ca1bd4102e,0x4a82b8cf731030,
    0x5e443a3b531032,0x5e44da5b351034,0x4c44da1d751036,0x4e44da52f51038,0x5c44da1685103a,0x5c44da18b5103c,
    0x5e44da5e85103e,0x2c45b11e261040,0x2847d11e241042,0x2845f139241044,0x2c47f11e261046,0x3a485355291048,
    0x2a48535d29104a,0x3848531729104c,0x2848511e28104e,0x2e45b35f371050,0x3a47d35f351052,0x3a45f338351054,
    0x2e47f35f371056,0x28485114381058,0x3a48535c39105a,0x2848511738105c,0x2848531e39105e,0x2c45b31b571060,
    0x3847d319751062,0x3c47f31b571064,0x2845f37e751066,0x2a485354b91068,0x2848531db9106a,0x3a48515fa8106c,
    0x3a485157a8106e,0x2e45b15c561070,0x2a47d15c741072,0x3e47f15c561074,0x3a45f17b741076,0x2a485154b81078,
    0x2a48535da9107a,0x2848531ea9107c,0x28485317a9107e,0x2c45b112c61080,0x2847d112c41082,0x3a485152581084,
    0x38485112d81086,0x2845f132b41088,0x2c47f112c6108a,0x3a48535279108c,0x38485312e9108e,0x2c45b113861090,
    0x2847d113a41092,0x2a485353491094,0x3a485353c91096,0x3845f133d41098,0x3c47f11386109a,0x2a48515378109c,
    0x3a485153e8109e,0x2e45b355b710a0,0x3a47d3579510a2,0x3a48515a5810a4,0x3a48535bc910a6,0x3e47f355b710a8,
    0x2a45f337e510aa,0x3848511af810ac,0x3848531b7910ae,0x2c45b314c710b0,0x3847d316c510b2,0x2848511b4810b4,
    0x2848511bc810b6,0x2c47f314c710b8,0x3845f376b510ba,0x2a48535ae910bc,0x2a48515b7810be,0x2c45b31a8710c0,
    0x3847d318a510c2,0x384853175910c4,0x2a48515ec810c6,0x2a4853546910c8,0x2848511ce810ca,0x2845f37fd510cc,
    0x3c47f31a8710ce,0x2e45b15b8610d0,0x2a47d159a410d2,0x2a4851574810d4,0x3848531fc910d6,0x284851147810d8,
    0x3a48535cf910da,0x3a45f17ed410dc,0x3e47f15b8610de,0x2c45b11fb610e0,0x2847d11f9410e2,0x2848531f4910e4,
    0x28485116c810e6,0x2a485354f910e8,0x2848531d6910ea,0x2c47f11fb610ec,0x2845f138e410ee,0x2e45b358c710f0,
    0x3a47d35ac510f2,0x3a48515e5810f4,0x3a485356c910f6,0x38485115e810f8,0x2848511c7810fa,0x2e47f358c710fc,
    0x3a45f33db510fe,0x15042548512200,0x1d04354d612202,0x3848aa1d521204,0x2848aa1e621206,0x2848aa14f21208,
    0x2a48aa54e2120a,0x3a48aa5bc2120c,0x3848aa1cb2120e,0x3504274e632210,0x3d04374a732212,0x6a48ba5e731214,
    0x7848ba1b631216,0x7a48ba56b31218,0x6848ba1783121a,0x6a48ba5f83121c,0x7848ba1db3121e,0x2c463918421220,
    0x2e46395c721222,0x2c495918421224,0x4c494b1f731226,0x3c495915a21228,0x5c494b16c3122a,0x5e494b5ac3122c,
    0x2c495919f2122e,0x444c7118421230,0x464c715c721232,0x444c9118421234,0x644c931f731236,0x544c9115a21238,
    0x744c9316c3123a,0x764c935ac3123c,0x444c9119f2123e,0x444cb118421240,0x664cb359531242,0x444cd118421244,
    0x764cd359531246,0x444cf118421248,0x764cf35953124a,0x644cf31d53124c,0x764cf35c53124e,0x444cb118521250,
    0x664cb358431252,0x544cd118521254,0x664cd358431256,0x444cf118521258,0x664cf35843125a,0x764cf35e43125c,
    0x644cf31f43125e,0x644cb31d631260,0x664cb35b631262,0x764cd35b631264,0x744cd31d631266,0x664cf35b631268,
    0x664cf35863126a,0x544cf11f62126c,0x644cf31d63126e,0x644cb31f731270,0x464cb15c721272,0x564cd15c721274,
    0x644cd31f731276,0x564cf15b721278,0x544cf11b72127a,0x564cf15c72127c,0x644cf31c73127e,0x444cb114c21280,
    0x664cb355b31282,0x664cf355b31284,0x444cf114a21286,0x444cd114c21288,0x764cd355b3128a,0x444cf114c2128c,
    0x664cf355d3128e,0x444cb115a21290,0x664cb354b31292,0x664cf354b31294,0x444cf115a21296,0x544cd115a21298,
    0x664cd354b3129a,0x664cf354f3129c,0x464cf155d2129e,0x644cb316c312a0,0x464cb156c212a2,0x764cf356a312a4,
    0x764cf3569312a6,0x464cd156c212a8,0x744cd316c312aa,0x464cf156c212ac,0x744cf316c312ae,0x644cb3178312b0,
    0x664cb357f312b2,0x644cf3178312b4,0x544cf117b212b6,0x664cd357f312b8,0x644cd3178312ba,0x464cf157d212bc,
    0x664cf357f312be,0x644cb31c9312c0,0x664cb359c312c2,0x744cf31c9312c4,0x644cf31eb312c6,0x644cf318d312c8,
    0x764cf359c312ca,0x744cd31c9312cc,0x764cd359c312ce,0x444cb11eb212d0,0x464cb15fa212d2,0x464cf15fa212d4,
    0x544cf11eb212d6,0x764cf35ae312d8,0x444cf11af212da,0x544cd11eb212dc,0x564cd15fa212de,0x444cb119f212e0,
    0x664cb35ac312e2,0x644cf31e8312e4,0x564cf15f9212e6,0x544cf119f212e8,0x664cf358e312ea,0x764cd35ac312ec,
    0x444cd119f212ee,0x644cb318f312f0,0x464cb15ad212f2,0x764cf35da312f4,0x444cf11da212f6,0x644cf318f312f8,
    0x464cf158f212fa,0x564cd15ad212fc,0x644cd318f312fe,0x1886c8cd142400,0x284a2a1c241402,0x1c86cacc142404,
    0x2a4a2a5e241406,0x2a4b8a56281408,0x3a4b8a5f28140a,0x2a4b8a5428140c,0x2a4b8a5c28140e,0x444d1118421410,
    0x444d3118421412,0x464d115c421414,0x464d315c421416,0x444d5118421418,0x544d511b42141a,0x444d511c42141c,
    0x444d511e42141e,0x5886c8cd342420,0x684a2a1c341422,0x5c86cac8342424,0x6a4a2a5a341426,0x7a4b8a56381428,
    0x7a4b8a5e38142a,0x7a4b8a5538142c,0x784b8a1e38142e,0x644d1118521430,0x644d3118521432,0x664d115e521434,
    0x664d315e521436,0x644d5118521438,0x644d511a52143a,0x644d511d52143c,0x664d515a52143e,0x1886d8c9162440,
    0x384a3a18251442,0x1c86dacd162444,0x3a4a3a5c251446,0x3a4b9a57291448,0x384b9a1c29144a,0x284b9a1629144c,
    0x284b9a1f29144e,0x444d131a431450,0x544d331a431452,0x464d1358431454,0x564d3358431456,0x544d5319431458,
    0x564d535e43145a,0x464d535843145c,0x464d535b43145e,0x644d131d531460,0x744d331d531462,0x664d1359531464,
    0x764d3359531466,0x764d535c531468,0x744d531a53146a,0x764d535953146c,0x764d535a53146e,0x5886d8ce362470,
    0x784a3a1f351472,0x5c86dacf362474,0x7a4a3a5d351476,0x684b9a14391478,0x6a4b9a5e39147a,0x684b9a1739147c,
    0x684b9a1e39147e,0x444d7118421480,0x444d9118421482,0x664d715a521484,0x664d915a521486,0x444db118421488,
    0x644db11a52148a,0x464db15842148c,0x744db31f53148e,0x444d7119421490,0x444d9119421492,0x464d735d431494,
    0x564d935d431496,0x544db119421498,0x744db11b52149a,0x544db31d43149c,0x644db31e53149e,0x644d71185214a0,
    0x644d91185214a2,0x664d735c5314a4,0x764d935c5314a6,0x644db1185214a8,0x464db35f4314aa,0x744db31c5314ac,
    0x444db31f4314ae,0x444d711b4214b0,0x444d911b4214b2,0x464d735e4314b4,0x564d935e4314b6,0x744db1195214b8,
    0x544db11b4214ba,0x644db31d5314bc,0x544db31e4314be,0x644d731a5314c0,0x744d931a5314c2,0x464d73584314c4,
    0x564d93584314c6,0x464db15c4214c8,0x744db31a5314ca,0x464db3584314cc,0x764db35a5314ce,0x444d711d4214d0,
    0x444d911d4214d2,0x664d715e5214d4,0x664d915e5214d6,0x564db15d4214d8,0x764db15e5214da,0x564db3594314dc,
    0x664db35b5314de,0x444d711e4214e0,0x444d911e4214e2,0x664d73595314e4,0x764d93595314e6,0x744db3195314e8,
    0x464db15e4214ea,0x764db3595314ec,0x464db35b4314ee,0x444d731a4314f0,0x544d931a4314f2,0x664d73585314f4,
    0x764d93585314f6,0x644db3185314f8,0x544db31a4314fa,0x664db3585314fc,0x564db35a4314fe,0x1886c8cf542600,
    0x284a2a1d641602,0x2a4a2a5a641604,0x1c86cac8542606,0x3a4b8a57a81608,0x284b8a1ca8160a,0x384b8a1fa8160c,
    0x3a4b8a55a8160e,0x444d1119621610,0x444d3119621612,0x464d315e621614,0x464d115e621616,0x544d5119621618,
    0x464d515e62161a,0x564d515b62161c,0x544d511d62161e,0x5886c8cb742620,0x684a2a19741622,0x6a4a2a5e741624,
    0x5c86cacc742626,0x684b8a14b81628,0x6a4b8a5fb8162a,0x684b8a1fb8162c,0x6a4b8a54b8162e,0x644d111b721630,
    0x644d311b721632,0x664d315c721634,0x664d115c721636,0x764d515c721638,0x744d511b72163a,0x764d515b72163c,
    0x744d511c72163e,0x644d131d631640,0x744d331d631642,0x764d335b631644,0x664d135b631646,0x744d5319631648,
    0x644d531b63164a,0x664d535b63164c,0x644d531d63164e,0x5886d8ce562650,0x784a3a1f651652,0x7a4a3a59651654,
    0x5c86dacb562656,0x6a4b9a57a91658,0x7a4b9a5fa9165a,0x784b9a1fa9165c,0x7a4b9a55a9165e,0x1886d8ca762660,
    0x384a3a1b751662,0x3a4a3a58751664,0x1c86dac9762666,0x3a4b9a57b91668,0x384b9a1cb9166a,0x2a4b9a5db9166c,
    0x2a4b9a54b9166e,0x444d131f731670,0x544d331f731672,0x564d335a731674,0x464d135a731676,0x544d5319731678,
    0x564d535e73167a,0x444d531f73167c,0x444d531c73167e,0x444d731c731680,0x544d931c731682,0x664d915a721684,
    0x664d715a721686,0x464db35c731688,0x644db11a72168a,0x664db15a72168c,0x444db31c73168e,0x644d711b721690,
    0x644d911b721692,0x664d915b721694,0x664d715b721696,0x544db119621698,0x744db11b72169a,0x764db15b72169c,
    0x544db31d73169e,0x444d731f7316a0,0x544d931f7316a2,0x664d91587216a4,0x664d71587216a6,0x644db1187216a8,
    0x464db35f7316aa,0x444db31f7316ac,0x744db31c6316ae,0x644d731d6316b0,0x744d931d6316b2,0x464d915b6216b4,
    0x464d715b6216b6,0x664db35d6316b8,0x544db11b6216ba,0x564db15b6216bc,0x644db31d6316be,0x644d73196316c0,
    0x744d93196316c2,0x464d915e6216c4,0x464d715e6216c6,0x744db3196316c8,0x464db15e6216ca,0x444db11e6216cc,
    0x644db11d7216ce,0x644d711c7216d0,0x644d911c7216d2,0x664d915c7216d4,0x664d715c7216d6,0x764db15c7216d8,
    0x564db15f6216da,0x564db35a7316dc,0x744db11c7216de,0x444d711c6216e0,0x444d911c6216e2,0x764d935a6316e4,
    0x664d735a6316e6,0x464db15c6216e8,0x664db15f7216ea,0x764db35a6316ec,0x464db3587316ee,0x444d711d6216f0,
    0x444d911d6216f2,0x764d935b6316f4,0x664d735b6316f6,0x564db15d6216f8,0x764db15e7216fa,0x664db35b6316fc,
    0x544db11d6216fe,0x1886c8c1c42800,0x284a2a12e41802,0x2a4b8a52681804,0x284b8a12c81806,0x1c86cac1842808,
    0x2a4a2a52a4180a,0x2a4b8a5248180c,0x3a4b8a52d8180e,0x444d1114c21810,0x444d3114c21812,0x444d5114821814,
    0x464d5154e21816,0x464d1154e21818,0x464d3154e2181a,0x444d5114c2181c,0x544d5114f2181e,0x5886c8c3942820,
    0x684a2a13841822,0x6a4b8a53781824,0x7a4b8a53e81826,0x5c86cac3b42828,0x6a4a2a5394182a,0x7a4b8a5358182c,
    0x684b8a13f8182e,0x644d1115a21830,0x644d3115a21832,0x744d5115921834,0x644d5115a21836,0x664d1155b21838,
    0x664d3155b2183a,0x644d5115d2183c,0x764d5155b2183e,0x644d7115a21840,0x644d9115a21842,0x444db114821844,
    0x644db115a21846,0x664d7155a21848,0x664d9155a2184a,0x444db314c3184c,0x664db155a2184e,0x644d7115b21850,
    0x644d9115b21852,0x564db354d31854,0x744db115b21856,0x664d7155b21858,0x664d9155b2185a,0x564db15492185c,
    0x764db155b2185e,0x644d7315c31860,0x744d9315c31862,0x764db355c31864,0x464db354f31866,0x464d7354f31868,
    0x564d9354f3186a,0x744db315c3186c,0x444db314f3186e,0x644d7115921870,0x644d9115921872,0x744db115921874,
    0x544db114b21876,0x664d7355d31878,0x764d9355d3187a,0x644db315d3187c,0x544db314e3187e,0x1886d8c1d62880,
    0x384a3a12c51882,0x2a4b9a52691884,0x284b9a12d91886,0x1c86dac1b62888,0x3a4a3a5295188a,0x284b9a1269188c,
    0x284b9a12f9188e,0x444d1314831890,0x544d3314831892,0x444d5314831894,0x464d5354f31896,0x464d1354b31898,
    0x564d3354b3189a,0x464d535483189c,0x464d5354b3189e,0x644d1315c318a0,0x744d3315c318a2,0x664d5355d318a4,
    0x664d5355e318a6,0x664d1355b318a8,0x764d3355b318aa,0x744d5315c318ac,0x664d5355b318ae,0x5886d8c3c628b0,
    0x784a3a13e518b2,0x784b9a135918b4,0x784b9a13c918b6,0x5c86dac3b628b8,0x7a4a3a539518ba,0x6a4b9a534918bc,
    0x784b9a13f918be,0x444d7114c218c0,0x444d9114c218c2,0x444db3148318c4,0x744db315a318c6,0x664d7355a318c8,
    0x764d9355a318ca,0x444db114c218cc,0x764db355a318ce,0x444d73149318d0,0x544d93149318d2,0x544db3149318d4,
    0x644db315b318d6,0x664d7355b318d8,0x764d9355b318da,0x564db3549318dc,0x664db355b318de,0x644d7115d218e0,
    0x644d9115d218e2,0x664db155d218e4,0x464db154e218e6,0x464d7354b318e8,0x564d9354b318ea,0x644db115d218ec,
    0x464db354b318ee,0x444d7314a318f0,0x544d9314a318f2,0x764db155c218f4,0x544db314a318f6,0x464d7354a318f8,
    0x564d9354a318fa,0x744db115c218fc,0x564db354a318fe,0x1886c8c5e42a00,0x284a2a16f41a02,0x284b8a1a481a04,
    0x284b8a1ac81a06,0x2a4a2a56e41a08,0x1c86cac5c42a0a,0x2a4b8a5ac81a0c,0x3a4b8a5a581a0e,0x444d1116d21a10,
    0x444d3116d21a12,0x464d5156c21a14,0x464d5156e21a16,0x464d3156c21a18,0x464d1156c21a1a,0x444d5116e21a1c,
    0x544d5116d21a1e,0x5886c8c7842a20,0x684a2a17a41a22,0x784b8a1b581a24,0x6a4b8a5bf81a26,0x6a4a2a57f41a28,
    0x5c86cac7e42a2a,0x6a4b8a5bc81a2c,0x684b8a1b781a2e,0x644d1117e21a30,0x644d3117e21a32,0x664d5157d21a34,
    0x744d5117b21a36,0x664d3157d21a38,0x664d1157d21a3a,0x744d5117e21a3c,0x764d5157921a3e,0x644d7316f31a40,
    0x744d9316f31a42,0x464db357c31a44,0x764db356f31a46,0x564d9357c31a48,0x464d7357c31a4a,0x744db316f31a4c,
    0x464db156821a4e,0x644d7316e31a50,0x744d9316e31a52,0x544db116921a54,0x744db117b21a56,0x564d9357d31a58,
    0x464d7357d31a5a,0x644db316e31a5c,0x544db317d31a5e,0x644d7316c31a60,0x744d9316c31a62,0x644db117821a64,
    0x464db357f31a66,0x564d9357f31a68,0x464d7357f31a6a,0x444db317f31a6c,0x744db316c31a6e,0x444d7317e31a70,
    0x544d9317e31a72,0x744db117921a74,0x544db116b21a76,0x664d9157921a78,0x664d7157921a7a,0x544db317e31a7c,
    0x764db157921a7e,0x644d1316c31a80,0x744d3316c31a82,0x644d5316831a84,0x664d5356e31a86,0x764d3356931a88,
    0x664d1356931a8a,0x764d5356a31a8c,0x744d5316c31a8e,0x5886d8c5c62a90,0x784a3a16e51a92,0x7a4b9a5a691a94,
    0x784b9a1ac91a96,0x7a4a3a56d51a98,0x5c86dac5f62a9a,0x684b9a1ae91a9c,0x6a4b9a5a491a9e,0x1886d8c7d62aa0,
    0x384a3a17c51aa2,0x2a4b9a5b691aa4,0x284b9a1bd91aa6,0x3a4a3a57b51aa8,0x1c86dac7a62aaa,0x3a4b9a5bc91aac,
    0x3a4b9a5b591aae,0x444d1317831ab0,0x544d3317831ab2,0x444d5317831ab4,0x464d5357f31ab6,0x564d3357f31ab8,
    0x464d1357f31aba,0x544d5317e31abc,0x544d5317d31abe,0x444d7116e21ac0,0x444d9116e21ac2,0x664db157d21ac4,
    0x464db156e21ac6,0x464d9156e21ac8,0x464d7156e21aca,0x444db116e21acc,0x764db356931ace,0x444d7317a31ad0,
    0x544d9317a31ad2,0x644db316831ad4,0x544db317a31ad6,0x764d9356831ad8,0x664d7356831ada,0x544db116f21adc,
    0x664db356831ade,0x444d7317831ae0,0x544d9317831ae2,0x464db156c21ae4,0x664db157f21ae6,0x464d9156c21ae8,
    0x464d7156c21aea,0x764db356a31aec,0x464db357831aee,0x444d7116d21af0,0x444d9116d21af2,0x564db156d21af4,
    0x764db157e21af6,0x664d9157e21af8,0x664d7157e21afa,0x744db117e21afc,0x544db116d21afe,0x1886c8cfe42c00,
    0x284a2a1df41c02,0x384b8a17581c04,0x2a4b8a5ce81c06,0x284b8a14681c08,0x284b8a1ce81c0a,0x1c86caccd42c0c,
    0x2a4a2a5ec41c0e,0x444d1119d21c10,0x444d3119d21c12,0x564d5159d21c14,0x444d511ea21c16,0x464d515c821c18,
    0x464d515ea21c1a,0x464d115c821c1c,0x464d315c821c1e,0x5886c8c8b42c20,0x684a2a1a941c22,0x784b8a16581c24,
    0x6a4b8a5cf81c26,0x784b8a15681c28,0x784b8a1de81c2a,0x5c86caca942c2c,0x6a4a2a5b841c2e,0x644d111eb21c30,
    0x644d311eb21c32,0x664d5158d21c34,0x744d511eb21c36,0x664d515d821c38,0x664d515fa21c3a,0x664d115fa21c3c,
    0x664d315fa21c3e,0x644d711fa21c40,0x644d911fa21c42,0x444db11c821c44,0x644db11fa21c46,0x464db15c821c48,
    0x664db15fa21c4a,0x664d715fa21c4c,0x664d915fa21c4e,0x644d711eb21c50,0x644d911eb21c52,0x564db359d31c54,
    0x744db11eb21c56,0x564db15d921c58,0x764db15eb21c5a,0x464d715d921c5c,0x464d915d921c5e,0x444d731bf31c60,
    0x544d931bf31c62,0x764db359c31c64,0x444db11ea21c66,0x664db15d821c68,0x444db31bf31c6a,0x664d7359c31c6c,
    0x764d9359c31c6e,0x644d7318d31c70,0x744d9318d31c72,0x744db11c921c74,0x564db35ae31c76,0x644db318d31c78,
    0x564db15fb21c7a,0x464d735ae31c7c,0x564d935ae31c7e,0x644d711af21c80,0x644d911af21c82,0x444db31c831c84,
    0x744db31fa31c86,0x464db35c831c88,0x644db11af21c8a,0x664d735fa31c8c,0x764d935fa31c8e,0x644d731eb31c90,
    0x744d931eb31c92,0x544db31d931c94,0x644db31eb31c96,0x564db35d931c98,0x744db11be21c9a,0x464d735d931c9c,
    0x564d935d931c9e,0x644d731c931ca0,0x744d931c931ca2,0x744db31c931ca4,0x464db15ae21ca6,0x644db118d21ca8,
    0x464db35fb31caa,0x464d735fb31cac,0x564d935fb31cae,0x444d731ea31cb0,0x544d931ea31cb2,0x764db159c21cb4,
    0x544db31ea31cb6,0x664db35d831cb8,0x564db35ea31cba,0x464d735ea31cbc,0x564d935ea31cbe,0x1886d8c8962cc0,
    0x384a3a1a851cc2,0x2a4b9a54691cc4,0x3a4b9a5ce91cc6,0x384b9a15791cc8,0x2a4b9a5fd91cca,0x1c86dac9862ccc,
    0x3a4a3a58a51cce,0x444d131ea31cd0,0x544d331ea31cd2,0x444d531c831cd4,0x544d531ea31cd6,0x564d535d931cd8,
    0x444d531bf31cda,0x464d135ae31cdc,0x564d335ae31cde,0x644d131c931ce0,0x744d331c931ce2,0x744d531c931ce4,
    0x644d531eb31ce6,0x644d5318d31ce8,0x764d535fa31cea,0x664d1359c31cec,0x764d3359c31cee,0x5886d8ccf62cf0,
    0x784a3a1ed51cf2,0x6a4b9a54791cf4,0x7a4b9a5cf91cf6,0x7a4b9a56591cf8,0x684b9a1de91cfa,0x5c86dacfc62cfc,
    0x7a4a3a5de51cfe,0x1886c8cfa42e00,0x284a2a1db41e02,0x384b8a1f581e04,0x384b8a17d81e06,0x3a4b8a57d81e08,
    0x384b8a1d781e0a,0x2a4a2a5bd41e0c,0x1c86cacaf42e0e,0x444d1119f21e10,0x444d3119f21e12,0x564d515bd21e14,
    0x564d5159f21e16,0x544d5119f21e18,0x564d515f921e1a,0x464d315f921e1c,0x464d115f921e1e,0x5886c8ce942e20,
    0x684a2a1f841e22,0x784b8a1e581e24,0x7a4b8a55e81e26,0x6a4b8a57c81e28,0x6a4b8a5f481e2a,0x6a4a2a58f41e2c,
    0x5c86cac9e42e2e,0x644d111da21e30,0x644d311da21e32,0x664d515ad21e34,0x644d511da21e36,0x744d5119e21e38,
    0x744d511bc21e3a,0x664d315ad21e3c,0x664d115ad21e3e,0x644d711da21e40,0x644d911da21e42,0x444db11e821e44,
    0x644db11da21e46,0x664db15da21e48,0x464db15e821e4a,0x464d915e821e4c,0x464d715e821e4e,0x444d711f921e50,
    0x444d911f921e52,0x564db35ad31e54,0x664db358e31e56,0x644db318e31e58,0x564db15f921e5a,0x464d915f921e5c,
    0x464d715f921e5e,0x444d7318f31e60,0x544d9318f31e62,0x764db35ac31e64,0x464db358f31e66,0x444db318f31e68,
    0x744db31ac31e6a,0x764d935ac31e6c,0x664d735ac31e6e,0x644d731bd31e70,0x744d931bd31e72,0x664db35bd31e74,
    0x564db359e31e76,0x564db15db21e78,0x644db31bd31e7a,0x564d9359e31e7c,0x464d7359e31e7e,0x444d7118e21e80,
    0x444d9118e21e82,0x664db15ad21e84,0x464db158e21e86,0x444db118e21e88,0x764db35f931e8a,0x664d915ad21e8c,
    0x664d715ad21e8e,0x444d7119f21e90,0x444d9119f21e92,0x644db31e831e94,0x564db159f21e96,0x544db119f21e98,
    0x744db11bc21e9a,0x564d935da31e9c,0x464d735da31e9e,0x444d711ac21ea0,0x444d911ac21ea2,0x444db31f831ea4,
    0x664db158f21ea6,0x764db35ca31ea8,0x444db11ac21eaa,0x664d9158f21eac,0x664d7158f21eae,0x444d711bd21eb0,
    0x444d911bd21eb2,0x564db15bd21eb4,0x764db159e21eb6,0x744db119e21eb8,0x544db11bd21eba,0x464d915bd21ebc,
    0x464d715bd21ebe,0x644d131e831ec0,0x744d331e831ec2,0x764d535ac31ec4,0x664d5358e31ec6,0x664d535db31ec8,
    0x744d531ac31eca,0x764d335ac31ecc,0x664d135ac31ece,0x5886d8c8d62ed0,0x784a3a1ac51ed2,0x684b9a1e491ed4,
    0x784b9a16c91ed6,0x784b9a15f91ed8,0x6a4b9a5e491eda,0x7a4a3a58e51edc,0x5c86dac9c62ede,0x1886d8cda62ee0,
    0x384a3a1cb51ee2,0x384b9a1e591ee4,0x384b9a17c91ee6,0x2a4b9a56d91ee8,0x3a4b9a5e591eea,0x3a4a3a5f851eec,
    0x1c86dace962eee,0x444d1318f31ef0,0x544d3318f31ef2,0x564d535ad31ef4,0x564d5359e31ef6,0x444d5318f31ef8,
    0x544d531ad31efa,0x564d335da31efc,0x464d135da31efe]

theorem row9_5 : row9 packed9 1 288 matches9_5 = true := by decide +kernel

def matches9_6 : List ℕ :=
  [0x28415118421002,0x2c41931d251004,0x2c41933f751006,0x3c41b353b51008,0x3e41b157a4100a,0x3c41b319a5100c,
    0x3e41b35ca5100e,0x28429118421010,0x2843d118421012,0x3e43f119351014,0x2e43f13a651016,0x28441333d51018,
    0x2a441177c4101a,0x2844137fc5101c,0x2a44133ac5101e,0x4c44aa1a241020,0x4c44aa38641022,0x5e42ca18521024,
    0x5c444a7d521026,0x5e44ea59a41028,0x4c44ea1ca4102a,0x5e44ea12b4102c,0x5c44ea56b4102e,0x4e44ba1f351030,
    0x5e44ba7f751032,0x4c42da1b431034,0x5e445a3e431036,0x5e44fa19b51038,0x5c44fa5cb5103a,0x5c44fa73e5103c,
    0x5c44fa16a5103e,0x2c45d11e261040,0x2c47d138261042,0x2e45f17d261044,0x2c48111e261046,0x3a487355291048,
    0x2848731d29104a,0x3a48715728104c,0x3848711f28104e,0x2e45d11b361050,0x2e47d13d361052,0x3c45f178361054,
    0x3e48111b361056,0x3a487115381058,0x3848715d38105a,0x3a48731639105c,0x3848735f39105e,0x2e45f15f461060,
    0x2c48113c461062,0x2c47d11a461064,0x2c45d13c461066,0x3a487377b91068,0x3848733eb9106a,0x3848713da8106c,
    0x3a487175a8106e,0x2c45f31f471070,0x3e48133c471072,0x2e47d35a471074,0x3e45d33c471076,0x38487177b81078,
    0x3848717fb8107a,0x2848737ca9107c,0x2a487335a9107e,0x2a461112941080,0x28483152941082,0x3c4853525b1084,
    0x2c487332db1086,0x2a461332c51088,0x38483372c5108a,0x3c4871527a108c,0x3c485172fa108e,0x2a461113941090,
    0x28483153941092,0x3c4853535b1094,0x2c487333db1096,0x3a461173c41098,0x38483133c4109a,0x2c4873537b109c,
    0x3c485333fb109e,0x284613178510a0,0x3a4833578510a2,0x2e4851584a10a4,0x2e487178ca10a6,0x3a483337c510a8,
    0x28461377c510aa,0x3e485138fa10ac,0x3e4871187a10ae,0x284611579410b0,0x2a4831179410b2,0x3e4853185b10b4,
    0x2e487378db10b6,0x28483376c510b8,0x3a461336c510ba,0x2c485179fa10bc,0x2c4871597a10be,0x2a46115a8410c0,
    0x2848311a8410c2,0x2c4853164b10c4,0x3c48737ecb10c6,0x2e4873546b10c8,0x3e48533ceb10ca,0x2846117fd410cc,
    0x2a48313fd410ce,0x2a46131a9510d0,0x3848335a9510d2,0x3c4851565a10d4,0x3c48717eda10d6,0x3e4871556a10d8,
    0x3e48517dea10da,0x3846133ed510dc,0x2a48337ed510de,0x2846111e8410e0,0x2a48315e8410e2,0x2e48535d4b10e4,
    0x3e487335cb10e6,0x3c485377eb10e8,0x2c48731f6b10ea,0x2848317bd410ec,0x2a46113bd410ee,0x2846135f9510f0,
    0x3a48331f9510f2,0x3e48511c5a10f4,0x3e487134da10f6,0x3e485177ea10f8,0x3e48715f6a10fa,0x2a48337bd510fc,
    0x3846133bd510fe,0x1a85c9ed512200,0x1a85cbea712202,0x3e48ab18521204,0x2e48ab5c421206,0x2e48cb14d21208,
    0x2c48cb36e2120a,0x2e48cb3bf2120c,0x2c48cb1ac2120e,0x4c48b91b431210,0x4e48b958431212,0x6e85dbae732214,
    0x6a85d9ad732216,0x4c48d939f31218,0x4e48d979f3121a,0x5e48d936e3121c,0x4c48d917c3121e,0x2c465918421220,
    0x2c46595d521222,0x5e464b1b531224,0x5c464b58531226,0x3e497957c21228,0x4c496b7be3122a,0x3e49797be2122c,
    0x3c497958d2122e,0x3a4c997f731230,0x3a4c9939631232,0x784c8b3d621234,0x7a4c8b7f621236,0x444dd118421238,
    0x764dd33c63123a,0x544dd13c62123c,0x464dd11f52123e,0x444df118421240,0x464df15b421242,0x764df31b531244,
    0x744df358531246,0x444e1118421248,0x444e111a42124a,0x444e111c42124c,0x764e131b53124e,0x464df11f521250,
    0x444df15d521252,0x644df31c431254,0x664df35f431256,0x644e131c431258,0x664e135c43125a,0x764e135a43125c,
    0x464e111f52125e,0x764df33c631260,0x744df37c631262,0x464df17e621264,0x444df13c621266,0x444e113c621268,
    0x444e113e62126a,0x644e137c63126c,0x664e133c63126e,0x744df338731270,0x764df37b731272,0x544df178721274,
    0x564df13a721276,0x764e137b731278,0x644e133a73127a,0x564e113a72127c,0x464e113972127e,0x444e3118421280,
    0x464e3158421282,0x644e3319431284,0x744e3359531286,0x444e3138621288,0x444e317872128a,0x744e337963128c,
    0x644e333973128e,0x444e3119421290,0x444e3159521292,0x644e3318431294,0x744e3358531296,0x564e3139721298,
    0x544e317972129a,0x764e337873129c,0x744e333873129e,0x444e311a4212a0,0x464e315a4212a2,0x764e331a5312a4,
    0x664e335a4312a6,0x464e317a6212a8,0x464e313a7212aa,0x644e333a7312ac,0x664e337a7312ae,0x464e311b5212b0,
    0x464e315b4212b2,0x764e331b5312b4,0x664e335b4312b6,0x544e317b7212b8,0x564e313b7212ba,0x664e333b6312bc,
    0x764e337b7312be,0x444e311c4212c0,0x444e315d5212c2,0x644e331d4312c4,0x744e335c5312c6,0x664e337e7312c8,
    0x764e333f6312ca,0x444e313e6212cc,0x464e317e6212ce,0x444e311d4212d0,0x444e315c5212d2,0x644e331c4312d4,
    0x744e335d5312d6,0x764e337f7312d8,0x664e333e6312da,0x564e313e7212dc,0x544e317e7212de,0x464e311f5212e0,
    0x444e315f5212e2,0x764e331f5312e4,0x664e335e4312e6,0x764e333c6312e8,0x744e337c6312ea,0x464e317c6212ec,
    0x444e313c6212ee,0x464e311e5212f0,0x464e315f4212f2,0x764e331e5312f4,0x664e335f4312f6,0x744e333c7312f8,
    0x644e337d6312fa,0x564e317d6212fc,0x564e313c7212fe,0x188708cd142400,0x284a4a1c241402,0x1c870acb142404,
    0x2a4a4a59241406,0x2a4baa56281408,0x2a4baa5e28140a,0x284baa1628140c,0x384baa1f28140e,0x284d2a1a241410,
    0x444e5118421412,0x2a4d2a5f241414,0x464e515b421416,0x444e7118421418,0x444e711a42141a,0x464e715842141c,
    0x564e715b42141e,0x78870ace342420,0x784a4a5f341422,0x7c8708ca342424,0x7a4a4a1b341426,0x7a4baa17381428,
    0x684baa5d38142a,0x6a4baa1538142c,0x784baa5f38142e,0x784d2a59341430,0x744e515d521432,0x7a4d2a1d341434,
    0x764e511f521436,0x644e7159521438,0x764e711f52143a,0x744e715d52143c,0x664e711b52143e,0x188718cc162440,
    0x384a5a1e251442,0x1c871aca162444,0x3a4a5a5b251446,0x2a4bba56291448,0x284bba1d29144a,0x2a4bba5429144c,
    0x384bba1e29144e,0x284d3a18251450,0x544e531c431452,0x2a4d3a5d251454,0x564e535f431456,0x444e7318431458,
    0x464e735f43145a,0x444e731c43145c,0x564e735a43145e,0x784d3a5a351460,0x644e5358531462,0x7a4d3a1f351464,
    0x664e531b531466,0x744e7358531468,0x664e731f53146a,0x644e735c53146c,0x764e731b53146e,0x78871acd362470,
    0x684a5a5c351472,0x7c8718cb362474,0x6a4a5a19351476,0x6a4bba16391478,0x784bba5d39147a,0x7a4bba1439147c,
    0x684bba5f39147e,0x444e9118421480,0x444eb118421482,0x464e9158421484,0x464eb158421486,0x444ed118421488,
    0x664ed31f53148a,0x444ed31c43148c,0x764ed11a52148e,0x444e9119421490,0x444eb119421492,0x764e931e531494,
    0x664eb31e531496,0x544ed119421498,0x764ed31e53149a,0x544ed31d43149c,0x664ed11b52149e,0x444e911a4214a0,
    0x444eb11a4214a2,0x464e935f4314a4,0x564eb35f4314a6,0x744ed1585214a8,0x464ed35f4314aa,0x644ed35c5314ac,
    0x464ed15a4214ae,0x744e935d5314b0,0x644eb35d5314b2,0x464e915b4214b4,0x464eb15b4214b6,0x644ed1595214b8,
    0x564ed35e4314ba,0x744ed35d5314bc,0x564ed15b4214be,0x444e93184314c0,0x544eb3184314c2,0x764e911f5214c4,
    0x764eb11f5214c6,0x444ed3184314c8,0x764ed11f5214ca,0x444ed11c4214cc,0x664ed31a5314ce,0x444e93194314d0,
    0x544eb3194314d2,0x764e931b5314d4,0x664eb31b5314d6,0x544ed3194314d8,0x664ed11e5214da,0x544ed11d4214dc,
    0x764ed31b5314de,0x744e915d5214e0,0x744eb15d5214e2,0x764e911d5214e4,0x764eb11d5214e6,0x644ed3595314e8,
    0x464ed15e4214ea,0x744ed15d5214ec,0x444ed11e4214ee,0x744e93585314f0,0x644eb3585314f2,0x464e935a4314f4,
    0x564eb35a4314f6,0x744ed3585314f8,0x564ed15f4214fa,0x644ed15c5214fc,0x564ed35a4314fe,0x188709cc542600,
    0x284a4a3e641602,0x2a4a4a7a641604,0x1c870bc8542606,0x384baa35a81608,0x284baa3ca8160a,0x2a4baa7ca8160c,
    0x2a4baa74a8160e,0x384d2a38641610,0x544e513c621612,0x564e517e621614,0x3a4d2a7c641616,0x464e717d621618,
    0x564e717e62161a,0x544e713e62161c,0x544e713c62161e,0x784a4a7c741620,0x78870bcd742622,0x7c8709c9742624,
    0x7a4a4a38741626,0x7a4baa3fb81628,0x6a4baa36b8162a,0x784baa77b8162c,0x684baa7eb8162e,0x644e5178721630,
    0x684d2a7a741632,0x6a4d2a3e741634,0x664e513a721636,0x744e717b721638,0x644e717872163a,0x764e713972163c,
    0x664e713a72163e,0x664e533c631640,0x7a4d3a38651642,0x784d3a78651644,0x644e537c631646,0x744e737e631648,
    0x644e737c63164a,0x664e733c63164c,0x664e733f63164e,0x7a4a5a3e651650,0x5c8719cc562652,0x58871bcc562654,
    0x784a5a7e651656,0x7a4bba3ca91658,0x6a4bba34a9165a,0x684bba74a9165c,0x684bba7da9165e,0x1c871bcb762660,
    0x3a4a5a79751662,0x384a5a3c751664,0x188719cd762666,0x284bba36b91668,0x284bba3fb9166a,0x3a4bba7eb9166c,
    0x2a4bba76b9166e,0x3a4d3a7f751670,0x464e537b731672,0x444e5338731674,0x384d3a3a751676,0x564e7378731678,
    0x564e737b73167a,0x444e733a73167c,0x544e733873167e,0x444ed138621680,0x664ed33f631682,0x764ed13a721684,
    0x444ed33c731686,0x444e933c731688,0x544eb33c73168a,0x764eb13a72168c,0x764e913a72168e,0x444ed139621690,
    0x664ed33e631692,0x764ed13b721694,0x444ed33d731696,0x644e917b721698,0x644eb17b72169a,0x764eb33e63169c,
    0x664e933e63169e,0x464ed37f7316a0,0x664ed33c6316a2,0x644ed37c6316a4,0x464ed17a6216a6,0x744eb1787216a8,
    0x744e91787216aa,0x764e933c6316ac,0x664eb33c6316ae,0x464ed37e7316b0,0x744ed1797216b2,0x644ed37d6316b4,
    0x464ed17b6216b6,0x744eb37d6316b8,0x644e937d6316ba,0x664e91397216bc,0x664eb1397216be,0x464ed37b7316c0,
    0x744ed17d7216c2,0x644ed3796316c4,0x464ed17e6216c6,0x464eb17e6216c8,0x464e917e6216ca,0x444e913e6216cc,
    0x444eb13e6216ce,0x464ed37a7316d0,0x744ed17c7216d2,0x764ed13c7216d4,0x444ed33a7316d6,0x664eb13c7216d8,
    0x664e913c7216da,0x544e933a7316dc,0x444eb33a7316de,0x444ed13c6216e0,0x664ed33a6316e2,0x764ed13f7216e4,
    0x444ed3387316e6,0x464e93787316e8,0x564eb3787316ea,0x444eb13c6216ec,0x444e913c6216ee,0x444ed13d6216f0,
    0x744ed17e7216f2,0x764ed13e7216f4,0x464ed17d6216f6,0x564e917d6216f8,0x564eb17d6216fa,0x644eb17e7216fc,
    0x644e917e7216fe,0x28472a32c41800,0x2a4a6a32d41802,0x284bca12481804,0x284bca32c81806,0x28472a52941808,
    0x2a4a6a5284180a,0x2a4bca5248180c,0x384bca72d8180e,0x2a4d4a12941810,0x444ef118421812,0x444f1118421814,
    0x544f1138621816,0x3a4d4a72c41818,0x544ef17872181a,0x464f115842181c,0x444f117872181e,0x684bca13481820,
    0x6a4bca33d81822,0x68472a33c41824,0x7a4a6a33d41826,0x684bca53581828,0x684bca73d8182a,0x78472a5394182c,
    0x6a4a6a5384182e,0x644f1119421830,0x764f1139721832,0x7a4d4a13941834,0x644ef119421836,0x644f1159521838,
    0x744f117972183a,0x7a4d4a73c4183c,0x644ef17972183e,0x444f3118421840,0x644f3139621842,0x444f5118421844,
    0x444f7118421846,0x464f3158421848,0x664f317962184a,0x464f515842184c,0x464f715842184e,0x464f3118521850,
    0x664f3139721852,0x764f5139721854,0x764f7139721856,0x444f3158521858,0x644f317972185a,0x744f517972185c,
    0x744f717972185e,0x644f5119421860,0x644f7119421862,0x644f3119421864,0x444f3138621866,0x464f5178621868,
    0x464f717862186a,0x664f315942186c,0x464f317862186e,0x464f5138721870,0x464f7138721872,0x764f3119521874,
    0x564f3138721876,0x444f5178721878,0x444f717872187a,0x744f315952187c,0x544f317872187e,0x2a473a12951880,
    0x384a7a12851882,0x284bda12491884,0x2a4bda72d91886,0x28473a32d51888,0x3a4a7a32c5188a,0x384bda5259188c,
    0x284bda32d9188e,0x384d5a72c51890,0x464ef378731892,0x444f1318431894,0x564f1378731896,0x2a4d5a52851898,
    0x544ef35853189a,0x544f135853189c,0x544f133873189e,0x644f13194318a0,0x644f13796318a2,0x6a4d5a73d518a4,
    0x644ef3796318a6,0x644f13595318a8,0x644f13397318aa,0x6a4d5a538518ac,0x644ef3595318ae,0x684bda134918b0,
    0x784bda73c918b2,0x68473a138518b4,0x6a4a7a139518b6,0x684bda535918b8,0x784bda33d918ba,0x78473a33d518bc,
    0x7a4a7a33c518be,0x444f33184318c0,0x744f33796318c2,0x444f53184318c4,0x544f73184318c6,0x464f33584318c8,
    0x764f33396318ca,0x464f53584318cc,0x564f73584318ce,0x464f33185318d0,0x764f33797318d2,0x764f53797318d4,
    0x664f73797318d6,0x444f33585318d8,0x744f33397318da,0x544f53585318dc,0x444f73585318de,0x464f53787318e0,
    0x564f73787318e2,0x764f33195318e4,0x464f33787318e6,0x444f53387318e8,0x544f73387318ea,0x744f33595318ec,
    0x444f33387318ee,0x644f53194318f0,0x744f73194318f2,0x644f33194318f4,0x544f33786318f6,0x664f53594318f8,
    0x764f73594318fa,0x664f33594318fc,0x564f33386318fe,0x2a472a16941a00,0x284a6a16841a02,0x284bca1a481a04,
    0x3a4bca3ad81a06,0x284a6a76d41a08,0x2a472a76c41a0a,0x2a4bca7ac81a0c,0x2a4bca5a481a0e,0x384d4a36c41a10,
    0x564ef13a721a12,0x444f111a421a14,0x464f113a721a16,0x464ef15a421a18,0x284d4a56941a1a,0x564f117a621a1c,
    0x464f115a421a1e,0x6a4bca1b581a20,0x6a4bca3bd81a22,0x7a472a17941a24,0x684a6a17841a26,0x684bca7bd81a28,
    0x6a4bca5b481a2a,0x784a6a77d41a2c,0x6a472a77c41a2e,0x664f111b521a30,0x764f113b721a32,0x784d4a37c41a34,
    0x664ef13b721a36,0x744f117b721a38,0x664f115b421a3a,0x664ef15b421a3c,0x784d4a57941a3e,0x444f311a421a40,
    0x644f313b621a42,0x444f511a421a44,0x444f711a421a46,0x664f317b621a48,0x464f315a421a4a,0x464f715a421a4c,
    0x464f515a421a4e,0x464f311a521a50,0x664f313b721a52,0x764f513b721a54,0x764f713b721a56,0x644f317b721a58,
    0x444f315a521a5a,0x744f717b721a5c,0x744f517b721a5e,0x444f513a621a60,0x444f713a621a62,0x644f311b421a64,
    0x444f313a621a66,0x664f715b421a68,0x664f515b421a6a,0x464f317a621a6c,0x664f315b421a6e,0x464f513a721a70,
    0x464f713a721a72,0x764f311b521a74,0x564f313a721a76,0x444f717a721a78,0x444f517a721a7a,0x544f317a721a7c,
    0x744f315b521a7e,0x664f131a531a80,0x664f137a731a82,0x684d5a16851a84,0x664ef31a531a86,0x644f133a731a88,
    0x664f135a431a8a,0x744ef33a731a8c,0x7a4d5a36c51a8e,0x6a4bda1a591a90,0x7a4bda7ad91a92,0x7a473a76d51a94,
    0x784a7a76c51a96,0x784bda3ad91a98,0x6a4bda5a491a9a,0x7a4a7a56851a9c,0x78473a56951a9e,0x2a473a77d51aa0,
    0x384a7a77c51aa2,0x3a4bda1b591aa4,0x2a4bda7bd91aa6,0x384a7a57951aa8,0x2a473a57851aaa,0x3a4bda3bc91aac,
    0x2a4bda5b491aae,0x284d5a17851ab0,0x564ef31b531ab2,0x564f131b531ab4,0x564f137b731ab6,0x464ef33b631ab8,
    0x384d5a37d51aba,0x464f133b631abc,0x464f135b431abe,0x464f537b731ac0,0x564f737b731ac2,0x764f331a531ac4,
    0x464f337b731ac6,0x544f733b731ac8,0x444f533b731aca,0x444f333b731acc,0x744f335a531ace,0x644f531a431ad0,
    0x744f731a431ad2,0x644f331a431ad4,0x544f337b631ad6,0x764f735a431ad8,0x664f535a431ada,0x564f333b631adc,
    0x664f335a431ade,0x444f331b431ae0,0x744f337a631ae2,0x444f531b431ae4,0x544f731b431ae6,0x764f333a631ae8,
    0x464f335b431aea,0x764f733a631aec,0x664f533a631aee,0x464f331b531af0,0x764f337a731af2,0x564f531b531af4,
    0x464f731b531af6,0x744f333a731af8,0x444f335b531afa,0x644f733a731afc,0x744f533a731afe,0x28472a1a841c00,
    0x2a4a6a1b941c02,0x284bca16481c04,0x284bca3ec81c06,0x384bca57581c08,0x2a4bca7ec81c0a,0x28472a7fd41c0c,
    0x2a4a6a7ec41c0e,0x3a4d4a3fd41c10,0x544ef13e621c12,0x444f111c421c14,0x544f113e621c16,0x544f115d521c18,
    0x564f117e621c1a,0x2a4d4a5a841c1c,0x444ef15d521c1e,0x684bca17481c20,0x6a4bca3ed81c22,0x7a472a1a941c24,
    0x684a6a1b841c26,0x78472a5a941c28,0x6a4a6a5b841c2a,0x684bca56581c2c,0x684bca7ed81c2e,0x644f111d421c30,
    0x764f113e721c32,0x784d4a3fc41c34,0x664ef13e721c36,0x7a4d4a7fc41c38,0x644ef17e721c3a,0x644f115c521c3c,
    0x744f117e721c3e,0x444f311c421c40,0x644f313f621c42,0x444f511c421c44,0x444f711c421c46,0x464f515c421c48,
    0x464f715c421c4a,0x464f315c421c4c,0x664f317f621c4e,0x464f311d521c50,0x664f313e721c52,0x564f511d521c54,
    0x564f711d521c56,0x544f515d521c58,0x544f715d521c5a,0x444f315d521c5c,0x644f317e721c5e,0x444f513e621c60,
    0x444f713e621c62,0x644f311d421c64,0x444f313e621c66,0x664f315d421c68,0x464f317e621c6a,0x464f517e621c6c,
    0x464f717e621c6e,0x464f513f721c70,0x464f713f721c72,0x764f311c521c74,0x564f313f721c76,0x744f315c521c78,
    0x544f317f721c7a,0x644f515c521c7c,0x644f715c521c7e,0x444f331c431c80,0x744f337f631c82,0x444f531c431c84,
    0x544f731c431c86,0x664f533f631c88,0x764f733f631c8a,0x464f335c431c8c,0x764f333f631c8e,0x464f331d531c90,
    0x764f337e731c92,0x764f537e731c94,0x664f737e731c96,0x544f535d531c98,0x444f735d531c9a,0x444f335d531c9c,
    0x744f333e731c9e,0x464f537f731ca0,0x564f737f731ca2,0x764f331c531ca4,0x464f337f731ca6,0x744f335c531ca8,
    0x444f333f731caa,0x644f535c531cac,0x744f735c531cae,0x644f531d431cb0,0x744f731d431cb2,0x644f331d431cb4,
    0x544f337e631cb6,0x664f335d431cb8,0x564f333e631cba,0x464f533e631cbc,0x564f733e631cbe,0x28473a7ec51cc0,
    0x3a4a7a7fd51cc2,0x284bda16491cc4,0x2a4bda7fd91cc6,0x384bda57591cc8,0x3a4bda3ec91cca,0x2a473a5a851ccc,
    0x384a7a5b951cce,0x2a4d5a1b951cd0,0x544ef31c431cd2,0x444f131c431cd4,0x564f137f731cd6,0x544f135d531cd8,
    0x464f133e631cda,0x384d5a3fd51cdc,0x464ef33e631cde,0x644f131d431ce0,0x664f137e731ce2,0x7a4d5a1a951ce4,
    0x744ef31d431ce6,0x684d5a3ed51ce8,0x664ef33f631cea,0x644f135c531cec,0x664f133f631cee,0x684bda17491cf0,
    0x7a4bda7ed91cf2,0x68473a7fc51cf4,0x6a4a7a7ed51cf6,0x6a473a5b851cf8,0x684a7a5a951cfa,0x684bda56591cfc,
    0x7a4bda3fc91cfe,0x2a472a3bd41e00,0x284a6a3ac41e02,0x3a4bca1f581e04,0x284bca36c81e06,0x2a4bca76c81e08,
    0x384bca5f581e0a,0x284a6a5f941e0c,0x2a472a5e841e0e,0x284d4a1e841e10,0x464ef11f521e12,0x564f111f521e14,
    0x544f113c621e16,0x564f117c621e18,0x544f115f521e1a,0x564ef17c621e1c,0x384d4a7bd41e1e,0x6a4bca1e581e20,
    0x6a4bca36d81e22,0x7a472a1e941e24,0x684a6a1f841e26,0x784a6a5e941e28,0x6a472a5f841e2a,0x6a4bca77c81e2c,
    0x6a4bca5f481e2e,0x664f111e521e30,0x764f113c721e32,0x784d4a3bc41e34,0x664ef13c721e36,0x764ef17d621e38,
    0x684d4a7ad41e3a,0x764f117d621e3c,0x664f115f421e3e,0x444f311e421e40,0x644f313d621e42,0x444f511e421e44,
    0x444f711e421e46,0x664f717d621e48,0x664f517d621e4a,0x664f317d621e4c,0x464f315e421e4e,0x464f311f521e50,
    0x664f313c721e52,0x564f511f521e54,0x564f711f521e56,0x544f715f521e58,0x544f515f521e5a,0x644f317c721e5c,
    0x444f315f521e5e,0x444f513c621e60,0x444f713c621e62,0x644f311f421e64,0x444f313c621e66,0x464f317c621e68,
    0x664f315f421e6a,0x664f715f421e6c,0x664f515f421e6e,0x664f511e521e70,0x664f711e521e72,0x764f311e521e74,
    0x564f313d721e76,0x544f317d721e78,0x744f315e521e7a,0x444f717d721e7c,0x444f517d721e7e,0x664f531f531e80,
    0x764f731f531e82,0x764f331f531e84,0x464f337c731e86,0x444f333c731e88,0x744f335f531e8a,0x544f733c731e8c,
    0x444f533c731e8e,0x444f537d631e90,0x544f737d631e92,0x644f331e431e94,0x544f337d631e96,0x564f333d631e98,
    0x664f335e431e9a,0x764f735e431e9c,0x664f535e431e9e,0x444f331f431ea0,0x744f337c631ea2,0x644f537c631ea4,
    0x744f737c631ea6,0x764f733c631ea8,0x664f533c631eaa,0x764f333c631eac,0x464f335f431eae,0x464f331e531eb0,
    0x764f337d731eb2,0x564f531e531eb4,0x464f731e531eb6,0x644f733d731eb8,0x744f533d731eba,0x744f333d731ebc,
    0x444f335e531ebe,0x664f131f531ec0,0x644f137c631ec2,0x6a4d5a7bd51ec4,0x644ef37c631ec6,0x664ef33c631ec8,
    0x684d5a3bd51eca,0x664f133c631ecc,0x664f135e431ece,0x6a4bda1f591ed0,0x784bda76c91ed2,0x68473a1e851ed4,
    0x6a4a7a1f951ed6,0x684a7a5f951ed8,0x6a473a5e851eda,0x7a4bda36c91edc,0x6a4bda5e491ede,0x28473a1f851ee0,
    0x3a4a7a1e951ee2,0x3a4bda1e591ee4,0x384bda77c91ee6,0x284bda36d91ee8,0x2a4bda5f491eea,0x384a7a3ad51eec,
    0x2a473a3bc51eee,0x3a4d5a7ad51ef0,0x444ef37d631ef2,0x564f131e531ef4,0x444f137d631ef6,0x544f133c731ef8,
    0x464f135f431efa,0x564ef35f431efc,0x284d5a5e951efe]

theorem row9_6 : row9 packed9 1 292 matches9_6 = true := by decide +kernel

def matches9_7 : List ℕ :=
  [0x1ac1935b513002,0x1ac18b3a153004,0x1ac1997f453006,0x18821111842008,0x18821315c4200a,0x3882111b84200c,
    0x3882131bc4200e,0x1a82d0a8521010,0x28447118421012,0x28451118241014,0x2845131c641016,0x28455312c41018,
    0x2845511684101a,0x3845531fc4101c,0x3845511f84101e,0x1504a669314020,0x1885f3ed512022,0x2848f118421024,
    0x2848f31a621026,0x38493315a21028,0x3849311782102a,0x2849331ea2102c,0x2849311e82102e,0x188650ef732030,
    0x388673ef732032,0x2849911e431034,0x2849931d731036,0x3849d315b31038,0x3849d11683103a,0x2849d31fb3103c,
    0x2849d11f83103e,0x2c46b11c241040,0x4c46ca5a421042,0x2c46d138241044,0x2c49f17a241046,0x2c4b7114281048,
    0x5c4b6a1782104a,0x3c4b711728104c,0x5c4b6a1f82104e,0x1a86d0ad342050,0x2c4a315a341052,0x3e471138341054,
    0x3e4a517b341056,0x2c4bd114381058,0x2c4bd11c38105a,0x3c4bd11638105c,0x3c4bd11e38105e,0x2c46b318641060,
    0x4c46da58621062,0x2c49f33e641064,0x2c46d37c641066,0x2c4b7314a81068,0x2c4b731ca8106a,0x4c4b7a1ea2106c,
    0x3c4b7317a8106e,0x1a86d0e9742070,0x2c4a335e741072,0x3e4a533f741074,0x3e47137c741076,0x2c4bd314b81078,
    0x2c4bd31cb8107a,0x3c4bd31eb8107c,0x3c4bd316b8107e,0x1886f0e1c42080,0x2c4a9352e41082,0x284bf112481084,
    0x284bf312c81086,0x188753e1c42088,0x284ad372c4108a,0x2c4c311268108c,0x2c4c3312e8108e,0x1886f0e3c42090,
    0x2c4a9353e41092,0x284bf113481094,0x284bf313c81096,0x388753e3c42098,0x384ad373c4109a,0x3c4c311368109c,
    0x3c4c3313e8109e,0x1886f0a58420a0,0x2c4a9156a410a2,0x284bf11a4810a4,0x284bf31ac810a6,0x284ad1368410a8,
    0x188751a58420aa,0x2c4c331ae810ac,0x2c4c311a6810ae,0x1886f0a78420b0,0x2c4a9157a410b2,0x284bf11b4810b4,
    0x284bf31bc810b6,0x384ad1378410b8,0x388751a78420ba,0x3c4c331be810bc,0x3c4c311b6810be,0x1886f0edc420c0,
    0x2c4a935ce410c2,0x284bf1164810c4,0x284bf31ec810c6,0x2c4c31146810c8,0x2c4c331ce810ca,0x188753edc420cc,
    0x284ad37ec410ce,0x1886f0efc420d0,0x2c4a935de410d2,0x284bf1174810d4,0x284bf31fc810d6,0x3c4c31156810d8,
    0x3c4c331de810da,0x388753efc420dc,0x384ad37fc410de,0x1886f0e9c420e0,0x2c4a9358e410e2,0x284bf11e4810e4,
    0x284bf316c810e6,0x2c4c3314e810e8,0x2c4c311c6810ea,0x284ad37ac410ec,0x188753e9c420ee,0x1886f0af8420f0,
    0x2c4a915da410f2,0x284bf11f4810f4,0x284bf317c810f6,0x3c4c3315e810f8,0x3c4c311d6810fa,0x384ad13f8410fc,
    0x388751af8420fe,0x1a82c8ca251100,0x28450a1c421102,0x28446a1a241104,0x28450b1e461106,0x28454a12481108,
    0x28454a1a48110a,0x28454b164c110c,0x38454a1f48110e,0x1a82d8cf751110,0x28451a1e621112,0x28451919261114,
    0x28447a1e641116,0x38455a13c81118,0x28455a1ac8111a,0x2845591a8c111c,0x38455a17c8111e,0x284cb118421120,
    0x2e4cd339531122,0x284df118421124,0x3e4df338531126,0x384e3115821128,0x384e311782112a,0x284e311c82112c,
    0x284e311e82112e,0x284cb31a621130,0x2e4cd17a631132,0x3e4df17b631134,0x284df31a621136,0x384e3315a21138,
    0x384e3317a2113a,0x284e331ea2113c,0x284e331ca2113e,0x4a86c8c9432140,0x4e470a5c431142,0x4c4a2a3e431144,
    0x4e4a4a7f431146,0x5c4bca15831148,0x5c4bca1683114a,0x4c4bca1c83114c,0x5c4bca1e83114e,0x2c4d111f351150,
    0x4e4d2a59531152,0x3e4d313a351154,0x3c4e517c351156,0x2c4f1114391158,0x5c4f0a1693115a,0x3c4f111639115c,
    0x5c4f0a1f93115e,0x2c4d131a651160,0x4e4d3a5a631162,0x3c4e5339651164,0x3e4d337f651166,0x2c4f1314a91168,
    0x2c4f131da9116a,0x4c4f1a1ea3116c,0x3c4f1316a9116e,0x4a86d8ca732170,0x4e471a5f731172,0x4e4a5a3c731174,
    0x4c4a3a7d731176,0x5c4bda15b31178,0x4c4bda17b3117a,0x4c4bda1fb3117c,0x5c4bda1db3117e,0x284d7313c41180,
    0x2e4e9353f51182,0x284f3112481184,0x284f3313c81186,0x384db373c41188,0x284ed13284118a,0x2c4f511269118c,
    0x3c4f5313f9118e,0x284d7113841190,0x2e4e9153a51192,0x284f3113481194,0x284f3312c81196,0x384db133841198,
    0x284ed372c4119a,0x3c4f511369119c,0x2c4f5312f9119e,0x284d7317c411a0,0x2e4e9356f511a2,0x284f311a4811a4,
    0x284f331bc811a6,0x284ed1368411a8,0x384db377c411aa,0x3c4f531af911ac,0x2c4f511b6911ae,0x284d71178411b0,
    0x2e4e9156a511b2,0x284f311b4811b4,0x284f331ac811b6,0x284ed376c411b8,0x384db1378411ba,0x2c4f531bf911bc,
    0x3c4f511a6911be,0x284d711a8411c0,0x2e4e9158a511c2,0x284f31164811c4,0x284f331fc811c6,0x2c4f51146911c8,
    0x3c4f531cf911ca,0x284db13a8411cc,0x384ed37fc411ce,0x284d731ec411d0,0x2e4e935df511d2,0x284f31174811d4,
    0x284f331ec811d6,0x3c4f51156911d8,0x2c4f531df911da,0x284db37ec411dc,0x384ed13b8411de,0x284d711e8411e0,
    0x2e4e915da511e2,0x284f311e4811e4,0x284f3317c811e6,0x3c4f5315f911e8,0x2c4f511d6911ea,0x384ed37bc411ec,
    0x284db13e8411ee,0x284d731ac411f0,0x2e4e9358f511f2,0x284f311f4811f4,0x284f3316c811f6,0x2c4f5314f911f8,
    0x3c4f511c6911fa,0x384ed13f8411fc,0x284db37ac411fe,0x1504a568134400,0x2848ea1a241402,0x1885ebec152404,
    0x2848eb1e261406,0x38492a15281408,0x38492a1d28140a,0x38492b172a140c,0x28492a1e28140e,0x284caa1a241410,
    0x284dea1a241412,0x2e4ccb5a351414,0x3e4deb5b351416,0x284e2a14281418,0x284e2a1c28141a,0x384e2a1728141c,
    0x284e2a1e28141e,0x3504a72b234420,0x6848fa1e641422,0x6848f919461424,0x5885f9a9452426,0x68493a14a81428,
    0x78493a1da8142a,0x7849391d8a142c,0x68493a16a8142e,0x684cba1e641430,0x684dfa1e641432,0x4e4df95e651434,
    0x5e4cd95f651436,0x684e3a14a81438,0x784e3a1da8143a,0x784e3a1fa8143c,0x684e3a16a8143e,0x4c46ab1a461440,
    0x4c49eb5c461442,0x2c46d93c261444,0x4c46cb7b461446,0x3c4b79152a1448,0x4c4b6b1e8a144a,0x5c4b6b1d8a144c,
    0x5c4b6b178a144e,0x4c4d0b19561450,0x5c4e4b5a561452,0x3e4d393f361454,0x4e4d2b78561456,0x3c4f19153a1458,
    0x4c4f0b1e9a145a,0x5c4f0b1c9a145c,0x5c4f0b169a145e,0x444f9118421460,0x444fb118421462,0x644faa1a241464,
    0x444fba1e641466,0x444fd118421468,0x644fd31a62146a,0x544fd11d42146c,0x744fd31d62146e,0x444ff118421470,
    0x44501118421472,0x44503118421474,0x6450331a621476,0x44505118421478,0x6450531a62147a,0x5450511d42147c,
    0x7450531d62147e,0x44507118421480,0x44509118421482,0x4450b118421484,0x6450b31a621486,0x4450d118421488,
    0x6450d31a62148a,0x4450f11842148c,0x4451111842148e,0x6450731b621490,0x6450931b621492,0x4450b119421494,
    0x6450b31b621496,0x5450d119421498,0x7450d31b62149a,0x7450f31b62149c,0x7451131b62149e,0x645073186214a0,
    0x645093186214a2,0x4450b11a4214a4,0x6450b3186214a6,0x6450d3186214a8,0x4450d11a4214aa,0x645113186214ac,
    0x6450f3186214ae,0x645073196214b0,0x645093196214b2,0x4450b11b4214b4,0x6450b3196214b6,0x7450d3196214b8,
    0x5450d11b4214ba,0x745113196214bc,0x7450f3196214be,0x6450731c6214c0,0x6450931c6214c2,0x4450b11c4214c4,
    0x6450b31c6214c6,0x6450f31c6214c8,0x6451131c6214ca,0x4450d11c4214cc,0x6450d31c6214ce,0x4450711d4214d0,
    0x4450911d4214d2,0x4450b11d4214d4,0x6450b31d6214d6,0x5450f11d4214d8,0x5451111d4214da,0x5450d11d4214dc,
    0x7450d31d6214de,0x4450711e4214e0,0x4450911e4214e2,0x4450b11e4214e4,0x6450b31e6214e6,0x4451111e4214e8,
    0x4450f11e4214ea,0x6450d31e6214ec,0x4450d11e4214ee,0x6450731f6214f0,0x6450931f6214f2,0x4450b11f4214f4,
    0x6450b31f6214f6,0x7451131f6214f8,0x7450f31f6214fa,0x7450d31f6214fc,0x5450d11f4214fe,0x188648ec372500,
    0x28498a1d341502,0x38866bec372504,0x28498b19371506,0x3849ca15381508,0x3849ca1d38150a,0x3849cb163b150c,
    0x2849ca1f38150e,0x284cab1e261510,0x3e4dea7e361512,0x2e4cca7f361514,0x284deb1e261516,0x384e2b152a1518,
    0x384e2b1f2a151a,0x284e2b162a151c,0x284e2b1c2a151e,0x684cb919461520,0x4e4dfa39561522,0x684df919461524,
    0x5e4cda38561526,0x684e39148a1528,0x784e391f8a152a,0x784e391d8a152c,0x684e39168a152e,0x588658ab472530,
    0x68499a19741532,0x6849991f471534,0x788679ab472536,0x6849da14b81538,0x7849da1db8153a,0x7849d91d8b153c,
    0x6849da17b8153e,0x4a86c8ea472540,0x4e4a4b5c471542,0x4c4a2b3d471544,0x4e470b7f471546,0x4c4bcb148b1548,
    0x4c4bcb1f8b154a,0x5c4bcb1d8b154c,0x5c4bcb168b154e,0x1a86d8af372550,0x3e4a595a371552,0x3e471939371554,
    0x2c4a397b371556,0x3c4bd9153b1558,0x2c4bd91f3b155a,0x2c4bd9173b155c,0x3c4bd91d3b155e,0x644fea1a241560,
    0x64502a1a241562,0x64500a1a241564,0x44502b1e261566,0x44504b18261568,0x44504b1e26156a,0x64504a1a24156c,
    0x54504b1d26156e,0x444ffa1e641570,0x44503a1e641572,0x64503919461574,0x44501a1e641576,0x74505919461578,
    0x6450591e46157a,0x44505a1e64157c,0x7450591b46157e,0x44513118421580,0x44515118421582,0x44517118421584,
    0x6451731b621586,0x44519118421588,0x7451931b62158a,0x4451b11842158c,0x4451d11842158e,0x6451331a621590,
    0x6451531a621592,0x44517119421594,0x6451731a621596,0x54519119421598,0x6451931a62159a,0x6451b31a62159c,
    0x6451d31a62159e,0x4451311a4215a0,0x4451511a4215a2,0x4451711a4215a4,0x645173196215a6,0x745193196215a8,
    0x4451911a4215aa,0x4451d11a4215ac,0x4451b11a4215ae,0x645133186215b0,0x645153186215b2,0x4451711b4215b4,
    0x645173186215b6,0x645193186215b8,0x5451911b4215ba,0x6451d3186215bc,0x6451b3186215be,0x6451331d6215c0,
    0x6451531d6215c2,0x4451711c4215c4,0x6451731d6215c6,0x7451b31d6215c8,0x7451d31d6215ca,0x4451911c4215cc,
    0x7451931d6215ce,0x4451311d4215d0,0x4451511d4215d2,0x4451711d4215d4,0x6451731c6215d6,0x5451b11d4215d8,
    0x5451d11d4215da,0x5451911d4215dc,0x6451931c6215de,0x6451331f6215e0,0x6451531f6215e2,0x4451711e4215e4,
    0x6451731f6215e6,0x7451d31f6215e8,0x7451b31f6215ea,0x7451931f6215ec,0x4451911e4215ee,0x4451311f4215f0,
    0x4451511f4215f2,0x4451711f4215f4,0x6451731e6215f6,0x5451d11f4215f8,0x5451b11f4215fa,0x6451931e6215fc,
    0x5451911f4215fe,0x1886e8c1482800,0x284bea12841802,0x2c4a8a324a1804,0x284beb128c1806,0x18874ac1482808,
    0x2c4c2a1286180a,0x284aca5248180c,0x2c4c2b128e180e,0x284d6b134c1810,0x284f2a12841812,0x2e4e8b335f1814,
    0x284f2b138c1816,0x384dab734c1818,0x2c4f4a1296181a,0x284eca5248181c,0x3c4f4b139f181e,0x44506a18241820,
    0x4450aa18241822,0x44508a18241824,0x6450ab1a261826,0x4450ca18241828,0x4450ea1824182a,0x6450cb1a26182c,
    0x44510a1824182e,0x64512b1b261830,0x44516a18241832,0x64514b1b261834,0x64516b1b261836,0x44518a18241838,
    0x7451ab1b26183a,0x74518b1b26183c,0x7451cb1b26183e,0x5886e8c9482840,0x684bea16841842,0x4c4a8a384a1844,
    0x684beb1e8c1846,0x4c4c2a14861848,0x58874ac948284a,0x4c4c2b1c8e184c,0x684aca5a48184e,0x684d6a1a481850,
    0x684f2a16841852,0x5e4e8a385a1854,0x684f2b1f8c1856,0x4c4f4a14961858,0x684daa5a48185a,0x5c4f4b1c9f185c,
    0x784ecb7f4c185e,0x64506a1c241860,0x6450aa1c241862,0x64508a1c241864,0x4450ab1c261866,0x6450ea1c241868,
    0x6450ca1c24186a,0x64510a1c24186c,0x4450cb1c26186e,0x44512b1d261870,0x64516a1c241872,0x44514b1d261874,
    0x44516b1d261876,0x5451ab1d261878,0x64518a1c24187a,0x5451cb1d26187c,0x54518b1d26187e,0x1886f8c1c82880,
    0x284bfa12c41882,0x284bf9124c1884,0x2c4a9a72ea1886,0x18875ac1c82888,0x2c4c3a12e6188a,0x2c4c39126e188c,
    0x284ada52c8188e,0x284d7a12c81890,0x284f3a12c41892,0x284f39134c1894,0x2e4e9a72fa1896,0x284dba52c81898,
    0x2c4f5a12f6189a,0x3c4f59136f189c,0x384ed9338c189e,0x6450791a4618a0,0x4450ba186418a2,0x6450b91a4618a4,
    0x6450991a4618a6,0x4450da186418a8,0x6450f91a4618aa,0x6451191a4618ac,0x6450d91a4618ae,0x6451391b4618b0,
    0x44517a186418b2,0x6451791b4618b4,0x6451591b4618b6,0x44519a186418b8,0x7451b91b4618ba,0x7451d91b4618bc,
    0x7451991b4618be,0x4450791c4618c0,0x6450ba1c6418c2,0x4450b91c4618c4,0x4450991c4618c6,0x4450f91c4618c8,
    0x6450da1c6418ca,0x4450d91c4618cc,0x4451191c4618ce,0x64513a1c6418d0,0x64517a1c6418d2,0x4451791d4618d4,
    0x64515a1c6418d6,0x6451ba1c6418d8,0x64519a1c6418da,0x5451991d4618dc,0x6451da1c6418de,0x5886f8c9c828e0,
    0x684bfa16c418e2,0x684bf91e4c18e4,0x4c4a9a78ea18e6,0x4c4c3a14e618e8,0x58875ac9c828ea,0x684ada5ac818ec,
    0x4c4c391c6e18ee,0x684d791f8c18f0,0x684f3a16c418f2,0x684f391f4c18f4,0x5e4e997caf18f6,0x4c4f5a14f618f8,
    0x784db93f8c18fa,0x684eda5ac818fc,0x5c4f591c6f18fe,0x1886e8e34c2900,0x284bea13841902,0x2c4a8b334e1904,
    0x284beb138c1906,0x38874be34c2908,0x3c4c2a1386190a,0x384acb734c190c,0x3c4c2b138e190e,0x284d6a13481910,
    0x284f2a13841912,0x2e4e8a335a1914,0x284f2b128c1916,0x384daa53481918,0x3c4f4a1396191a,0x284ecb724c191c,
    0x2c4f4b129f191e,0x64506b1b261920,0x4450aa19241922,0x64508b1b261924,0x6450ab1b261926,0x5450ca19241928,
    0x7450eb1b26192a,0x7450cb1b26192c,0x74510b1b26192e,0x44512a19241930,0x44516a19241932,0x44514a19241934,
    0x64516b1a261936,0x54518a19241938,0x5451aa1924193a,0x64518b1a26193c,0x5451ca1924193e,0x5886e8ef4c2940,
    0x684bea17841942,0x4c4a8b3d4e1944,0x684beb1f8c1946,0x5c4c2a15861948,0x78874bef4c294a,0x5c4c2b1d8e194c,
    0x784acb7f4c194e,0x684d6a1b481950,0x684f2a17841952,0x5e4e8a395a1954,0x684f2b1e8c1956,0x5c4f4a15961958,
    0x784daa5b48195a,0x4c4f4b1d9f195c,0x684ecb7e4c195e,0x44506b1d261960,0x6450aa1d241962,0x44508b1d261964,
    0x4450ab1d261966,0x5450eb1d261968,0x7450ca1d24196a,0x54510b1d26196c,0x5450cb1d26196e,0x64512a1d241970,
    0x64516a1d241972,0x64514a1d241974,0x44516b1c261976,0x7451aa1d241978,0x74518a1d24197a,0x7451ca1d24197c,
    0x44518b1c26197e,0x284d79128c1980,0x284f3a13c41982,0x284f39124c1984,0x2e4e9972af1986,0x284db9328c1988,
    0x3c4f5a13f6198a,0x2c4f59126f198c,0x384eda53c8198e,0x1886f8c3c82990,0x284bfa13c41992,0x284bf9134c1994,
    0x2c4a9a73ea1996,0x38875ac3c82998,0x3c4c3a13e6199a,0x3c4c39136e199c,0x384ada53c8199e,0x44513a196419a0,
    0x44517a196419a2,0x6451791a4619a4,0x44515a196419a6,0x54519a196419a8,0x5451ba196419aa,0x5451da196419ac,
    0x6451991a4619ae,0x6450791b4619b0,0x4450ba196419b2,0x6450b91b4619b4,0x6450991b4619b6,0x5450da196419b8,
    0x7450f91b4619ba,0x7451191b4619bc,0x7450d91b4619be,0x4451391c4619c0,0x64517a1d6419c2,0x4451791c4619c4,
    0x4451591c4619c6,0x4451b91c4619c8,0x74519a1d6419ca,0x4451991c4619cc,0x4451d91c4619ce,0x4450791d4619d0,
    0x6450ba1d6419d2,0x4450b91d4619d4,0x4450991d4619d6,0x5450f91d4619d8,0x7450da1d6419da,0x5450d91d4619dc,
    0x5451191d4619de,0x684d7a1bc819e0,0x684f3a17c419e2,0x684f391e4c19e4,0x5e4e9a79fa19e6,0x5c4f5a15f619e8,
    0x784dba5bc819ea,0x684ed93e8c19ec,0x4c4f591d6f19ee,0x5886f8af8c29f0,0x684bfa17c419f2,0x684bf91f4c19f4,
    0x4c4a997dae19f6,0x5c4c3a15e619f8,0x788759af8c29fa,0x784ad93f8c19fc,0x5c4c391d6e19fe,0x1886e8e54c2c00,
    0x284bea1a841c02,0x2c4a8b364e1c04,0x284beb1a8c1c06,0x284acb764c1c08,0x2c4c2b1a8e1c0a,0x18874be54c2c0c,
    0x2c4c2a1a861c0e,0x284d6b174c1c10,0x284f2a1a841c12,0x2e4e8b365f1c14,0x284f2b1b8c1c16,0x284eca56481c18,
    0x3c4f4b1a9f1c1a,0x384dab774c1c1c,0x2c4f4a1b961c1e,0x44506a1a241c20,0x4450aa1a241c22,0x44508a1a241c24,
    0x6450ab18261c26,0x6450cb18261c28,0x44510a1a241c2a,0x4450ca1a241c2c,0x4450ea1a241c2e,0x44512a1a241c30,
    0x44516a1a241c32,0x44514a1a241c34,0x64516b19261c36,0x74518b19261c38,0x4451ca1a241c3a,0x44518a1a241c3c,
    0x4451aa1a241c3e,0x5886e8e94c2c40,0x684bea1e841c42,0x4c4a8b384e1c44,0x684beb168c1c46,0x4c4c2b148e1c48,
    0x684acb7a4c1c4a,0x4c4c2a1c861c4c,0x58874be94c2c4e,0x684d6a1e481c50,0x684f2a1e841c52,0x5e4e8a3d5a1c54,
    0x684f2b178c1c56,0x5c4f4b159f1c58,0x784ecb7b4c1c5a,0x4c4f4a1d961c5c,0x684daa5e481c5e,0x44506b1e261c60,
    0x6450aa1e241c62,0x44508b1e261c64,0x4450ab1e261c66,0x44510b1e261c68,0x4450cb1e261c6a,0x4450eb1e261c6c,
    0x6450ca1e241c6e,0x64512a1e241c70,0x64516a1e241c72,0x64514a1e241c74,0x44516b1f261c76,0x6451ca1e241c78,
    0x54518b1f261c7a,0x6451aa1e241c7c,0x64518a1e241c7e,0x44507918461c80,0x6450ba1a641c82,0x4450b918461c84,
    0x44509918461c86,0x4450d918461c88,0x44511918461c8a,0x4450f918461c8c,0x6450da1a641c8e,0x44513919461c90,
    0x64517a1a641c92,0x44517919461c94,0x44515919461c96,0x54519919461c98,0x5451d919461c9a,0x5451b919461c9c,
    0x64519a1a641c9e,0x5886f8a58c2ca0,0x684bfa1ac41ca2,0x684bf91a4c1ca4,0x4c4a9976ae1ca6,0x684ad9368c1ca8,
    0x4c4c391a6e1caa,0x4c4c3a1ae61cac,0x588759a58c2cae,0x684d7a16c81cb0,0x684f3a1ac41cb2,0x684f391b4c1cb4,
    0x5e4e9a77fa1cb6,0x784ed9378c1cb8,0x5c4f591a6f1cba,0x4c4f5a1bf61cbc,0x684dba56c81cbe,0x1886f8a98c2cc0,
    0x284bfa1ec41cc2,0x284bf9164c1cc4,0x2c4a9978ae1cc6,0x2c4c39146e1cc8,0x284ad93a8c1cca,0x188759a98c2ccc,
    0x2c4c3a1ce61cce,0x284d791b8c1cd0,0x284f3a1ec41cd2,0x284f39174c1cd4,0x2e4e9979af1cd6,0x3c4f59156f1cd8,
    0x284eda5ec81cda,0x384db93b8c1cdc,0x2c4f5a1df61cde,0x44507a1e641ce0,0x4450ba1e641ce2,0x6450b91e461ce4,
    0x44509a1e641ce6,0x44511a1e641ce8,0x6450d91e461cea,0x4450da1e641cec,0x4450fa1e641cee,0x44513a1e641cf0,
    0x44517a1e641cf2,0x6451791f461cf4,0x44515a1e641cf6,0x4451da1e641cf8,0x7451991f461cfa,0x44519a1e641cfc,
    0x4451ba1e641cfe,0x1886e8c7482d00,0x284bea1b841d02,0x2c4a8a374a1d04,0x284beb1b8c1d06,0x384aca57481d08,
    0x3c4c2b1b8e1d0a,0x38874ac7482d0c,0x3c4c2a1b861d0e,0x284d6b164c1d10,0x284f2a1b841d12,0x2e4e8b375f1d14,
    0x284f2b1a8c1d16,0x384eca57481d18,0x2c4f4b1b9f1d1a,0x284dab764c1d1c,0x3c4f4a1a961d1e,0x44506a1b241d20,
    0x4450aa1b241d22,0x44508a1b241d24,0x6450ab19261d26,0x7450cb19261d28,0x54510a1b241d2a,0x5450ca1b241d2c,
    0x5450ea1b241d2e,0x64512b18261d30,0x44516a1b241d32,0x64514b18261d34,0x64516b18261d36,0x64518b18261d38,
    0x6451cb18261d3a,0x54518a1b241d3c,0x6451ab18261d3e,0x5886e8cf482d40,0x684bea1f841d42,0x4c4a8a3d4a1d44,
    0x684beb178c1d46,0x5c4c2b158e1d48,0x784aca5f481d4a,0x5c4c2a1d861d4c,0x78874acf482d4e,0x684d6b1a4c1d50,
    0x684f2a1f841d52,0x5e4e8b385f1d54,0x684f2b168c1d56,0x4c4f4b149f1d58,0x784eca5f481d5a,0x5c4f4a1c961d5c,
    0x684dab7a4c1d5e,0x64506a1f241d60,0x6450aa1f241d62,0x64508a1f241d64,0x4450ab1f261d66,0x74510a1f241d68,
    0x5450cb1f261d6a,0x7450ea1f241d6c,0x7450ca1f241d6e,0x44512b1e261d70,0x64516a1f241d72,0x44514b1e261d74,
    0x44516b1e261d76,0x4451cb1e261d78,0x44518b1e261d7a,0x4451ab1e261d7c,0x74518a1f241d7e,0x64513a1b641d80,
    0x64517a1b641d82,0x44517918461d84,0x64515a1b641d86,0x44519918461d88,0x7451da1b641d8a,0x7451ba1b641d8c,
    0x74519a1b641d8e,0x44507919461d90,0x6450ba1b641d92,0x4450b919461d94,0x44509919461d96,0x5450d919461d98,
    0x54511919461d9a,0x5450f919461d9c,0x7450da1b641d9e,0x684d79168c1da0,0x684f3a1bc41da2,0x684f391a4c1da4,
    0x5e4e9977af1da6,0x784eda57c81da8,0x4c4f591b6f1daa,0x5c4f5a1af61dac,0x684db9368c1dae,0x5886f8c7c82db0,
    0x684bfa1bc41db2,0x684bf91b4c1db4,0x4c4a9a77ea1db6,0x784ada57c81db8,0x5c4c391b6e1dba,0x5c4c3a1be61dbc,
    0x78875ac7c82dbe,0x284d7a1fc81dc0,0x284f3a1fc41dc2,0x284f39164c1dc4,0x2e4e9a7cfa1dc6,0x2c4f59146f1dc8,
    0x284ed93a8c1dca,0x384dba5fc81dcc,0x3c4f5a1cf61dce,0x1886f8cfc82dd0,0x284bfa1fc41dd2,0x284bf9174c1dd4,
    0x2c4a9a7dea1dd6,0x3c4c39156e1dd8,0x384ada5fc81dda,0x38875acfc82ddc,0x3c4c3a1de61dde,0x6451391e461de0,
    0x44517a1f641de2,0x6451791e461de4,0x6451591e461de6,0x6451d91e461de8,0x6451991e461dea,0x54519a1f641dec,
    0x6451b91e461dee,0x44507a1f641df0,0x4450ba1f641df2,0x6450b91f461df4,0x44509a1f641df6,0x54511a1f641df8,
    0x7450d91f461dfa,0x5450da1f641dfc,0x5450fa1f641dfe]

theorem row9_7 : row9 packed9 1 576 matches9_7 = true := by decide +kernel

end Audit43.Binary.Eight.Links
end

-- LinksRows9_2
/-! Explicit witnesses for all nonzero extensions of a pair of equations. -/
noncomputable section
namespace Audit43.Binary.Eight.Links

set_option maxRecDepth 20000
set_option maxHeartbeats 5000000

def matches9_8 : List ℕ :=
  [0x1cc1b35b513002,0x1cc1aa3b143004,0x1cc1ba7b543006,0x1a821111842008,0x3e820b5f4c200a,0x3e82133fc4200c,
    0x1a82117d84200e,0x2842f118421010,0x28449118421012,0x28453118241014,0x2a453319641016,0x2c455312d41018,
    0x3e45515794101a,0x2e45513a94101c,0x3c45537bd4101e,0x1e8610a6912020,0x1e8613ae912022,0x28491118421024,
    0x2a491319621026,0x2c493114a21028,0x3e49335782102a,0x2c49317ca2102c,0x3e49333d82102e,0x2a469119431030,
    0x3a46917e431032,0x3c49b31c531034,0x3e49b11d631036,0x3e49d315931038,0x2c49d157a3103a,0x2e49d37f93103c,
    0x3c49d13ea3103e,0x2e46f119241040,0x2c4a111c241042,0x2e46f17f241044,0x2c4a117a241046,0x4c46ea18421048,
    0x5e46ea7f42104a,0x5e4a0a1d42104c,0x4c4a0a7a42104e,0x2e473119341050,0x2e4a7159341052,0x3e47317e341054,
    0x3e4a713e341056,0x3c4b9137381058,0x2c4b915c38105a,0x3e4bb13438105c,0x2e4bb15f38105e,0x2c46f318641060,
    0x2e4a131d641062,0x2e4a133b641064,0x2c46f33e641066,0x4c46fa18621068,0x4c46fa5a62106a,0x5e4a1a5f62106c,
    0x5e4a1a1d62106e,0x2c473318741070,0x2c4a7358741072,0x3c4a737f741074,0x3c47333f741076,0x2e4b9376b81078,
    0x3e4b935db8107a,0x3c4bb35eb8107c,0x2c4bb375b8107e,0x188730e1c42080,0x2c4ab352e41082,0x284c1112481084,
    0x284c1312c81086,0x2c475372e41088,0x2c4ad332e4108a,0x2c4c511268108c,0x2c4c5312e8108e,0x1c8730a3842090,
    0x2e4ab153a41092,0x2a4c1113481094,0x2a4c1313c81096,0x3e475133a41098,0x3e4ad173a4109a,0x3e4c511368109c,
    0x3e4c5313e8109e,0x188732e5c420a0,0x2c4ab316e410a2,0x284c115a4810a4,0x284c135ac810a6,0x2c4ad376e410a8,
    0x2c475336e410aa,0x2c4c535ae810ac,0x2c4c515a6810ae,0x1c8732a78420b0,0x2e4ab117a410b2,0x2a4c115b4810b4,
    0x2a4c135bc810b6,0x3e4ad137a410b8,0x3e475177a410ba,0x3e4c535be810bc,0x3e4c515b6810be,0x2c47535ce410c0,
    0x2c4ad31ce410c2,0x2c4c51346810c4,0x2c4c533ce810c6,0x284c11364810c8,0x284c133ec810ca,0x188731edc420cc,
    0x2c4ab37ce410ce,0x2e475119a410d0,0x2e4ad159a410d2,0x2e4c51356810d4,0x2e4c533de810d6,0x3a4c11374810d8,
    0x3a4c133fc810da,0x3c8731ab8420dc,0x3e4ab179a410de,0x2c475318e410e0,0x2c4ad358e410e2,0x2c4c517c6810e4,
    0x2c4c5374e810e6,0x284c1376c810e8,0x284c117e4810ea,0x2c4ab338e410ec,0x188733e9c420ee,0x2e47515da410f0,
    0x2e4ad11da410f2,0x2e4c517d6810f4,0x2e4c5375e810f6,0x3a4c1377c810f8,0x3a4c117f4810fa,0x3e4ab13da410fc,
    0x3c8733af8420fe,0x2842eb18261100,0x38452a7e421102,0x28448b18261104,0x28452b18461106,0x2c454a12491108,
    0x2e454a5a49110a,0x3e454a3749110c,0x3c454b7b4d110e,0x2842f918461110,0x3a453a5b621112,0x28453918261114,
    0x28449918461116,0x2c455a12d91118,0x2e45595e9d111a,0x2e45593a9d111c,0x3e4559779d111e,0x284cf118421120,
    0x384cf17e421122,0x284e1118421124,0x384e117e421126,0x3e4e3315931128,0x2e4e335693112a,0x2e4e337f93112c,
    0x3e4e333c93112e,0x2a4cf319621130,0x3a4cf33f621132,0x3a4e133f621134,0x2a4e1319621136,0x2c4e3114a31138,
    0x3c4e3157a3113a,0x2c4e317da3113c,0x3c4e313ea3113e,0x5e4b8a56831140,0x4c4baa55831142,0x4c4b8a3c831144,
    0x5e4baa3f831146,0x4c472a18431148,0x4e472a7e43114a,0x4c4a6a3843114c,0x4e4a6a5e43114e,0x2c4d5118351150,
    0x3c4e711c351152,0x2c4d517e351154,0x3c4e717a351156,0x5e4d4a19531158,0x4c4d4a7e53115a,0x4e4e6a1d53115c,
    0x5c4e6a7a53115e,0x2e4d5319651160,0x3e4e731d651162,0x3e4e733b651164,0x2e4d533f651166,0x5e4d5a19631168,
    0x4e4d5a5a63116a,0x5e4e7a5e63116c,0x4e4e7a1d63116e,0x4e4b9a15b31170,0x5c4bba16b31172,0x4c4bba3db31174,
    0x5e4b9a3eb31176,0x4c473a18731178,0x5c473a5b73117a,0x5c4a7a3b73117c,0x4c4a7a7873117e,0x2a4d9313c41180,
    0x2c4eb353f51182,0x2c4f3132691184,0x2e4f3373f91186,0x2c4db132a51188,0x3c4ed333f5118a,0x2c4f711269118c,
    0x3e4f7313f9118e,0x2a4d9113841190,0x2c4eb153a51192,0x2e4f3133691194,0x2c4f3372f91196,0x2c4db372f51198,
    0x3c4ed173a5119a,0x3e4f711369119c,0x2c4f7312f9119e,0x384d91568411a0,0x3e4eb117a511a2,0x3c4f317b6911a4,
    0x3e4f333af911a6,0x3e4ed137a511a8,0x2e4db336f511aa,0x2e4f735af911ac,0x3c4f715b6911ae,0x384d9356c411b0,
    0x3e4eb317f511b2,0x3e4f317a6911b4,0x3c4f333bf911b6,0x3e4ed377f511b8,0x2e4db176a511ba,0x3c4f735bf911bc,
    0x2e4f715a6911be,0x3e4db35cf511c0,0x2e4ed158a511c2,0x2c4f71346911c4,0x3e4f733cf911c6,0x2c4f31146911c8,
    0x2e4f335cf911ca,0x284d913a8411cc,0x2e4eb178a511ce,0x2e4db119a511d0,0x3e4ed31df511d2,0x2e4f71356911d4,
    0x3c4f733df911d6,0x3e4f31156911d8,0x3c4f335df911da,0x384d933ec411dc,0x3e4eb37df511de,0x3c4db15da511e0,
    0x2c4ed359f511e2,0x3c4f717d6911e4,0x2e4f7375f911e6,0x3e4f3315f911e8,0x3c4f315d6911ea,0x3c4eb339f511ec,
    0x3a4d937bc411ee,0x2c4db318f511f0,0x3c4ed11ca511f2,0x3e4f717c6911f4,0x2c4f7374f911f6,0x2c4f3314f911f8,
    0x2e4f315c6911fa,0x2c4eb13ca511fc,0x2a4d917f8411fe,0x1e8608e6182400,0x2a490b5f261402,0x1e860bce192404,
    0x28490b18261406,0x2c492b14281408,0x2c492a7c2a140a,0x3e492b3728140c,0x3e492b5d28140e,0x2a4cea19241410,
    0x2a4e0a19241412,0x384cea7e241414,0x384e0a7e241416,0x2c4e2b14391418,0x2e4e2b7f39141a,0x2e4e2b3639141c,
    0x3e4e2b5c39141e,0x4c493914a81420,0x4e493a3d8a1422,0x4e493a5f8a1424,0x4e493a778a1426,0x6e8618a6982428,
    0x7a49195f46142a,0x6849191846142c,0x4a861acd89242e,0x4c4e3914a91430,0x5c4e393ea91432,0x4c4e395da91434,
    0x5c4e3977a91436,0x7a4cfa19641438,0x7a4e1a1964143a,0x7a4e1a5d64143c,0x7a4cfa5d64143e,0x2e46f919261440,
    0x2e4a195b261442,0x2c46f95e261444,0x2c4a191c261446,0x5e46eb19461448,0x5e4a0b5b46144a,0x4c4a0b1c46144c,
    0x4c46eb5e46144e,0x2c4d5918361450,0x3e4e795b361452,0x2e4d595f361454,0x3c4e791c361456,0x4c4d4b18561458,
    0x4e4e6b5b56145a,0x5c4e6b1c56145c,0x5e4d4b5f56145e,0x2c4fda18421460,0x2c4fda7e421462,0x2e4fd15f261464,
    0x2c4fda3c421466,0x5e4fca19621468,0x5e4fca3f62146a,0x4c4fd97e24146c,0x5e4fd35f46146e,0x2e504b19651470,
    0x3e504b7a651472,0x2e504b5c651474,0x3e504b3f651476,0x4c505918351478,0x5c50593b35147a,0x5c50597e35147c,
    0x4c50595d35147e,0x2c508b126a1480,0x4c511978ca1482,0x2c50cb526a1484,0x4451f118421486,0x4c50d918ca1488,
    0x6451f35a62148a,0x2c510b726a148c,0x4c509958ca148e,0x2e508b136a1490,0x4e511979ca1492,0x2e50cb536a1494,
    0x4651f119421496,0x5e50d919ca1498,0x7651f35b62149a,0x3e510b736a149c,0x5e509959ca149e,0x2c50cb186a14a0,
    0x4451f15a4214a2,0x2c508b586a14a4,0x4c511932ca14a6,0x4c509912ca14a8,0x2c510b386a14aa,0x6451f3186214ac,
    0x4c50d952ca14ae,0x2e50cb196a14b0,0x4651f15b4214b2,0x2e508b596a14b4,0x4e511933ca14b6,0x5e509913ca14b8,
    0x3e510b396a14ba,0x7651f3196214bc,0x5e50d953ca14be,0x4c50d934ca14c0,0x6451f37c6214c2,0x2c510b546a14c4,
    0x4c509974ca14c6,0x2c50cb746a14c8,0x4451f13c4214ca,0x2c508b346a14cc,0x4c511954ca14ce,0x4e50d935ca14d0,
    0x6651f37d6214d2,0x2e510b556a14d4,0x4e509975ca14d6,0x3e50cb756a14d8,0x5651f13d4214da,0x3e508b356a14dc,
    0x5e511955ca14de,0x2c510b1e6a14e0,0x4c50993eca14e2,0x4c50d97eca14e4,0x6451f33e6214e6,0x4c51191eca14e8,
    0x2c508b7e6a14ea,0x4451f17e4214ec,0x2c50cb3e6a14ee,0x2e510b1f6a14f0,0x4e50993fca14f2,0x4e50d97fca14f4,
    0x6651f33f6214f6,0x5e51191fca14f8,0x3e508b7f6a14fa,0x5651f17f4214fc,0x3e50cb3f6a14fe,0x2a468b19371500,
    0x2e49aa5b361502,0x3a468a7e341504,0x3c49aa1c361506,0x3e49ca153a1508,0x2e49cb7f39150a,0x2c49ca373a150c,
    0x3c49ca5e3a150e,0x284ceb18261510,0x3a4e0b5f261512,0x3a4ceb5f261514,0x284e0b18261516,0x3e4e2a153a1518,
    0x2c4e2a7d3a151a,0x3c4e2a373a151c,0x3c4e2a5e3a151e,0x4e4e3a159a1520,0x4c4e3a3d9a1522,0x5c4e3a5e9a1524,
    0x5e4e3a769a1526,0x684cf918461528,0x6a4e195f46152a,0x684e191846152c,0x6a4cf95f46152e,0x4e49da159a1530,
    0x5c49d93ea91532,0x5c49d95da91534,0x4c49d977a91536,0x7a469919471538,0x5e49ba5b56153a,0x5c49ba1c56153c,
    0x78469a5c74153e,0x5c4b8b778b1540,0x5c4bab3e8b1542,0x4e4b8b3d8b1544,0x4e4bab748b1546,0x5e472b19471548,
    0x5c4a6b7f47154a,0x5e4a6b3947154c,0x5c472b5f47154e,0x2e473919371550,0x3c4a793f371552,0x3c47395f371554,
    0x2e4a7979371556,0x3c4b99373b1558,0x3c4bb97e3b155a,0x3e4bb9343b155c,0x3e4b997d3b155e,0x2e505a19531560,
    0x3c505a7e531562,0x3c505a5b531564,0x2c505a3d531566,0x4c505318561568,0x5e50533c56156a,0x4e50537a56156c,
    0x4e50535f56156e,0x2c505118361570,0x2c50517d361572,0x3c50515e361574,0x3c50513b361576,0x5e504a19631578,
    0x5c504a3e63157a,0x5e504a7c63157c,0x5c504a5b63157e,0x2c514b127b1580,0x7851da7bd81582,0x3e518b527b1584,
    0x44521118421586,0x4c519918cb1588,0x6652135b62158a,0x3a51ca7258158c,0x4e515958cb158e,0x2e514b137b1590,
    0x7a51da7ad81592,0x3c518b537b1594,0x46521119421596,0x5e519919cb1598,0x7452135a62159a,0x2851ca7358159c,
    0x5c515959cb159e,0x2e518b197b15a0,0x5452115a4215a2,0x3c514b597b15a4,0x6851da33d815a6,0x5e515913cb15a8,
    0x2a51ca3a5815aa,0x765213196215ac,0x5c519953cb15ae,0x2c518b187b15b0,0x5652115b4215b2,0x3e514b587b15b4,
    0x6a51da32d815b6,0x4c515912cb15b8,0x3851ca3b5815ba,0x645213186215bc,0x4e519952cb15be,0x4c519934cb15c0,
    0x6652137d6215c2,0x3a51ca575815c4,0x4e515974cb15c6,0x3e518b757b15c8,0x4452113c4215ca,0x2c514b357b15cc,
    0x7851da56d815ce,0x4e519935cb15d0,0x6452137c6215d2,0x3851ca565815d4,0x4c515975cb15d6,0x2c518b747b15d8,
    0x5652113d4215da,0x3e514b347b15dc,0x6a51da57d815de,0x2a51ca1f5815e0,0x5e51593fcb15e2,0x5c51997fcb15e4,
    0x7652133f6215e6,0x6851da1ed815e8,0x3c514b7e7b15ea,0x5452117e4215ec,0x2e518b3e7b15ee,0x2851ca1e5815f0,
    0x5c51593ecb15f2,0x5e51997ecb15f4,0x7452133e6215f6,0x7a51da1fd815f8,0x2e514b7f7b15fa,0x4652117f4215fc,
    0x3c518b3f7b15fe,0x188728c1482800,0x284c0a12841802,0x2c4aaa324a1804,0x284c0b128c1806,0x2c474a524a1808,
    0x2c4c4a1286180a,0x2c4aca724a180c,0x2c4c4b128e180e,0x2a4d8b134c1810,0x2c4f2a52961812,0x2c4eab335f1814,
    0x2e4f2b739f1816,0x2c4daa525a1818,0x2c4f6a1296181a,0x3c4ecb535f181c,0x3e4f6b139f181e,0x2c509312a61820,
    0x2c50d332a61822,0x4c511a78ac1824,0x4451ea18241826,0x4c50da18ac1828,0x2c511372a6182a,0x6451eb3a26182c,
    0x4c509a38ac182e,0x2c515312b71830,0x3e519332b71832,0x7851d97b8d1834,0x44520a18241836,0x4c519a18bc1838,
    0x3a51d17285183a,0x66520b3b26183c,0x4e515a38bc183e,0x684c0a56841840,0x58872aed4c2842,0x684c0b5e8c1844,
    0x4c4aab7c4e1846,0x4c474b3c4e1848,0x4c4c4a5486184a,0x4c4acb1c4e184c,0x4c4c4b5c8e184e,0x4c4f2a14961850,
    0x684d8a5a481852,0x5e4f2b3c9f1854,0x5e4eaa785a1856,0x4e4dab3c5f1858,0x4c4f6a5496185a,0x5e4eca385a185c,
    0x4e4f6b5c9f185e,0x4c50d374a61860,0x4c509354a61862,0x6451ea5c241864,0x2c511a34ac1866,0x2c50da54ac1868,
    0x4c511334a6186a,0x4451eb7c26186c,0x2c509a74ac186e,0x4e519375b71870,0x4c515355b71872,0x64520a5c241874,
    0x3851d9368d1876,0x2c519a54bc1878,0x6a51d13785187a,0x56520b7d26187c,0x3e515a74bc187e,0x188738c1c82880,
    0x284c1a12c41882,0x284c19124c1884,0x2c4aba72ea1886,0x2c475a52ea1888,0x2c4c5a12e6188a,0x2c4c59126e188c,
    0x2c4ada32ea188e,0x284d9a12c81890,0x2c4f3a52f61892,0x2e4f39336f1894,0x2e4eba72fa1896,0x3e4db933af1898,
    0x2c4f7a12f6189a,0x3e4f79136f189c,0x2e4eda32fa189e,0x2c509112c618a0,0x2c50d172c618a2,0x4451fa186418a4,
    0x4c510a386c18a6,0x4c50ca186c18a8,0x2c511132c618aa,0x4c508a786c18ac,0x6451f97a4618ae,0x2c515112c718b0,
    0x3e519172c718b2,0x44521a186418b4,0x7851cb3b5d18b6,0x4c518a187c18b8,0x3a51d332d518ba,0x4e514a787c18bc,
    0x6652197b4618be,0x4c50d134c618c0,0x4c509154c618c2,0x2c510a746c18c4,0x6451fa5c6418c6,0x2c50ca546c18c8,
    0x4c511174c618ca,0x2c508a346c18cc,0x4451f93c4618ce,0x4e519135c718d0,0x4c515155c718d2,0x3851cb765d18d4,
    0x64521a5c6418d6,0x2c518a547c18d8,0x6a51d377d518da,0x3e514a347c18dc,0x5652193d4618de,0x684c1a56c418e0,
    0x58873ac9c828e2,0x4c4aba38ea18e4,0x684c195e4c18e6,0x4c475a18ea18e8,0x4c4c5a54e618ea,0x4c4c595c6e18ec,
    0x4c4ada78ea18ee,0x4c4f3a14f618f0,0x684d9a5ac818f2,0x5e4eba38fa18f4,0x5e4f397c6f18f6,0x4e4db97caf18f8,
    0x4c4f7a54f618fa,0x4e4f795c6f18fc,0x5e4eda78fa18fe,0x1c8728e34c2900,0x2a4c0a13841902,0x2e4aab334e1904,
    0x2a4c0b138c1906,0x3e474b734e1908,0x3e4c4a1386190a,0x3e4acb534e190c,0x3e4c4b138e190e,0x2a4d8a13481910,
    0x2e4f2a53961912,0x2c4eaa335a1914,0x2c4f2b729f1916,0x2c4dab725f1918,0x3e4f6a1396191a,0x3c4eca735a191c,
    0x2c4f6b129f191e,0x2e509313a61920,0x2e50d333a61922,0x4e511a79ac1924,0x4651ea19241926,0x5e50da19ac1928,
    0x3e511373a6192a,0x7651eb3b26192c,0x5e509a39ac192e,0x2e515313b71930,0x3c519333b71932,0x7a51d97a8d1934,
    0x46520a19241936,0x5e519a19bc1938,0x2851d17385193a,0x74520b3a26193c,0x5c515a39bc193e,0x6a4c0a57841940,
    0x5c872acb482942,0x6a4c0b5f8c1944,0x4e4aaa794a1946,0x5e474a194a1948,0x5e4c4a5586194a,0x5e4aca394a194c,
    0x5e4c4b5d8e194e,0x4e4f2a15961950,0x6a4d8a5b481952,0x5c4f2b3d9f1954,0x5c4eaa795a1956,0x5c4dab3d5f1958,
    0x5e4f6a5596195a,0x4c4eca395a195c,0x5c4f6b5d9f195e,0x4e50d375a61960,0x4e509355a61962,0x6651ea5d241964,
    0x2e511a35ac1966,0x3e50da55ac1968,0x5e511335a6196a,0x5651eb7d26196c,0x3e509a75ac196e,0x4c519374b71970,
    0x4e515354b71972,0x66520a5d241974,0x3a51d9378d1976,0x3e519a55bc1978,0x7851d13685197a,0x44520b7c26197c,
    0x2c515a75bc197e,0x2a4d9a13c81980,0x2e4f3a53f61982,0x2c4f39326f1984,0x2c4eba73fa1986,0x2c4db932af1988,
    0x3e4f7a13f6198a,0x2c4f79126f198c,0x3c4eda33fa198e,0x1c8738a38c2990,0x2a4c1a13c41992,0x2a4c19134c1994,
    0x2e4ab973ae1996,0x3e475933ae1998,0x3e4c5a13e6199a,0x3e4c59136e199c,0x3e4ad953ae199e,0x2e515113c719a0,
    0x3c519173c719a2,0x46521a196419a4,0x7a51cb3a5d19a6,0x5e518a197c19a8,0x2851d333d519aa,0x5c514a797c19ac,
    0x7452197a4619ae,0x2e509113c619b0,0x2e50d173c619b2,0x4651fa196419b4,0x4e510a396c19b6,0x5e50ca196c19b8,
    0x3e511133c619ba,0x5e508a796c19bc,0x7651f97b4619be,0x4c519134c719c0,0x4e515154c719c2,0x3a51cb775d19c4,
    0x66521a5d6419c6,0x3e518a557c19c8,0x7851d376d519ca,0x2c514a357c19cc,0x4452193c4619ce,0x4e50d135c619d0,
    0x4e509155c619d2,0x2e510a756c19d4,0x6651fa5d6419d6,0x3e50ca556c19d8,0x5e511175c619da,0x3e508a356c19dc,
    0x5651f93d4619de,0x4e4f3a15f619e0,0x784d995e8c19e2,0x4e4eb93daf19e4,0x5c4f397d6f19e6,0x5e4dba19fa19e8,
    0x5e4f7a55f619ea,0x5c4f795d6f19ec,0x4e4ed91daf19ee,0x6a4c1a57c419f0,0x5c873aaf8c29f2,0x4e4ab93dae19f4,
    0x6a4c195f4c19f6,0x5e47597dae19f8,0x5e4c5a55e619fa,0x5e4c595d6e19fc,0x5e4ad91dae19fe,0x188729e54c2c00,
    0x284c0a3a841c02,0x2c4aab164e1c04,0x284c0b3a8c1c06,0x2c4acb764e1c08,0x2c4c4b3a8e1c0a,0x2c474b564e1c0c,
    0x2c4c4a3a861c0e,0x384d8a36481c10,0x3c4f2a7b961c12,0x3e4eaa175a1c14,0x3e4f2b5a9f1c16,0x3e4eca575a1c18,
    0x2e4f6b3a9f1c1a,0x2e4dab565f1c1c,0x3c4f6a3b961c1e,0x2c50d318a61c20,0x2c509338a61c22,0x4451ea3a241c24,
    0x4c511a52ac1c26,0x4c509a12ac1c28,0x6451eb18261c2a,0x2c511358a61c2c,0x4c50da32ac1c2e,0x2e519319b71c30,
    0x3c515339b71c32,0x54520a3a241c34,0x6851d9538d1c36,0x5e515a13bc1c38,0x76520b19261c3a,0x2a51d15a851c3c,
    0x5c519a33bc1c3e,0x684c0b768c1c40,0x4c4aab584e1c42,0x684c0a7e841c44,0x58872be94c2c46,0x4c474b184e1c48,
    0x4c4c4a7c861c4a,0x4c4acb384e1c4c,0x4c4c4b748e1c4e,0x4e4f2b159f1c50,0x5c4eab595f1c52,0x5c4f2a3d961c54,
    0x6a4d8b7b4c1c56,0x5c4daa3d5a1c58,0x5c4f6a7d961c5a,0x4c4ecb395f1c5c,0x5e4f6b759f1c5e,0x2c511a1eac1c60,
    0x6451ea7e241c62,0x4c50937ea61c64,0x4c50d35ea61c66,0x4c51131ea61c68,0x2c50da7eac1c6a,0x2c509a5eac1c6c,
    0x4451eb5e261c6e,0x2851d91e8d1c70,0x74520a7e241c72,0x5c51537eb71c74,0x5e51935eb71c76,0x7a51d11f851c78,
    0x3c519a7fbc1c7a,0x2e515a5fbc1c7c,0x46520b5f261c7e,0x2c508a126c1c80,0x4451f918461c82,0x2c50ca726c1c84,
    0x4c511158c61c86,0x4c50d118c61c88,0x4c509178c61c8a,0x2c510a526c1c8c,0x6451fa7a641c8e,0x2e514a137c1c90,
    0x46521919461c92,0x3c518a737c1c94,0x7a51d35ad51c96,0x5e519119c71c98,0x5c515179c71c9a,0x2851cb535d1c9c,
    0x74521a7a641c9e,0x4c4ad936ae1ca0,0x4c4c597a6e1ca2,0x4c4c5a7ae61ca4,0x4c475956ae1ca6,0x58873ba58c2ca8,
    0x684c1a7ac41caa,0x684c197a4c1cac,0x4c4ab916ae1cae,0x4c4ed936af1cb0,0x5e4f797a6f1cb2,0x5c4f7a7bf61cb4,
    0x5c4dba37fa1cb6,0x6a4d99778c1cb8,0x5c4f3a3bf61cba,0x4e4f395a6f1cbc,0x5c4eb916af1cbe,0x2c475a7cea1cc0,
    0x2c4c5a3ce61cc2,0x2c4c59346e1cc4,0x2c4ada1cea1cc6,0x284c19364c1cc8,0x2c4aba5cea1cca,0x188739cdc82ccc,
    0x284c1a3ec41cce,0x2e4db919af1cd0,0x3c4f7a3df61cd2,0x2e4f79356f1cd4,0x3e4eda1dfa1cd6,0x3e4f39156f1cd8,
    0x3e4eba5dfa1cda,0x384d9a3ec81cdc,0x3c4f3a7df61cde,0x2c51111ec61ce0,0x4c50ca3e6c1ce2,0x6451f95e461ce4,
    0x4c508a5e6c1ce6,0x4c510a1e6c1ce8,0x4451fa3e641cea,0x2c50d15ec61cec,0x2c50913ec61cee,0x2a51d31fd51cf0,
    0x5c518a3f7c1cf2,0x7652195f461cf4,0x5e514a5f7c1cf6,0x6851cb1e5d1cf8,0x54521a3e641cfa,0x2e51915ec71cfc,
    0x3c51513ec71cfe,0x1c8729c7482d00,0x2a4c0a3b841d02,0x2e4aaa174a1d04,0x2a4c0b3b8c1d06,0x3e4aca574a1d08,
    0x3e4c4b3b8e1d0a,0x3e474a774a1d0c,0x3e4c4a3b861d0e,0x3a4d8a37481d10,0x3e4f2a7a961d12,0x3c4eaa165a1d14,
    0x3c4f2b5b9f1d16,0x2c4eca565a1d18,0x3c4f6b3b9f1d1a,0x3c4dab575f1d1c,0x2e4f6a3a961d1e,0x2e50d319a61d20,
    0x2e509339a61d22,0x4651ea3b241d24,0x4e511a53ac1d26,0x5e509a13ac1d28,0x7651eb19261d2a,0x3e511359a61d2c,
    0x5e50da33ac1d2e,0x2c519318b71d30,0x3e515338b71d32,0x56520a3b241d34,0x6a51d9528d1d36,0x4c515a12bc1d38,
    0x64520b18261d3a,0x3851d15b851d3c,0x4e519a32bc1d3e,0x6a4c0b778c1d40,0x4e4aaa5d4a1d42,0x6a4c0a7f841d44,
    0x5c872bcf482d46,0x5e474a3d4a1d48,0x5e4c4a7d861d4a,0x5e4aca1d4a1d4c,0x5e4c4b758e1d4e,0x4c4f2b149f1d50,
    0x5e4eab585f1d52,0x5e4f2a3c961d54,0x684d8b7a4c1d56,0x4e4daa3c5a1d58,0x4e4f6a7c961d5a,0x5e4ecb385f1d5c,
    0x4c4f6b749f1d5e,0x2e511a1fac1d60,0x6651ea7f241d62,0x4e50937fa61d64,0x4e50d35fa61d66,0x5e51131fa61d68,
    0x3e50da7fac1d6a,0x3e509a5fac1d6c,0x5651eb5f261d6e,0x2a51d91f8d1d70,0x76520a7f241d72,0x5e51537fb71d74,
    0x5c51935fb71d76,0x6851d11e851d78,0x2e519a7ebc1d7a,0x3c515a5ebc1d7c,0x54520b5e261d7e,0x2c514a127c1d80,
    0x44521918461d82,0x3e518a727c1d84,0x7851d35bd51d86,0x4c519118c71d88,0x4e515178c71d8a,0x3a51cb525d1d8c,
    0x66521a7b641d8e,0x2e508a136c1d90,0x4651f919461d92,0x2e50ca736c1d94,0x4e511159c61d96,0x5e50d119c61d98,
    0x5e509179c61d9a,0x3e510a536c1d9c,0x7651fa7b641d9e,0x4e4ed937af1da0,0x5c4f797b6f1da2,0x5e4f7a7af61da4,
    0x5e4dba36fa1da6,0x784d99768c1da8,0x4e4f3a3af61daa,0x5c4f395b6f1dac,0x4e4eb917af1dae,0x4e4ad937ae1db0,
    0x4e4c597b6e1db2,0x4e4c5a7be61db4,0x4e475957ae1db6,0x7c873ba78c2db8,0x7a4c1a7bc41dba,0x7a4c197b4c1dbc,
    0x5e4ab917ae1dbe,0x3e4dba7cfa1dc0,0x3e4f7a3cf61dc2,0x2c4f79346f1dc4,0x2e4ed978af1dc6,0x2c4f39146f1dc8,
    0x2e4eb958af1dca,0x284d993a8c1dcc,0x2e4f3a7cf61dce,0x2e475919ae1dd0,0x2e4c5a3de61dd2,0x2e4c59356e1dd4,
    0x2e4ad979ae1dd6,0x3a4c19374c1dd8,0x3e4ab959ae1dda,0x3c8739ab8c2ddc,0x3a4c1a3fc41dde,0x2851d31ed51de0,
    0x5e518a3e7c1de2,0x7452195e461de4,0x5c514a5e7c1de6,0x7a51cb1f5d1de8,0x46521a3f641dea,0x3c51915fc71dec,
    0x2e51513fc71dee,0x2e51111fc61df0,0x4e50ca3f6c1df2,0x6651f95f461df4,0x4e508a5f6c1df6,0x5e510a1f6c1df8,
    0x5651fa3f641dfa,0x3e50d15fc61dfc,0x3e50913fc61dfe]

theorem row9_8 : row9 packed9 1 584 matches9_8 = true := by decide +kernel

def matches9_9 : List ℕ :=
  [0x1cc3111eb31001,0x1743131d512002,0x1d43133f532003,0x18877119142004,0x1d07711f564005,0x1987737f546006,
    0x18877359742007,0x18877111842008,0x19877377c46009,0x1d077117c6400a,0x1587731592600b,0x1c87733ba6200c,
    0x18877319a4200d,0x15077179a2400e,0x1587731d82600f,0x188772ff126040,0x398772e9562041,0x550770ad746042,
    0x7d0770bb542043,0x1987719d124044,0x7c8771df546045,0x39877399724046,0x388771ef564047,0x44523118421048,
    0x74523358721049,0x6452311962104a,0x429233dac3104b,0x64d2337b62304c,0x6292313961204d,0x7292313871204e,
    0x469232fbc2104f,0x198772e1c62080,0x5c8770e7924081,0x5d0770b3c42082,0x350770a5e46083,0x629232ab623084,
    0x569233eac13085,0x529230aa723086,0x44d232e8631087,0x19877391e24088,0x588771e7c64089,0x3d0773e592608a,
    0x3c8771d7c4608b,0x645231eb63208c,0x72d233e962108d,0x665230ebc1208e,0x42d231e872108f,0x188772bba260c0,
    0x5c8770ef8240c1,0x550770eda460c2,0x358772fda640c3,0x745232f97130c4,0x6652317ac310c5,0x745230f86130c6,
    0x569230b96210c7,0x665231db6230c8,0x54d233987120c9,0x62d2331ac130ca,0x54d233d96120cb,0x150771dba620cc,
    0x598773d9a240cd,0x3d0773ed8260ce,0x758773e9a420cf,0x188c68c8421100,0x1c8c6bcac31101,0x758c7f49621102,
    0x798c7748631103,0x44525118421104,0x4452511a521105,0x44525119621106,0x5452531a521107,0x44527118421108,
    0x44527119621109,0x4652717ac3110a,0x4652717b53110b,0x46525139d3110c,0x44525118d2110d,0x4652517ac3110e,
    0x54525318d2110f,0x44d250eb531140,0x54d250e9731141,0x64d252e8631142,0x769250b9621143,0x429251da531144,
    0x42d253ea521145,0x629253db531146,0x62d253e9621147,0x44529118421148,0x5452915a521149,0x429293dac3114a,
    0x4292939ad3114b,0x5652917b53114c,0x7652933863114d,0x469292fbc2114e,0x669290b8d2114f,0x569272fbc21180,
    0x54d270eb531181,0x669270b9621182,0x74d272e8631183,0x74d292e8631184,0x52d293aaf21185,0x44d290e9731186,
    0x72d293e8d21187,0x529273db531188,0x42d273e9621189,0x72d273e8d2118a,0x729273dac3118b,0x72d291e872118c,
    0x54d290ebf3118d,0x62d293ea52118e,0x42d293e962118f,0x569252fbc211c0,0x44d252abf311c1,0x669250bbe211c2,
    0x74d252ebf311c3,0x6652917ac311c4,0x569292fa5211c5,0x56529339d311c6,0x569290b96211c7,0x729291997311c8,
    0x6452915bd211c9,0x729293db5311ca,0x7292919b5311cb,0x42d251ebe211cc,0x42d253e8d211cd,0x72d253a8d211ce,
    0x729253dac311cf,0x150c69c9612200,0x350c79c9612201,0x198c7ec9612202,0x358c78cac13203,0x52925339612204,
    0x42925139612205,0x42d2511b513206,0x52d2535b513207,0x52d2731ac13208,0x42d2711b513209,0x4292713961220a,
    0x5292733961220b,0x52d2531ac1320c,0x52d2535bf1320d,0x42d2515ae1320e,0x52d25319d1320f,0x465250ea512240,
    0x745250b8613241,0x545250f8613242,0x745252b9713243,0x44d251da512244,0x74d253d9612245,0x469253eb513246,
    0x669251a9713247,0x54d291dbe12248,0x64d293d8d12249,0x72d2915971324a,0x42d2935b51324b,0x7292933961224c,
    0x6292913961224d,0x7292913871224e,0x6292917961224f,0x445270b8613280,0x665270ea512281,0x565270ebc12282,
    0x645270f8613283,0x565290aa512284,0x669293eae13285,0x669293eac13286,0x665290ea512287,0x569273eb513288,
    0x669273eac13289,0x54d271da51228a,0x64d273d961228b,0x769291a971328c,0x565290ebc1228d,0x569293eb51328e,
    0x469291a861328f,0x465250eaf122c0,0x645252b9d132c1,0x565250ebc122c2,0x765250a8d122c3,0x5292933ae122c4,
    0x545290f86132c5,0x745290b86132c6,0x52929178d122c7,0x52d2935bf132c8,0x72d2931ac132c9,0x74d293987122ca,
    0x42d2915bf132cb,0x44d251d8d122cc,0x669253eac132cd,0x469253aae132ce,0x64d253d8d122cf,0x1d0c68cb632300,
    0x398c7bcb623301,0x398c79c9c23302,0x150c754b623303,0x5692531b632304,0x4692511b632305,0x56925319532306,
    0x54d2537b623307,0x54d2737b623308,0x54d27339c23309,0x4692711b63230a,0x5692731b63230b,0x54d25378f2330c,
    0x54d25339c2330d,0x4692511ad3230e,0x56925318f3230f,0x529252ab623340,0x729250a8523341,0x62d252f8532342,
    0x52d250fb632343,0x545253ea732344,0x645251eb632345,0x7652539a723346,0x565251db623347,0x6692911b632348,
    0x665291d9c23349,0x56529198f2334a,0x76529398f2334b,0x62d292fad3234c,0x62d292b9c3234d,0x74d2933b62334e,
    0x64d2933a72334f,0x429270a8523380,0x629272ab623381,0x72d270fb632382,0x42d272b9c32383,0x745291e8f32384,
    0x529290eb623385,0x529290aa723386,0x629292ab623387,0x465271d9c23388,0x765271db623389,0x645273ea73238a,
    0x545271eb63238b,0x645291ab63238c,0x429290a8f2338d,0x545291eb63238e,0x445291a853238f,0x52d252fad323c0,
    0x72d252bad323c1,0x72d250f9e323c2,0x42d252b9c323c3,0x74d29178f233c4,0x62d292f85323c5,0x42d292bb6323c6,
    0x44d29339c233c7,0x76929158f323c8,0x66929358f323c9,0x465291db6233ca,0x76929118f323cb,0x465251d9c233cc,
    0x765251d8f233cd,0x76525398f233ce,0x545251e8f323cf,0x1c8f8cc9146400,0x4452b118421401,0x74d2b0ab431402,
    0x72d2b1aa421403,0x158f97cd164404,0x62d2b2f8432405,0x4292b17a412406,0x4692b158432407,0x4452d118421408,
    0x4292d13a412409,0x4652d13b43140a,0x4692d11943240b,0x4692d15843240c,0x4292d17a41240d,0x4652d17b43140e,
    0x4652d17a43140f,0x158f9f49142440,0x7292b0e8423441,0x7452b3e8432442,0x72d2b3ea421443,0x1c8f8ecd146444,
    0x4452b35a421445,0x6652b1d8423446,0x4692b358432447,0x44d2d378423448,0x4292d37a412449,0x4452d31a42144a,
    0x42d2d31a41344b,0x4692d35843244c,0x44d2d33b42344d,0x4452d35a42144e,0x44d2d33942344f,0x4292d0a8423480,
    0x5692d0bb421481,0x5652d0aa412482,0x64d2d0ab431483,0x42d2d2f8432484,0x54d2d2aa431485,0x5452d2fb413486,
    0x64d2d2ab431487,0x44d2d198412488,0x52d2d1aa421489,0x7292d19a43148a,0x74d2d19a41248b,0x4452d3a843248c,
    0x52d2d3aa42148d,0x54d2d3db41248e,0x74d2d3da41248f,0x4292d0e84234c0,0x7452d0fa4134c1,0x5652d0ea4124c2,
    0x7652d0e94124c3,0x4292d2e84234c4,0x6652d2eb4124c5,0x74d2d2e94314c6,0x7692d2ba4214c7,0x4452d3e84324c8,
    0x52d2d3ea4214c9,0x54d2d39b4124ca,0x74d2d39a4124cb,0x4652d1d84234cc,0x7652d1da4234cd,0x6652d1d94234ce,
    0x5452d1ea4324cf,0x198f8ccb524500,0x7292b0aa723501,0x4292b139612502,0x4692b11b632503,0x64d2b3d9612504,
    0x1d0f8acf564505,0x6452b2f9713506,0x42d2b159713507,0x4452d118521508,0x44d2d13b723509,0x4692d11b63250a,
    0x44d2d13972350b,0x44d2d17b72350c,0x4452d15852150d,0x4652d17a53150e,0x4652d17b53150f,0x7652b39a723540,
    0x6692b31b632541,0x798f9ccb524542,0x52d2b0fb632543,0x74d2b33a723544,0x6452b1eb632545,0x52d2b2bb632546,
    0x3c8f974b524547,0x6692d31b632548,0x5652d37a531549,0x74d2d37872354a,0x5452d31952154b,0x5652d33a53154c,
    0x6292d33961254d,0x72d2d35b71354e,0x74d2d33872354f,0x44d2d0a8531580,0x5692d0bb521581,0x5452d0bb713582,
    0x5292d0aa723583,0x54d2d2aa531584,0x4292d2a8723585,0x6452d2f9713586,0x74d2d2a9531587,0x4652d198723588,
    0x6452d1ab632589,0x62d2d1ab52158a,0x6692d1ab71358b,0x64d2d3d961258c,0x4692d3a871358d,0x6292d3d953158e,
    0x7292d3da53158f,0x4452d0fb7135c0,0x54d2d0eb5315c1,0x6692d0f85215c2,0x7692d0fb5215c3,0x7452d2b97135c4,
    0x44d2d2e95315c5,0x6452d2ba7135c6,0x5452d2b87135c7,0x5292d39a5315c8,0x4652d39b7235c9,0x6692d3e87135ca,
    0x62d2d3ea5215cb,0x4692d1eb7135cc,0x5292d1da5315cd,0x7452d1eb6325ce,0x6292d1d85315cf,0x198f89cf546600,
    0x4452b119621601,0x6692b0b9621602,0x6292b199731603,0x7452b3aa732604,0x44d2b17b623605,0x158f9d4b542606,
    0x7292b2ab623607,0x42d2d118513608,0x4452d119621609,0x4652d13b73160a,0x42d2d11a51360b,0x4652d17b73160c,
    0x4692d15973260d,0x4292d17851260e,0x44d2d17b62360f,0x64d2b37b623640,0x5452b3ea732641,0x4692b3eb513642,
    0x7d0f87cb542643,0x72d2b2ba732644,0x588f9acb542645,0x64d2b33b623646,0x5652b1db623647,0x52d2d31a513648,
    0x52d2d319513649,0x64d2d37b62364a,0x5292d37851264b,0x52d2d35b51364c,0x7652d33873164d,0x5292d33b51264e,
    0x7692d35b73264f,0x44d2d0a8731680,0x54d2d0aa731681,0x6692d0b9621682,0x6452d0b9513683,0x6292d2ab623684,
    0x64d2d2ab731685,0x4652d2a8512686,0x7452d2fa513687,0x4692d1a8513688,0x6452d1ab732689,0x5692d1aa51368a,
    0x6692d1ab51368b,0x54d2d3db51268c,0x5452d3aa73268d,0x4292d3d873168e,0x7692d3a951368f,0x44d2d0eb7316c0,
    0x6652d0ea5126c1,0x5452d0fa5136c2,0x64d2d0e87316c3,0x5652d2eb5126c4,0x6452d2b85136c5,0x44d2d2eb7316c6,
    0x62d2d2ba7326c7,0x62d2d3e96216c8,0x6692d3ea5136c9,0x4692d3e95136ca,0x5292d3987316cb,0x4452d1eb7326cc,
    0x64d2d1d85126cd,0x6652d1db6236ce,0x6692d1ea5136cf,0x1c8f89c9562700,0x7292b0a8523701,0x4292b138712702,
    0x6452b0b8613703,0x44d2b178523704,0x7452b3a8532705,0x62d2b2f8532706,0x150f8bc9724707,0x4292d138712708,
    0x4452d119721709,0x4452d11a72170a,0x44d2d13952370b,0x44d2d17952370c,0x44d2d17a52370d,0x4452d15972170e,
    0x44d2d17852370f,0x74d2b398712740,0x5c8f9bc9562741,0x5452b0f8613742,0x62d2b318613743,0x64d2b2e8631744,
    0x52d2b1e8721745,0x3d0f8f49526746,0x7452b358721747,0x5692d31a532748,0x62d2d318613749,0x5692d31953274a,
    0x54d2d37a52374b,0x7452d35a72174c,0x54d2d33952374d,0x7452d35872174e,0x5692d35a53274f,0x4452d0b8613780,
    0x62d2d0b9532781,0x5652d0aa712782,0x7652d0a9712783,0x5292d2aa523784,0x6692d2f9721785,0x7292d2a9523786,
    0x42d2d2f8532787,0x4452d1a8532788,0x64d2d199712789,0x62d2d1ab72178a,0x72d2d1a972178b,0x5452d3aa53278c,
    0x6652d3d952378d,0x52d2d3aa72178e,0x4452d3a853278f,0x4292d0e95237c0,0x7452d0f86137c1,0x5652d0e97127c2,
    0x52d2d0fa5327c3,0x7692d2b97217c4,0x6292d2ea5237c5,0x54d2d2e86317c6,0x42d2d2b95327c7,0x5652d39a5237c8,
    0x54d2d3987127c9,0x64d2d39a7127ca,0x4452d3e95327cb,0x4652d1d95237cc,0x6452d1ea5327cd,0x62d2d1e87217ce,
    0x74d2d1d97127cf,0x188f88c1842800,0x4452f118421801,0x4292f138712802,0x6452f0b8613803,0x44531118421804,
    0x44d31178f23805,0x42931178d12806,0x42931138712807,0x158f97c1a64808,0x62d2f2f8532809,0x7452f3a853280a,
    0x44d2f17852380b,0x4693115843280c,0x44531118d2180d,0x42931138d1280e,0x44d3117852380f,0x429310a8423840,
    0x745310b8613841,0x669310f8d21842,0x769310f8e21843,0x44d31198412844,0x645311e8f32845,0x745311a8532846,
    0x565311d8f23847,0x42d312f8432848,0x62d312f8532849,0x629312e8f2384a,0x765312e8d1284b,0x445313a843284c,
    0x52d313e8e2184d,0x745313a853284e,0x72d313e8d2184f,0x188f87c1c26880,0x64d2f398712881,0x42d2f318613882,
    0x6452f0f8613883,0x44d31378423884,0x44d31338f23885,0x46931358f32886,0x42d31318613887,0x198f9741c62888,
    0x4452f358721889,0x74d2f2e863188a,0x72d2f1e872188b,0x4693135843288c,0x44531318d2188d,0x42931378d1288e,
    0x4453135872188f,0x429310e84238c0,0x745310f86138c1,0x669310b8d218c2,0x765310a8d128c3,0x445313e84328c4,
    0x64d313d8d128c5,0x54d313987128c6,0x72d313a8d218c7,0x429312e84238c8,0x54d312e86318c9,0x669312f8d218ca,
    0x765312a8d128cb,0x465311d84238cc,0x645311a8f328cd,0x62d311e87218ce,0x56531198f238cf,0x1d0f85c3c42900,
    0x4452f119621901,0x6692f0b9621902,0x6292f199731903,0x4293113a412904,0x42d3115bf13905,0x44531119621906,
    0x4693115ad32907,0x7292f2ab623908,0x150f9547c46909,0x44d2f17b62390a,0x7452f3aa73290b,0x46531139d3190c,
    0x4293117a41290d,0x4693111ad3290e,0x44d3117b62390f,0x465310aa412940,0x665310eaf12941,0x545310fbf13942,
    0x769310b9621943,0x44d3119a412944,0x769311ab513945,0x54d311daf12946,0x629311d9d31947,0x62d312bad32948,
    0x445312fb413949,0x529312ab62394a,0x74d312e9d3194b,0x645313aa73294c,0x44d313da41294d,0x669313ebf1394e,
    0x72931399e3194f,0x6452f3ea732980,0x74d2f37b623981,0x798f9bc7c46982,0x5692f3eb513983,0x74d3137b623984,
    0x6293133af12985,0x6293137a412986,0x56531339d31987,0x74d2f33b623988,0x7652f1db623989,0x52d2f2ba73298a,
    0x3c8f8ec7c4698b,0x6293137af1298c,0x72d3135b51398d,0x72d3131bf1398e,0x74d3133b42398f,0x44d310a9d319c0,
    0x665310ea5129c1,0x565310ea4129c2,0x765310aaf129c3,0x645313aad329c4,0x429313d9d319c5,0x74d3139a4129c6,
    0x62d313e96219c7,0x62d312ba7329c8,0x44d312a9d319c9,0x52d312fad329ca,0x74d312e94319cb,0x469311abf139cc,
    0x769311abe139cd,0x665311db6239ce,0x545311ea4329cf,0x1d0f88c7c64a00,0x7292f0aa723a01,0x4292f139612a02,
    0x4692f11b632a03,0x4653113b431a04,0x4693111b632a05,0x4653117bf31a06,0x42d31159e13a07,0x42d2f159713a08,
    0x6452f2f9713a09,0x198f9ec3c24a0a,0x64d2f3d9612a0b,0x42d31119d13a0c,0x44d3113ad23a0d,0x4653117b431a0e,
    0x4653117b531a0f,0x44d310ab431a40,0x729310ead23a41,0x629310aa723a42,0x64d310ebf31a43,0x42d311aa421a44,
    0x769311e9d13a45,0x665311dad23a46,0x545311ab632a47,0x545312f9713a48,0x645312b9d13a49,0x44d312ab431a4a,
    0x729312ead23a4b,0x6653139ad23a4c,0x74d313d9612a4d,0x42d313aa421a4e,0x645313ebf32a4f,0x7692f31b632a80,
    0x5652f39a723a81,0x72d2f0fb632a82,0x7d0f98c7c64a83,0x7693135bd32a84,0x7653133bf31a85,0x7693131b632a86,
    0x6453131a421a87,0x72d2f2bb632a88,0x588f8f47c64a89,0x64d2f33a723a8a,0x5452f1eb632a8b,0x52931339612a8c,
    0x6453135a421a8d,0x6453131af21a8e,0x52d31319d13a8f,0x445310b9d13ac0,0x54d310eb531ac1,0x545310b9e13ac2,
    0x765310e9412ac3,0x62d313ea521ac4,0x72d313aaf21ac5,0x429313dbf31ac6,0x52d313ea421ac7,0x669312faf21ac8,
    0x769312ba421ac9,0x44d312abf31aca,0x745312b9713acb,0x469311a9d13acc,0x765311da423acd,0x745311eb632ace,
    0x72d311aaf21acf,0x150f8cc5d62b00,0x62d2f0b9e32b01,0x4292f13be12b02,0x6292f19ae31b03,0x4653117ac31b04,
    0x4453115bd21b05,0x46931159f32b06,0x42d3115ae13b07,0x6292f3dac31b08,0x6692f2fbc21b09,0x4652f17ac31b0a,
    0x1c8f8bc5962b0b,0x44d31139d23b0c,0x4653113af31b0d,0x4293113be12b0e,0x4293113bc12b0f,0x465310ebc12b40,
    0x569310fbf21b41,0x72d310f9e32b42,0x765310ebd12b43,0x465311d9c23b44,0x52d311ebe21b45,0x745311e9d32b46,
    0x74d311dbe12b47,0x529312e9e23b48,0x565312ebe12b49,0x729312e9d23b4a,0x42d312b9c32b4b,0x6293139ad31b4c,
    0x569313eae13b4d,0x76531399e23b4e,0x469313eac13b4f,0x6692f3eac13b80,0x558f98c5926b81,0x5652f0ebc12b82,
    0x62d2f31ac13b83,0x56931359e32b84,0x54d31339c23b85,0x6653133ae31b86,0x6653133af31b87,0x4652f1d9c23b88,
    0x54d2f339c23b89,0x398f99c3946b8a,0x42d2f2b9c32b8b,0x56931319f32b8c,0x6653137ae31b8d,0x62d3131ac13b8e,
    0x56931319e32b8f,0x469310bbf21bc0,0x729310a9c23bc1,0x669310bbe21bc2,0x52d310b9e32bc3,0x565313d9e23bc4,
    0x729313dac31bc5,0x645313a9e32bc6,0x469313aae13bc7,0x765312abe12bc8,0x629312a9e23bc9,0x569312fbc21bca,
    0x465312abf12bcb,0x4293119ae31bcc,0x64d3119be12bcd,0x7293119ac31bce,0x72d311abe21bcf,0x188f85cfe26c00,
    0x4652b139d31c01,0x74d2b0a9d31c02,0x6292b19ae31c03,0x4452d158c21c04,0x42d2d15bf13c05,0x4652d17bf31c06,
    0x42d2d15ae13c07,0x4292d138c12c08,0x4652d139d31c09,0x42d2d119d13c0a,0x44d2d139d23c0b,0x150f9ecdc62c0c,
    0x4652b17bf31c0d,0x42d2b15ae13c0e,0x6292b3dbf31c0f,0x42d2d0f8c32c40,0x5692d0fbf21c41,0x5452d0fbf13c42,
    0x64d2d0ebf31c43,0x4652d1d8c23c44,0x7692d1e9d13c45,0x7452d1e9d32c46,0x6292d1d9d31c47,0x42d2d3e8c21c48,
    0x6452d3ebf32c49,0x5692d3eae13c4a,0x6692d3ebf13c4b,0x4652d2e8c12c4c,0x7292d2e9d23c4d,0x74d2d2e9d31c4e,
    0x6452d2b9d13c4f,0x4292d0a8c23c80,0x5692d0bbf21c81,0x74d2d0a9d31c82,0x6452d0b9d13c83,0x4452d3a8c32c84,
    0x5292d3dbf31c85,0x5692d3aae13c86,0x6292d3d9d31c87,0x4452d1a8c32c88,0x7692d1a9d13c89,0x7292d19ae31c8a,
    0x6692d1abf13c8b,0x4292d2a8c23c8c,0x6652d2abf12c8d,0x74d2d2a9d31c8e,0x64d2d2abf31c8f,0x150f9ccfe62cc0,
    0x7692b3eae13cc1,0x42d2b319d13cc2,0x6452b0fbf13cc3,0x44d2d338c23cc4,0x4652d339d31cc5,0x4652d33bf31cc6,
    0x4652d33ae31cc7,0x44d2d378c23cc8,0x42d2d31bf13cc9,0x42d2d319d13cca,0x4652d37ae31ccb,0x188f95cfe26ccc,
    0x4652b339d31ccd,0x42d2b35bf13cce,0x6452b2b9d13ccf,0x1c8f8cc9e46d00,0x4452b118d21d01,0x6692b0bbe21d02,
    0x72d2b1abe21d03,0x42d2d15bc13d04,0x44d2d178f23d05,0x4692d159f32d06,0x42d2d159e13d07,0x4452d118d21d08,
    0x42d2d11bc13d09,0x44d2d13ad23d0a,0x4652d13af31d0b,0x7292b2a8f23d0c,0x150f9549e46d0d,0x72d2b3a8d21d0e,
    0x6652b3dad23d0f,0x4652d0eac12d40,0x7292d0ead23d41,0x6692d0f8d21d42,0x7652d0ebd12d43,0x4692d1ebc13d44,
    0x52d2d1ebe21d45,0x6652d1dad23d46,0x5652d1d8f23d47,0x7652d399e23d48,0x4292d399c31d49,0x72d2d3e8d21d4a,
    0x6652d39ad23d4b,0x7292d2ead23d4c,0x4652d2eac12d4d,0x5292d2e9e23d4e,0x6292d2e8f23d4f,0x4692d0b8d21d80,
    0x5692d0bbe21d81,0x5452d0bbc13d82,0x6452d0b9e13d83,0x52d2d3aaf21d84,0x42d2d3a8d21d85,0x6692d3abc13d86,
    0x6652d3d9e23d87,0x4652d198f23d88,0x52d2d1aaf21d89,0x62d2d1abe21d8a,0x6692d1abc13d8b,0x7292d2a9e23d8c,
    0x4692d2f8d21d8d,0x7692d2faf21d8e,0x5652d2aac12d8f,0x4692b0faf21dc0,0x42d2b3e8d21dc1,0x3c8f9cc9e46dc2,
    0x5452b318d21dc3,0x5652d33af31dc4,0x6692d35bd32dc5,0x72d2d35bc13dc6,0x74d2d338f23dc7,0x5452d31af21dc8,
    0x6692d319f32dc9,0x5452d318d21dca,0x72d2d31bc13dcb,0x42d2b1ebe21dcc,0x7652b1d8f23dcd,0x5292b2e9e23dce,
    0x550f974bc46dcf,0x188f8d49e64e00,0x62d2b0b9e32e01,0x4292b13be12e02,0x7652b0a8d12e03,0x4652d17bc31e04,
    0x4452d15bd21e05,0x4292d178d12e06,0x4692d15ad32e07,0x4292d138d12e08,0x4692d11ad32e09,0x4452d11ac21e0a,
    0x4292d13be12e0b,0x4292b178d12e0c,0x4692b158f32e0d,0x158f97c9e64e0e,0x62d2b2fad32e0f,0x4692d0fac21e40,
    0x6652d0eaf12e41,0x72d2d0f9e32e42,0x7692d0f8e21e43,0x42d2d1eac21e44,0x6452d1e8f32e45,0x54d2d1daf12e46,
    0x74d2d1dbe12e47,0x7292d399e31e48,0x6292d39ad31e49,0x4292d39bc31e4a,0x52d2d3e8e21e4b,0x5652d2ebe12e4c,
    0x7652d2e8d12e4d,0x44d2d2ebc31e4e,0x62d2d2bad32e4f,0x4652d0a8d12e80,0x62d2d0b9e32e81,0x5652d0aaf12e82,
    0x64d2d0abc31e83,0x7452d3a9e32e84,0x5452d3aad32e85,0x44d2d3d8d12e86,0x7692d3a9c13e87,0x4452d1a8f32e88,
    0x5292d19bc31e89,0x54d2d19be12e8a,0x6692d1abe13e8b,0x72d2d2fad32e8c,0x64d2d2abc31e8d,0x4652d2a8d12e8e,
    0x6652d2abe12e8f,0x7692b318f32ec0,0x5292b37af12ec1,0x72d2b0f9e32ec2,0x350f9bcfc24ec3,0x5292d33af12ec4,
    0x7692d358f32ec5,0x7692d359e32ec6,0x6452d35ac21ec7,0x7692d319e32ec8,0x7652d37bc31ec9,0x5292d37af12eca,
    0x5292d378d12ecb,0x72d2b2bad32ecc,0x350f99cde24ecd,0x7692b359e32ece,0x5452b1e8f32ecf,0x198f8ccbc24f00,
    0x7692b1a8e13f01,0x6692b0b9e21f02,0x4692b11be32f03,0x4652d17ac31f04,0x4292d179e12f05,0x44d2d17be23f06,
    0x42d2d158e13f07,0x42d2d118e13f08,0x4652d139f31f09,0x4692d11be32f0a,0x4292d13bc12f0b,0x6292b3dac31f0c,
    0x6692b2fbc21f0d,0x4652b17ac31f0e,0x188f97cd826f0f,0x4652d0ebc12f40,0x6652d0e8f12f41,0x72d2d0fbe32f42,
    0x5292d0ebe23f43,0x4652d1d9c23f44,0x6452d1eaf32f45,0x7292d1d8e31f46,0x6692d1e9f13f47,0x5452d3ebe32f48,
    0x54d2d398f12f49,0x7652d39be23f4a,0x4692d3eac13f4b,0x52d2d2baf32f4c,0x5652d2e9e12f4d,0x7452d2b8e13f4e,
    0x42d2d2b9c32f4f,0x4652d0a8f12f80,0x7292d0a9c23f81,0x6692d0b9e21f82,0x52d2d0bbe32f83,0x5652d3dbe23f84,
    0x7292d3dac31f85,0x6452d3abe32f86,0x42d2d3a8f21f87,0x4692d1a8e13f88,0x7652d19af23f89,0x7292d19ac31f8a,
    0x72d2d1a9e21f8b,0x7652d2a9e12f8c,0x6292d2abe23f8d,0x5692d2fbc21f8e,0x44d2d2a8e31f8f,0x6692b3eac13fc0,
    0x750f9ccd862fc1,0x5652b0ebc12fc2,0x62d2b31ac13fc3,0x5692d35be32fc4,0x54d2d339c23fc5,0x6652d338e31fc6,
    0x54d2d33be23fc7,0x5692d31af32fc8,0x62d2d318e13fc9,0x62d2d31ac13fca,0x62d2d319f13fcb,0x4652b1d9c23fcc,
    0x54d2b339c23fcd,0x3d0f95cf842fce,0x42d2b2b9c32fcf]

theorem row9_9 : row9 packed9 18 35 matches9_9 = true := by decide +kernel

def matches9_10 : List ℕ :=
  [0x18833118421001,0x1743531b314002,0x1d43537e754003,0x4ac352ef413004,0x4cc351ec723005,0x1785717e326006,
    0x1a87711f742007,0x18879111842008,0x18879113842009,0x1c879177a6200a,0x1c879135a6200b,0x1887931984200c,
    0x1887931b84200d,0x1c87937da6200e,0x1c87933fa6200f,0x150330e9124040,0x3f4773ea537041,0x278351dc327042,
    0x44533118421043,0x4b8350fe457044,0x5653317b531045,0x654770ed247046,0x5d0333ed564047,0x44535118421048,
    0x5653537e531049,0x5653533c53104a,0x4453511b42104b,0x5653513a53104c,0x4453531d42104d,0x4453511e42104e,
    0x4453515f42104f,0x150790e1248080,0x52d352bf135081,0x550792e9248082,0x629352ec124083,0x358792f726a084,
    0x42d352bc135085,0x558790fd26a086,0x729350ae124087,0x1d0791e1ac8088,0x54d351df465089,0x64d353da46508a,
    0x798793db8ca08b,0x44d3539c46508c,0x398791978ca08d,0x7d0791adac808e,0x769351ae56408f,0x150790e32480c0,
    0x429350e91240c1,0x550790ab2480c2,0x62d352fb1350c3,0x358790b526a0c4,0x529350ab1240c5,0x558792bf26a0c6,
    0x729350ef1240c7,0x44d351d84650c8,0x398791df8ca0c9,0x598793d58ca0ca,0x74d353dd4650cb,0x1d0793ebac80cc,
    0x469353ed5640cd,0x64d3519e4650ce,0x798791d38ca0cf,0x188ca8c8421100,0x1c8cabcb531101,0x388cb8cd421102,
    0x3c8cb9cf531103,0x44537118421104,0x4653713a531105,0x5453731d421106,0x5653737e531107,0x44539118421108,
    0x44539119421109,0x4653917a53110a,0x4653917b53110b,0x5653933f53110c,0x5453931f42110d,0x5453931c42110e,
    0x5453931d42110f,0x4453b118421140,0x4453b158421141,0x5453b31d421142,0x5453b35d421143,0x4653b33f531144,
    0x4653b37e531145,0x5653b17b531146,0x5653b13a531147,0x4453d118421148,0x4453d119421149,0x4453d11a42114a,
    0x4653d33f53114b,0x5653d17b53114c,0x5653d17a53114d,0x5453d31c42114e,0x5453d31d42114f,0x4453f118421180,
    0x4453f158421181,0x5453f119421182,0x5453f159421183,0x6453f11a421184,0x6453f35b421185,0x7453f11b421186,
    0x7453f35a421187,0x4653f339531188,0x4653f178531189,0x5653f37853118a,0x5653f13953118b,0x6653f17a53118c,
    0x6653f13a53118d,0x7653f13b53118e,0x7653f17b53118f,0x4453f31d4211c0,0x4453f35d4211c1,0x5453f31c4211c2,
    0x5453f15d4211c3,0x6453f31f4211c4,0x6453f15e4211c5,0x7453f31e4211c6,0x7453f15f4211c7,0x6653f37e5311c8,
    0x6653f33e5311c9,0x7653f33f5311ca,0x7653f37f5311cb,0x4653f33c5311cc,0x4653f17d5311cd,0x5653f37d5311ce,
    0x5653f13c5311cf,0x188d054f412200,0x44541118421201,0x150d0acb214202,0x44541158421203,0x588d0749412204,
    0x6454131d421205,0x350d1acb214206,0x6454135d421207,0x44543118421208,0x6454331d421209,0x4454315842120a,
    0x6454335d42120b,0x6454331842120c,0x4454315f42120d,0x4454311e42120e,0x6454331b42120f,0x429410ad124240,
    0x44545118421241,0x429412ac124242,0x429452ac124243,0x529410e9124244,0x6454531d421245,0x529412ec124246,
    0x529452ec124247,0x44547118421248,0x6454731d421249,0x4454715842124a,0x6454735d42124b,0x6454731842124c,
    0x4454715f42124d,0x4454711e42124e,0x6454731b42124f,0x629432ac124280,0x629472ac124281,0x629430ac124282,
    0x629470ac124283,0x729432ec124284,0x729472ec124285,0x729430ae124286,0x729470ae124287,0x44549118421288,
    0x629492ac124289,0x4454915842128a,0x5454911942128b,0x529490e812428c,0x729492ec12428d,0x529490aa12428e,
    0x729490ec12428f,0x429430a91242c0,0x429470a91242c1,0x629430ad1242c2,0x629470ad1242c3,0x529430e91242c4,
    0x529470e91242c5,0x529432e91242c6,0x529472e91242c7,0x529490e91242c8,0x7454935d4212c9,0x529492e91242ca,
    0x7454931d4212cb,0x429490a91242cc,0x629490ef1242cd,0x429492a91242ce,0x629490ad1242cf,0x1c8d0d4e632300,
    0x4654113a531301,0x4654117b531302,0x1c8d1d4c632303,0x6654133f531304,0x5c8d0f48632305,0x3d0d1bc9654306,
    0x6654137e531307,0x6654337e531308,0x4654317b531309,0x6654333f53130a,0x4654313a53130b,0x6654333953130c,
    0x4654313c53130d,0x4654313e53130e,0x6654333b53130f,0x769453ed564340,0x769413ed564341,0x769411e8564342,
    0x7654533f531343,0x669413ac564344,0x5654517b531345,0x5654513a531346,0x669411ac564347,0x7654733b531348,
    0x5654713e531349,0x5654713c53134a,0x7654733953134b,0x5654713a53134c,0x7654733f53134d,0x5654717b53134e,
    0x7654737e53134f,0x469491a8564380,0x669493ac564381,0x669491ac564382,0x469491ea564383,0x769491ae564384,
    0x569491e8564385,0x6654913a531386,0x7654917b531387,0x669433ac564388,0x669473ac564389,0x669471ac56438a,
    0x669431ac56438b,0x569471e856438c,0x569431e856438d,0x569433e856438e,0x569473e856438f,0x469493ef5643c0,
    0x5654933e5313c1,0x5654937e5313c2,0x4654933f5313c3,0x769491ab5643c4,0x569491ed5643c5,0x569493ed5643c6,
    0x7654933c5313c7,0x569471ed5643c8,0x569431ed5643c9,0x569433ed5643ca,0x569473ed5643cb,0x669433a95643cc,
    0x669473a95643cd,0x469473ef5643ce,0x469433ef5643cf,0x158ca5ca135400,0x4293b0ad124401,0x72d370fe135402,
    0x72d3b2bf135403,0x158cb7cb135404,0x4293b2ac124405,0x72d372bf135406,0x72d3b0fe135407,0x4293f2a9124408,
    0x4293f0ac124409,0x4293f0aa12440a,0x4293f0ae12440b,0x4293f0a912440c,0x4293f2ac12440d,0x4293f0ab12440e,
    0x4293f2ae12440f,0x150ca749124440,0x4293b0e9124441,0x629370e9124442,0x72d3b2fb135443,0x158cb5cf135444,
    0x4293b2ec124445,0x72d372fb135446,0x72d3b0ba135447,0x4293f2e9124448,0x4293f0ec124449,0x4293f2eb12444a,
    0x4293f2ef12444b,0x4293f0e912444c,0x4293f2ec12444d,0x4293f2ea12444e,0x4293f0ef12444f,0x429390e9124480,
    0x4293d0e9124481,0x62d392bf135482,0x62d3d0ba135483,0x429392e9124484,0x4293d2e9124485,0x629392ac124486,
    0x6293d2ac124487,0x42d3f2b9135488,0x62d3f2fe135489,0x52d3f2fb13548a,0x72d3f2bc13548b,0x42d3f2f813548c,
    0x62d3f2bf13548d,0x52d3f0bb13548e,0x72d3f0fc13548f,0x429390e81244c0,0x4293d0e81244c1,0x629390ad1244c2,
    0x6293d0ad1244c3,0x52d390ba1354c4,0x52d3d2bf1354c5,0x629392ec1244c6,0x62d3d2fb1354c7,0x42d3f0f81354c8,
    0x62d3f2be1354c9,0x52d3f0ba1354ca,0x72d3f0fd1354cb,0x42d3f0b91354cc,0x62d3f0fe1354cd,0x52d3f0fb1354ce,
    0x72d3f0bc1354cf,0x1d0cad4c564500,0x4693b1ac564501,0x74d3b39f465502,0x74d371df465503,0x4693b3ac564504,
    0x198cbecd465505,0x74d3739f465506,0x74d3b1df465507,0x4693f1a8564508,0x4693f1ac564509,0x4693f1ae56450a,
    0x4693f3ab56450b,0x4693f3ac56450c,0x4693f1a956450d,0x4693f1ab56450e,0x4693f3ae56450f,0x44d3b19b465540,
    0x469373ed564541,0x5d0cbf4d564542,0x6693b3ed564543,0x469371e8564544,0x44d3b3dd465545,0x6693b1e8564546,
    0x798caecf465547,0x6693f1ef564548,0x6693f3ea564549,0x6693f3e856454a,0x6693f1ed56454b,0x6693f1ea56454c,
    0x6693f3ef56454d,0x6693f3ed56454e,0x6693f1e856454f,0x44d3f198465580,0x64d3f1df465581,0x74d3f19d465582,
    0x54d3f1da465583,0x64d3f39f465584,0x44d3f1d9465585,0x54d3f19b465586,0x74d3f3dd465587,0x44d391d9465588,
    0x4693d1a8564589,0x7693d3ef56458a,0x769393ef56458b,0x54d3d3df46558c,0x54d3919b46558d,0x669393ed56458e,
    0x6693d3ed56458f,0x44d3f39d4655c0,0x64d3f3da4655c1,0x74d3f3984655c2,0x54d3f3df4655c3,0x64d3f19a4655c4,
    0x44d3f3dc4655c5,0x54d3f39e4655c6,0x74d3f1d84655c7,0x44d3d1d94655c8,0x44d393dc4655c9,0x769391ab5645ca,
    0x7693d1ab5645cb,0x54d393df4655cc,0x54d3d19b4655cd,0x74d3d3dd4655ce,0x669391e85645cf,0x158d0cce236600,
    0x72d452fb135601,0x52d412bf135602,0x54d4139f465603,0x52d410fe135604,0x54d411df465605,0x158d1ecc236606,
    0x72d450ba135607,0x44d493da465608,0x44d493df465609,0x44d4919e46560a,0x44d4919b46560b,0x42d492fb13560c,
    0x42d492fe13560d,0x42d490ba13560e,0x44d493dd46560f,0x42d410ba135640,0x74d413dd465641,0x358d0ec8236642,
    0x62d450fe135643,0x358d1cca236644,0x62d452bf135645,0x42d412fb135646,0x74d4119b465647,0x64d4939c465648,
    0x64d491db465649,0x64d491d846564a,0x64d4939f46564b,0x64d491da46564c,0x52d492bf13564d,0x64d491dc46564e,
    0x52d490fe13564f,0x62d432fe135680,0x72d472bb135681,0x52d432fb135682,0x62d470ba135683,0x72d432bf135684,
    0x42d470fe135685,0x62d430be135686,0x72d470fb135687,0x64d4339c465688,0x74d4739b465689,0x64d471d846568a,
    0x74d431df46568b,0x64d473da46568c,0x74d433dd46568d,0x64d4319e46568e,0x54d473df46568f,0x42d430fb1356c0,
    0x52d470be1356c1,0x72d430fe1356c2,0x42d472bf1356c3,0x52d430ba1356c4,0x62d472fb1356c5,0x42d432bb1356c6,
    0x52d472fe1356c7,0x64d4739c4656c8,0x74d4339b4656c9,0x64d431d84656ca,0x74d471df4656cb,0x64d433da4656cc,
    0x74d473dd4656cd,0x64d4719e4656ce,0x54d433df4656cf,0x188fe8cf742700,0x4454b118421701,0x4454d118421702,
    0x74d4d1df465703,0x4654d17b531704,0x72d4d2bf135705,0x4654b17b531706,0x1c8febc9562707,0x4454f118421708,
    0x4454f119421709,0x4454f11a42170a,0x4654f13a53170b,0x4654f17a53170c,0x4654f17b53170d,0x4654f13e53170e,
    0x4454f15842170f,0x6654b33f531740,0x5c8ff9ce562741,0x6654d33f531742,0x52d4d2fb135743,0x7454d31d421744,
    0x64d4d3dd465745,0x788ff8ca742746,0x7454b31d421747,0x6654f37e531748,0x7454f31f421749,0x7454f31c42174a,
    0x7454f31d42174b,0x7454f35d42174c,0x7454f31b42174d,0x6654f33f53174e,0x6654f33e53174f,0x4294f0ef124780,
    0x7294f2e9124781,0x6294f0ac124782,0x52d4f2fb135783,0x5294f0aa124784,0x6294f2ac124785,0x7294f0e9124786,
    0x42d4f2bf135787,0x44d4f1df465788,0x64d4f3de465789,0x5694f3ed56478a,0x6694f1ac56478b,0x74d4f3dd46578c,
    0x54d4f19b46578d,0x7694f1ae56478e,0x4694f3ef56478f,0x42d4f0fe1357c0,0x7294f2af1247c1,0x6294f0ad1247c2,
    0x5294f2ec1247c3,0x52d4f0ba1357c4,0x6294f2ea1247c5,0x7294f0e81247c6,0x4294f2a91247c7,0x6694f3a95647c8,
    0x5694f1e85647c9,0x7694f1ab5647ca,0x44d4f39b4657cb,0x4694f1ea5647cc,0x64d4f3da4657cd,0x54d4f3df4657ce,
    0x6694f1a95647cf,0x189068c1842800,0x44551118421801,0x44553118421802,0x46553138531803,0x529530a8124804,
    0x569531a8564805,0x44555118421806,0x44557118421807,0x18906ac1842808,0x44551158421809,0x4455315842180a,
    0x4655317853180b,0x529532a812480c,0x569533a856480d,0x4455515842180e,0x4455715842180f,0x429510a8124840,
    0x569571a8564841,0x64d53198465842,0x44559118421843,0x52d530b8135844,0x529590a8124845,0x729570a8124846,
    0x669511a8564847,0x42d512f8135848,0x54d573d8465849,0x64d533d846584a,0x4455915842184b,0x52d532f813584c,
    0x54d593d846584d,0x62d572f813584e,0x74d513d846584f,0x15106741248880,0x46551378531881,0x44553318421882,
    0x46553378531883,0x529530e8124884,0x569533e8564885,0x729550e8124886,0x46557378531887,0x1d106f41ac8888,
    0x44551358421889,0x4455335842188a,0x4655333853188b,0x529532e812488c,0x569531e856488d,0x769551e856488e,
    0x4455735842188f,0x429510e81248c0,0x569573e85648c1,0x64d533984658c2,0x769593e85648c3,0x52d530f81358c4,
    0x529590e81248c5,0x729570e81248c6,0x669513e85648c7,0x429512e81248c8,0x569571e85648c9,0x64d531d84658ca,
    0x769591e85648cb,0x52d532b81358cc,0x54d591d84658cd,0x729572e81248ce,0x669511e85648cf,0x189068c3842900,
    0x44551119421901,0x44553119421902,0x46553139531903,0x529530ac124904,0x569531ac564905,0x44555119421906,
    0x44557119421907,0x46551179531908,0x19907ecb8ca909,0x4655317953190a,0x4455315942190b,0x569533ac56490c,
    0x529532ac12490d,0x4655717953190e,0x64d553dd46590f,0x429510ac124940,0x569571ac564941,0x64d5319d465942,
    0x44559119421943,0x52d530bd135944,0x529590ac124945,0x729570ac124946,0x669511ac564947,0x54d573dd465948,
    0x429512ac124949,0x769593ac56494a,0x64d533dd46594b,0x54d593dd46594c,0x52d532fd13594d,0x74d513dd46594e,
    0x729572ac12494f,0x54553319421980,0x56553379531981,0x55106749248982,0x54551319421983,0x529550ec124984,
    0x54557319421985,0x729530ec124986,0x769533ec564987,0x56553339531988,0x54553359421989,0x5655133953198a,
    0x5510774924898b,0x5655733953198c,0x529552ec12498d,0x769531ec56498e,0x729532ec12498f,0x54d5339d4659c0,
    0x52d590fd1359c1,0x629510ec1249c2,0x769573ec5649c3,0x529570ec1249c4,0x469513ec5649c5,0x62d530fd1359c6,
    0x729590ec1249c7,0x52d592bd1359c8,0x54d531dd4659c9,0x64d571dd4659ca,0x629512ec1249cb,0x44d511dd4659cc,
    0x529572ec1249cd,0x729592ec1249ce,0x62d532bd1359cf,0x1d106d4dac8a00,0x4455111a421a01,0x4455311a421a02,
    0x4655313b531a03,0x529530aa124a04,0x569531ae564a05,0x769551ae564a06,0x4455711a421a07,0x4455315a421a08,
    0x4655317b531a09,0x1c906bc7a62a0a,0x4655117b531a0b,0x4655517b531a0c,0x4655717b531a0d,0x529532aa124a0e,
    0x569533ae564a0f,0x429510aa124a40,0x569571ae564a41,0x64d5319e465a42,0x769591ae564a43,0x52d530bb135a44,
    0x54d5919e465a45,0x729570aa124a46,0x669511ae564a47,0x64d533de465a48,0x62d592fb135a49,0x42d512fb135a4a,
    0x54d573de465a4b,0x62d572fb135a4c,0x74d513de465a4d,0x52d532fb135a4e,0x5655917b531a4f,0x429530ea124a80,
    0x669533ee564a81,0x72d550fb135a82,0x6455731a421a83,0x359067c726aa84,0x6455131a421a85,0x6455331a421a86,
    0x7655337b531a87,0x7655533b531a88,0x7655733b531a89,0x429532ea124a8a,0x669531ee564a8b,0x6455335a421a8c,
    0x7655333b531a8d,0x7c9079c7a62a8e,0x7655133b531a8f,0x42d530fb135ac0,0x74d5939e465ac1,0x72d570fb135ac2,
    0x54d5139e465ac3,0x52d510fb135ac4,0x74d5739e465ac5,0x44d5339e465ac6,0x72d590fb135ac7,0x629572ea124ac8,
    0x54d511de465ac9,0x42d532bb135aca,0x6655933b531acb,0x44d531de465acc,0x6455935a421acd,0x529512ea124ace,
    0x74d571de465acf,0x1c9069c5a62b00,0x4655113a531b01,0x4455311b421b02,0x4655313a531b03,0x529530ae124b04,
    0x569531aa564b05,0x4655513a531b06,0x4655713a531b07,0x4655317a531b08,0x4455315b421b09,0x4655117a531b0a,
    0x159077cd26ab0b,0x4655717a531b0c,0x62d552fe135b0d,0x569533aa564b0e,0x529532ae124b0f,0x42d510be135b40,
    0x54d5719b465b41,0x64d5319b465b42,0x4455911b421b43,0x52d530be135b44,0x5655913a531b45,0x62d570be135b46,
    0x74d5119b465b47,0x62d592fe135b48,0x64d533db465b49,0x569573aa564b4a,0x42d512fe135b4b,0x669513aa564b4c,
    0x62d572fe135b4d,0x5655917a531b4e,0x52d532fe135b4f,0x42d550fe135b80,0x7455731b421b81,0x629530ee124b82,
    0x469533ea564b83,0x7455331b421b84,0x6655337a531b85,0x559067cd26ab86,0x7455131b421b87,0x469531ea564b88,
    0x629532ee124b89,0x7455735b421b8a,0x669551ea564b8b,0x7455135b421b8c,0x3d106f45ac8b8d,0x6655333a531b8e,
    0x7455335b421b8f,0x42d570fe135bc0,0x64d5139b465bc1,0x72d530fe135bc2,0x44d5939b465bc3,0x74d5339b465bc4,
    0x42d590fe135bc5,0x62d510fe135bc6,0x44d5739b465bc7,0x44d591db465bc8,0x72d532be135bc9,0x769511ea564bca,
    0x42d572be135bcb,0x469571ea564bcc,0x62d512be135bcd,0x669591ea564bce,0x74d531db465bcf,0x15106543248c00,
    0x4655113d531c01,0x4455311c421c02,0x4655313d531c03,0x529530a9124c04,0x569531ad564c05,0x729550a9124c06,
    0x4655713d531c07,0x529532a9124c08,0x569533ad564c09,0x729552a9124c0a,0x4655717d531c0b,0x15107543248c0c,
    0x4655117d531c0d,0x4455315c421c0e,0x4655317d531c0f,0x429510a9124c40,0x569571ad564c41,0x64d5319c465c42,
    0x62d590b9135c43,0x52d530b9135c44,0x529590a9124c45,0x729570a9124c46,0x669511ad564c47,0x52d532f9135c48,
    0x529592a9124c49,0x729572a9124c4a,0x74d513dc465c4b,0x429512a9124c4c,0x54d573dc465c4d,0x64d533dc465c4e,
    0x769593ad564c4f,0x429510e9124c80,0x569573ed564c81,0x64d5339c465c82,0x769593ed564c83,0x52d530f9135c84,
    0x529590e9124c85,0x729570e9124c86,0x669513ed564c87,0x52d532b9135c88,0x529592e9124c89,0x729572e9124c8a,
    0x669511ed564c8b,0x429512e9124c8c,0x569571ed564c8d,0x64d531dc465c8e,0x769591ed564c8f,0x15106743248cc0,
    0x4455131c421cc1,0x4455331c421cc2,0x4655337d531cc3,0x529530e9124cc4,0x569533ed564cc5,0x729550e9124cc6,
    0x4455731c421cc7,0x529532e9124cc8,0x569531ed564cc9,0x729552e9124cca,0x4455735c421ccb,0x15107743248ccc,
    0x4455135c421ccd,0x4455335c421cce,0x4655333d531ccf,0x1510654b248d00,0x4655113c531d01,0x4455311d421d02,
    0x4655313c531d03,0x529530ad124d04,0x569531a9564d05,0x729550ad124d06,0x4655713c531d07,0x569533a9564d08,
    0x529532ad124d09,0x4455715d421d0a,0x769553a9564d0b,0x4455115d421d0c,0x1d107d43ac8d0d,0x4655317c531d0e,
    0x4455315d421d0f,0x429510ad124d40,0x569571a9564d41,0x64d53199465d42,0x769591a9564d43,0x52d530bc135d44,
    0x529590ad124d45,0x729570ad124d46,0x669511a9564d47,0x54d593d9465d48,0x52d532fc135d49,0x669513a9564d4a,
    0x729572ad124d4b,0x569573a9564d4c,0x429512ad124d4d,0x769593a9564d4e,0x64d533d9465d4f,0x54d53399465d80,
    0x5455931d421d81,0x629510ed124d82,0x64d57399465d83,0x529570ed124d84,0x44d51399465d85,0x62d530fc135d86,
    0x729590ed124d87,0x44d511d9465d88,0x52d572bc135d89,0x4655933c531d8a,0x62d532bc135d8b,0x5455935d421d8c,
    0x54d531d9465d8d,0x64d571d9465d8e,0x72d512bc135d8f,0x5455331d421dc0,0x5655337c531dc1,0x389078cb842dc2,
    0x5455131d421dc3,0x5455531d421dc4,0x5455731d421dc5,0x729530ed124dc6,0x769533e9564dc7,0x5455735d421dc8,
    0x5455535d421dc9,0x769531e9564dca,0x729532ed124dcb,0x5655333c531dcc,0x5455335d421dcd,0x5455135d421dce,
    0x38907acb842dcf,0x159065c526ae00,0x4655113e531e01,0x4455311e421e02,0x4655313e531e03,0x529530ab124e04,
    0x569531ab564e05,0x62d550ba135e06,0x4655713e531e07,0x64d553da465e08,0x4455715e421e09,0x529532ab124e0a,
    0x569533ab564e0b,0x4455315e421e0c,0x4655317e531e0d,0x19907ec58cae0e,0x4455115e421e0f,0x42d510ba135e40,
    0x569571ab564e41,0x64d5319a465e42,0x62d590ba135e43,0x52d530ba135e44,0x5655913e531e45,0x62d570ba135e46,
    0x669511ab564e47,0x729572ab124e48,0x74d513da465e49,0x52d532fa135e4a,0x54d593da465e4b,0x64d533da465e4c,
    0x769593ab564e4d,0x429512ab124e4e,0x54d573da465e4f,0x42d530fa135e80,0x6655937e531e81,0x72d570fa135e82,
    0x569513eb564e83,0x52d510fa135e84,0x669573eb564e85,0x44d5339a465e86,0x72d590fa135e87,0x44d531da465e88,
    0x72d592ba135e89,0x529512eb124e8a,0x74d571da465e8b,0x629572eb124e8c,0x54d511da465e8d,0x42d532ba135e8e,
    0x6655933e531e8f,0x429530eb124ec0,0x669533eb564ec1,0x7655537e531ec2,0x7655737e531ec3,0x7c907bcda62ec4,
    0x7655137e531ec5,0x6455331e421ec6,0x7655337e531ec7,0x6455335e421ec8,0x7655333e531ec9,0x7c9079cda62eca,
    0x7655133e531ecb,0x7655533e531ecc,0x7655733e531ecd,0x429532eb124ece,0x669531eb564ecf,0x1d106d4fac8f00,
    0x4455111f421f01,0x4455311f421f02,0x4655313f531f03,0x529530af124f04,0x569531af564f05,0x769551af564f06,
    0x4455711f421f07,0x4455715f421f08,0x64d553df465f09,0x569533af564f0a,0x529532af124f0b,0x4655317f531f0c,
    0x4455315f421f0d,0x4455115f421f0e,0x19907ecf8caf0f,0x429510af124f40,0x569571af564f41,0x64d5319f465f42,
    0x769591af564f43,0x52d530bf135f44,0x54d5919f465f45,0x729570af124f46,0x669511af564f47,0x74d513df465f48,
    0x729572af124f49,0x54d593df465f4a,0x52d532ff135f4b,0x4455915f421f4c,0x64d533df465f4d,0x54d573df465f4e,
    0x429512af124f4f,0x429570ef124f80,0x769513ef564f81,0x72d530ff135f82,0x44d5939f465f83,0x74d5339f465f84,
    0x669593ef564f85,0x729510ef124f86,0x469573ef564f87,0x44d571df465f88,0x62d512bf135f89,0x42d592bf135f8a,
    0x74d531df465f8b,0x7655933f531f8c,0x72d532bf135f8d,0x64d511df465f8e,0x42d572bf135f8f,0x669553ef564fc0,
    0x7455731f421fc1,0x629530ef124fc2,0x469533ef564fc3,0x7455331f421fc4,0x6655337f531fc5,0x3d107f4fac8fc6,
    0x7455131f421fc7,0x6655133f531fc8,0x5c9079cfa62fc9,0x6655333f531fca,0x7455335f421fcb,0x469531ef564fcc,
    0x629532ef124fcd,0x6655733f531fce,0x6655533f531fcf]

theorem row9_10 : row9 packed9 18 36 matches9_10 = true := by decide +kernel

def matches9_11 : List ℕ :=
  [0x18837118421001,0x2cc590e6821002,0x2ac593ed931003,0x158373121a5004,0x1983733c4f5005,0x1ac79159452006,
    0x1cc7915c652007,0x274590a2149008,0x17479115294009,0x2b8590e496800a,0x1b87937d4a600b,0x174593332d400c,
    0x178793552c600d,0x1d47937a6d400e,0x2d4591ae8d900f,0x1c8372f5f13020,0x3c8373daf23021,0x1ac59399d13022,
    0x28523118421023,0x28535118421024,0x395352b4c5f025,0x2c53511c621026,0x3e535179731027,0x274790e2549028,
    0x439353d23ca029,0x2b8792f4d6a02a,0x5f9351e9eac02b,0x239350b136a02c,0x774791e75d902d,0x4b879199dca02e,
    0x3f9352e7e6c02f,0x158370e125a080,0x3a5352f5f13081,0x2cc792b6a27082,0x3c5352e6c12083,0x358373e32fa084,
    0x235353121a5085,0x5c5353eac32086,0x4cc7939ca57087,0x178591d138e088,0x339351331a6089,0x2b8790a496c08a,
    0x7b8793ad9ac08b,0x235233121a508c,0x23d353121e708d,0x4dd351dcae908e,0x2dd352b6a7908f,0x198372b4c5f0a0,
    0x3953533c4f50a1,0x2ac790f4d270a2,0x2e5352f79130a3,0x235350e125a0a4,0x398371d8caf0a5,0x4ac791d9d570a6,
    0x4e5353de9230a7,0x278790a256c0a8,0x778793a75ac0a9,0x1d459198e9d0aa,0x2f93511e7c60ab,0x33d350e127e0ac,
    0x53d353e329e0ad,0x3dd3533a6970ae,0x3952333c4f50af,0x188d68c8421100,0x1c8d6bcf531101,0x388d78c8421102,
    0x388d79cc431103,0x4455b118421104,0x4455b158421105,0x5455b318421106,0x5455b33c431107,0x4455d118421108,
    0x4455d158421109,0x4655d11a52110a,0x4655d15a52110b,0x5655d33f53110c,0x5655d37f53110d,0x4655d17f53110e,
    0x5455d33c43110f,0x4455f118421120,0x4455f158421121,0x4455f33c431122,0x4455f37c431123,0x44561118421124,
    0x5656117f531125,0x4456133c431126,0x4456137c431127,0x44563118421128,0x44563158421129,0x4656311a52112a,
    0x4656315a52112b,0x4656337f53112c,0x4656333f53112d,0x4456333c43112e,0x5656317f53112f,0x44565118421180,
    0x44565158421181,0x54565318421182,0x54565358421183,0x6456513c431184,0x6456517c431185,0x7456537c431186,
    0x7456533c431187,0x44567118421188,0x44567158421189,0x5456731842118a,0x7456733c43118b,0x4456911842118c,
    0x4456915842118d,0x5456931842118e,0x7456933c43118f,0x4656511a5211a0,0x4656515a5211a1,0x5656531a5211a2,
    0x5656535a5211a3,0x6656517f5311a4,0x6656513f5311a5,0x7656533f5311a6,0x7656537f5311a7,0x5656731a5211a8,
    0x7656733f5311a9,0x4656711a5211aa,0x6656717f5311ab,0x7656933f5311ac,0x5656931a5211ad,0x6656917f5311ae,
    0x4656911a5211af,0x188d65c4c13200,0x4655f0a5a12201,0x1c8d77c5f13202,0x5655f2b5f13203,0x445650a4812204,
    0x465650a5a12205,0x445652a4812206,0x465652a5a12207,0x6455d0a4812208,0x645630a4812209,0x6655d0a5a1220a,
    0x665630a5a1220b,0x445670b4c1320c,0x465672f5f1320d,0x445672f4c1320e,0x665670a5a1220f,0x188d6744812220,
    0x4455f0e4812221,0x188d7744812222,0x5655f2f5f13223,0x445650e4812224,0x465650e5a12225,0x445652e4812226,
    0x465652e5a12227,0x6455d0e4812228,0x645630e4812229,0x6455d2e481222a,0x645632e481222b,0x645670e481222c,
    0x465672b5f1322d,0x645672e481222e,0x465670f5f1322f,0x4455b0b4c13280,0x445610a4812281,0x4455b2f4c13282,
    0x565612f5f13283,0x645650b4c13284,0x665650f5f13285,0x645652f4c13286,0x665652b5f13287,0x6455d0b4c13288,
    0x765632f5f13289,0x6455d2f4c1328a,0x765630b5f1328b,0x445690b4c1328c,0x465692b5f1328d,0x445692f4c1328e,
    0x465690f5f1328f,0x4455b0e48122a0,0x445610e48122a1,0x4655b2f5f132a2,0x445612e48122a3,0x645650f4c132a4,
    0x665650b5f132a5,0x645652b4c132a6,0x665652f5f132a7,0x6655d2f5f132a8,0x745630b4c132a9,0x6655d0b5f132aa,
    0x745632f4c132ab,0x645690e48122ac,0x465692f5f132ad,0x645692e48122ae,0x665690a5a122af,0x1c8d6ccaf23300,
    0x5655f1daf23301,0x4655f3afa32302,0x1c8d7ecaf23303,0x445651ac832304,0x465651afa32305,0x465653afa32306,
    0x445653ac832307,0x44567198c23308,0x465673daf23309,0x4656719af2330a,0x445673d8c2330b,0x6655d3afa3230c,
    0x665633afa3230d,0x645633ac83230e,0x6455d3ac83230f,0x4655f19af23320,0x388d6f4c832321,0x388d7f4c832322,
    0x4655f3daf23323,0x565651efa32324,0x545651ec832325,0x545653ec832326,0x565653efa32327,0x5656739af23328,
    0x745671ec832329,0x745673ec83232a,0x565671daf2332b,0x745631ec83232c,0x7455d1ec83232d,0x7455d3ec83232e,
    0x745633ec83232f,0x44565198c23380,0x565651daf23381,0x5656539af23382,0x445653d8c23383,0x6455b198c23384,
    0x6656119af23385,0x665613daf23386,0x6455b3d8c23387,0x4455d198c23388,0x465633daf23389,0x4656319af2338a,
    0x4455d3d8c2338b,0x64569198c2338c,0x7656939af2338d,0x765691daf2338e,0x645693d8c2338f,0x4656519af233a0,
    0x545651d8c233a1,0x54565398c233a2,0x465653daf233a3,0x64561198c233a4,0x6655b19af233a5,0x6655b3daf233a6,
    0x745613ec8323a7,0x44563198c233a8,0x4655d3daf233a9,0x4655d19af233aa,0x445633d8c233ab,0x665693daf233ac,
    0x545691ec8323ad,0x545693ec8323ae,0x6656919af233af,0x150d69c31c4400,0x4295b1331c4401,0x52d5d3121a5402,
    0x4295d1331c4403,0x150d6ac2184404,0x4295b152184405,0x52d5d3521a5406,0x4295d1731c4407,0x358d78c21a5408,
    0x52d5b3521a5409,0x42d5d1121a540a,0x42d5d1731f540b,0x350d79c31c440c,0x52d5b3121a540d,0x42d5d1521a540e,
    0x5295d3331c440f,0x42965112184420,0x629651331c4421,0x629671331c4422,0x629691331c4423,0x42965152184424,
    0x629651731c4425,0x42967152184426,0x42969152184427,0x52965312184428,0x729653731c4429,0x729673731c442a,
    0x729693731c442b,0x5296535218442c,0x729653331c442d,0x729673331c442e,0x729693331c442f,0x4295f112184480,
    0x42961112184481,0x52d633121a5482,0x529631731c4483,0x5295f1331c4484,0x529611331c4485,0x52d633521a5486,
    0x529631331c4487,0x52d5f3121a5488,0x429613331c4489,0x42d631121a548a,0x429633331c448b,0x52d5f3521a548c,
    0x52d613121a548d,0x42d631521a548e,0x52d631731f548f,0x42d651121a54a0,0x62d651731f54a1,0x52d673121a54a2,
    0x52d693521a54a3,0x42d651521a54a4,0x62d651331f54a5,0x52d673521a54a6,0x52d693121a54a7,0x52d653121a54a8,
    0x72d653331f54a9,0x62d671331f54aa,0x62d691731f54ab,0x52d653521a54ac,0x72d653731f54ad,0x62d671731f54ae,
    0x62d691331f54af,0x1d0d68ca584500,0x4695b11a584501,0x4695d11a584502,0x54d5d33c4f5503,0x4695b17f5c4504,
    0x1d0d6bcf5c4505,0x54d5d37c4f5506,0x4695d15a584507,0x5695d31a584508,0x44d5d17c4f5509,0x398d7bcc4f550a,
    0x54d5b33c4f550b,0x5695d33f5c450c,0x5695d35a58450d,0x54d5b37c4f550e,0x398d79cc4f550f,0x4696511a584520,
    0x6696513f5c4521,0x4696711a584522,0x4696911a584523,0x6696517f5c4524,0x4696515a584525,0x6696917f5c4526,
    0x6696717f5c4527,0x5696731a584528,0x5696931a584529,0x5696531a58452a,0x7696537f5c452b,0x5696935a58452c,
    0x5696735a58452d,0x7696533f5c452e,0x5696535a58452f,0x44d651184a5580,0x64d6517c4f5581,0x74d6737c4f5582,
    0x74d6933c4f5583,0x64d6513c4f5584,0x44d651584a5585,0x74d6937c4f5586,0x74d6733c4f5587,0x44d671184a5588,
    0x64d6917c4f5589,0x54d653184a558a,0x74d6533c4f558b,0x44d691184a558c,0x64d6717c4f558d,0x74d6537c4f558e,
    0x54d653584a558f,0x4695f11a5845a0,0x4696111a5845a1,0x4696311a5845a2,0x44d6337c4f55a3,0x4696115a5845a4,
    0x4695f15a5845a5,0x44d6333c4f55a6,0x4696315a5845a7,0x5696331a5845a8,0x4696333f5c45a9,0x44d5f33c4f55aa,
    0x44d6137c4f55ab,0x54d6317c4f55ac,0x5696335a5845ad,0x44d6133c4f55ae,0x44d5f37c4f55af,0x189128c8542600,
    0x4456b118421601,0x4456d118421602,0x4656d13f531603,0x4456d158421604,0x4656d17f531605,0x1c912bcb762606,
    0x4656b17f531607,0x5296d0a1248608,0x5696d3afac8609,0x4456f11842160a,0x4457111842160b,0x64d6f1d8caf60c,
    0x4457115842160d,0x5296d2a124860e,0x5696d1afac860f,0x4296d0e1248620,0x6696d1efac8621,0x4696f1efac8622,
    0x64571318421623,0x6296f2e1248624,0x7657137f531625,0x4296d2e1248626,0x6696d3efac8627,0x59913cc8dcb628,
    0x6456b318421629,0x6456d31842162a,0x7656d37f53162b,0x6456d35842162c,0x7656d33f53162d,0x59912ec8dcb62e,
    0x7656b33f53162f,0x4296b0a1248680,0x54d713d8caf681,0x64d6d398caf682,0x44573118421683,0x64d6d1d8caf684,
    0x769731efac8685,0x4296b2a1248686,0x569711efac8687,0x52d6d0b135f688,0x529730a1248689,0x729710a124868a,
    0x74d6b1d8caf68b,0x729712a124868c,0x74d6b398caf68d,0x52d6d2f135f68e,0x529732a124868f,0x42d6d0f135f6a0,
    0x6657317f5316a1,0x629710e12486a2,0x5696b3afac86a3,0x629712e12486a4,0x5696b1afac86a5,0x42d6d2b135f6a6,
    0x74d73398caf6a7,0x52d6b0f135f6a8,0x74d711d8caf6a9,0x44d6d198caf6aa,0x469731afac86ab,0x44d6d3d8caf6ac,
    0x469733afac86ad,0x52d6b2b135f6ae,0x74d71398caf6af,0x1d112547c58700,0x4656b11a521701,0x4656d11a521702,
    0x4456d13c431703,0x4456d17c431704,0x4656d15a521705,0x4456b17c431706,0x1d113547c58707,0x64d6f0f4c5f708,
    0x4657111a521709,0x5696d0a5a4870a,0x5296d3a32c870b,0x5296d1a32c870c,0x5696d2a5a4870d,0x4457113c43170e,
    0x64d6f2b4c5f70f,0x4696d0e5a48720,0x6296d1e32c8721,0x7456f33c431722,0x7457133c431723,0x7457137c431724,
    0x6696f2e5a48725,0x6296d3e32c8726,0x4696d2e5a48727,0x6656d31a521728,0x7456d37c431729,0x399127c5d7b72a,
    0x7456b37c43172b,0x7456b33c43172c,0x399135c5d7b72d,0x7456d33c43172e,0x6656d35a52172f,0x44d6d0f4c5f780,
    0x72d731d23af781,0x74d710b4c5f782,0x5296b3a32c8783,0x5296b1a32c8784,0x669712e5a48785,0x469732e5a48786,
    0x44d6d2b4c5f787,0x42d6d1923af788,0x429731a32c8789,0x54d6b0f4c5f78a,0x629711a32c878b,0x72d713923af78c,
    0x54d6b2b4c5f78d,0x6657335a52178e,0x42d6d3d23af78f,0x4696b0a5a487a0,0x529713e32c87a1,0x62d6d3923af7a2,
    0x64d732b4c5f7a3,0x64d730f4c5f7a4,0x62d6d1d23af7a5,0x529711e32c87a6,0x4696b2a5a487a7,0x64d710f4c5f7a8,
    0x72d6b1d23af7a9,0x54d6d0b4c5f7aa,0x569730a5a487ab,0x569732a5a487ac,0x54d6d2f4c5f7ad,0x72d6b3923af7ae,
    0x64d712b4c5f7af,0x150d65c134c800,0x429650a1248801,0x6295d0a1248802,0x429670b134c803,0x42d5f0a125a804,
    0x42d650a125a805,0x629630a1248806,0x62d672a125a807,0x150d77c134c808,0x429652a1248809,0x62d5d0a125a80a,
    0x429672f134c80b,0x5295f2b134c80c,0x42d652a125a80d,0x62d630a125a80e,0x62d670a125a80f,0x42d5b0e125a820,
    0x629650b134c821,0x6295d0b134c822,0x429690b134c823,0x42d610e125a824,0x62d650f135f825,0x729630f134c826,
    0x42d692b135f827,0x4295b2f134c828,0x629652f134c829,0x6295d2f134c82a,0x429692f134c82b,0x529612b134c82c,
    0x62d652b135f82d,0x729632b134c82e,0x62d690e125a82f,0x158d674125a880,0x429650e1248881,0x62d5d2e125a882,
    0x429670f134c883,0x42d5f0e125a884,0x42d650e125a885,0x62d632e125a886,0x42d672b135f887,0x150d75c134c888,
    0x429652e1248889,0x62d5d0e125a88a,0x429672b134c88b,0x5295f2f134c88c,0x42d652e125a88d,0x62d630e125a88e,
    0x62d670e125a88f,0x42d5b0a125a8a0,0x629650f134c8a1,0x6295d0f134c8a2,0x429690f134c8a3,0x529610b134c8a4,
    0x62d650b135f8a5,0x729630b134c8a6,0x62d692a125a8a7,0x4295b2b134c8a8,0x629652b134c8a9,0x6295d2b134c8aa,
    0x429692b134c8ab,0x529612f134c8ac,0x62d652f135f8ad,0x729632f134c8ae,0x62d690a125a8af,0x151128c4285900,
    0x4296d152184901,0x5456d0a4812902,0x4296f152184903,0x4296b112184904,0x42d6d1731f5905,0x54d6d3ac8fa906,
    0x42971152184907,0x4296d112184908,0x1c9137c7b26909,0x6696f39af8c90a,0x5456d2a481290b,0x42d6d1331f590c,
    0x4296b15218490d,0x4297111218490e,0x54d6d1ac8fa90f,0x4456b0a4812920,0x6696d1daf8c921,0x5656d0b5f13922,
    0x665712b5f13923,0x54d713ec8fa924,0x42973152184925,0x545730a4812926,0x64d6b3ec8fa927,0x6696d39af8c928,
    0x4656b2f5f13929,0x745710a481292a,0x5656d2f5f1392b,0x74d733ec8fa92c,0x5697119af8c92d,0x7696b1daf8c92e,
    0x545732a481292f,0x4456d0e4812980,0x7656f2f5f13981,0x38912745824982,0x6296d352184983,0x64d6d1ec8fa984,
    0x62971352184985,0x72d6b3731f5986,0x72d6d3331f5987,0x6456f0e4812988,0x4456d2e4812989,0x6296d31218498a,
    0x3891374582498b,0x72d713331f598c,0x64d6d3ec8fa98d,0x72d6d3731f598e,0x72d6b3331f598f,0x4656d0f5f139a0,
    0x765712f5f139a1,0x5456b0e48129a2,0x4696d3daf8c9a3,0x445730e48129a4,0x54d6b1ac8fa9a5,0x769711daf8c9a6,
    0x765730b5f139a7,0x645710e48129a8,0x4656d2b5f139a9,0x4696d19af8c9aa,0x5456b2e48129ab,0x5696b3daf8c9ac,
    0x445732e48129ad,0x765732f5f139ae,0x7697139af8c9af,0x1d0d6545a48a00,0x469650a5a48a01,0x6695d0a5a48a02,
    0x669670a5a48a03,0x44d650a485aa04,0x54d5f0f4c5fa05,0x64d672a485aa06,0x669630a5a48a07,0x6695d2a5a48a08,
    0x669672a5a48a09,0x1d0d7545a48a0a,0x469652a5a48a0b,0x64d670a485aa0c,0x669632a5a48a0d,0x44d652a485aa0e,
    0x54d5f2b4c5fa0f,0x44d5b0f4c5fa20,0x669650b5f4ca21,0x64d5d2b4c5fa22,0x669690a5a48a23,0x64d650f4c5fa24,
    0x469610a5a48a25,0x44d692b4c5fa26,0x769630f5f4ca27,0x64d5d0f4c5fa28,0x669692a5a48a29,0x44d5b2b4c5fa2a,
    0x669652f5f4ca2b,0x44d690f4c5fa2c,0x769632b5f4ca2d,0x64d652b4c5fa2e,0x469612a5a48a2f,0x4695b0f5f4ca80,
    0x669650f5f4ca81,0x6695d0f5f4ca82,0x469690f5f4ca83,0x64d650b4c5fa84,0x54d610f4c5fa85,0x64d692a485aa86,
    0x74d632b4c5fa87,0x6695d2b5f4ca88,0x669692e5a48a89,0x4695b2e5a48a8a,0x669652b5f4ca8b,0x64d690a485aa8c,
    0x74d630f4c5fa8d,0x64d652f4c5fa8e,0x54d612b4c5fa8f,0x198d67c4c5faa0,0x469650e5a48aa1,0x6695d0e5a48aa2,
    0x469670f5f4caa3,0x44d650e485aaa4,0x44d5f0e485aaa5,0x44d672b4c5faa6,0x669630e5a48aa7,0x6695d2e5a48aa8,
    0x669672e5a48aa9,0x198d75c4c5faaa,0x469652e5a48aab,0x44d670f4c5faac,0x669632e5a48aad,0x44d652e485aaae,
    0x4695f2e5a48aaf,0x1d1128cc785b00,0x4696d15a584b01,0x5656d0a5a12b02,0x72d6f1a32fab03,0x44d6d17c4f5b04,
    0x4696b11a584b05,0x4697115a584b06,0x52d6d3a32fab07,0x4696f11a584b08,0x5656d2a5a12b09,0x4696d11a584b0a,
    0x15113ec468db0b,0x52d6d1a32fab0c,0x4697111a584b0d,0x4696b15a584b0e,0x44d6d13c4f5b0f,0x4456b0b4c13b20,
    0x6296d1d238cb21,0x5456d0b4c13b22,0x765712a5a12b23,0x72d731e32fab24,0x52d713e32fab25,0x62d6b3e32fab26,
    0x54d7333c4f5b27,0x765710a5a12b28,0x5456d2f4c13b29,0x6296d39238cb2a,0x4456b2f4c13b2b,0x54d7337c4f5b2c,
    0x7296b1d238cb2d,0x5297119238cb2e,0x72d733e32fab2f,0x4456d0f4c13b80,0x745712f4c13b81,0x5656b0e5a12b82,
    0x4296d3d238cb83,0x52d6b1a32fab84,0x729731d238cb85,0x6697335a584b86,0x62d711a32fab87,0x4296d19238cb88,
    0x5656b2e5a12b89,0x745710b4c13b8a,0x4456d2b4c13b8b,0x7297139238cb8c,0x6697331a584b8d,0x465732e5a12b8e,
    0x5296b3d238cb8f,0x4656d0e5a12ba0,0x42d6f3e32faba1,0x75913f464bcba2,0x6696d35a584ba3,0x74d7137c4f5ba4,
    0x62d6d1e32faba5,0x74d6d33c4f5ba6,0x74d6b37c4f5ba7,0x6696d31a584ba8,0x799139cd5b7ba9,0x74d6f33c4f5baa,
    0x4656d2e5a12bab,0x74d6b33c4f5bac,0x74d6d37c4f5bad,0x62d6d3e32fabae,0x74d7133c4f5baf,0x158d6d432fac00,
    0x429651a32c8c01,0x629671a32c8c02,0x6295d1a32c8c03,0x42d5f1a32fac04,0x42d651a32fac05,0x62d673a32fac06,
    0x629631a32c8c07,0x52d5f3923afc08,0x42d653a32fac09,0x62d671a32fac0a,0x62d631a32fac0b,0x150d7ec238cc0c,
    0x429653a32c8c0d,0x429673d238cc0e,0x62d5d1a32fac0f,0x4296519238cc20,0x6295b1a32c8c21,0x4295d19238cc22,
    0x429691a32c8c23,0x52d651d23afc24,0x629611a32c8c25,0x529631d238cc26,0x52d693e32fac27,0x52d653923afc28,
    0x72d613e32fac29,0x5296339238cc2a,0x72d691d23afc2b,0x429653d238cc2c,0x72d5b3e32fac2d,0x4295d3d238cc2e,
    0x629693d238cc2f,0x4295f19238cc80,0x52d651e32fac81,0x72d673e32fac82,0x72d633e32fac83,0x358d6ec23afc84,
    0x529651e32c8c85,0x529671d238cc86,0x72d5d3e32fac87,0x358d7f432fac88,0x529653e32c8c89,0x5296739238cc8a,
    0x72d5d1e32fac8b,0x52d5f3e32fac8c,0x52d653e32fac8d,0x52d671d23afc8e,0x72d631e32fac8f,0x42d651923afca0,
    0x62d611a32faca1,0x4296319238cca2,0x42d693a32faca3,0x529651d238cca4,0x62d5b1a32faca5,0x5295d1d238cca6,
    0x729691d238cca7,0x5296539238cca8,0x7295b39238cca9,0x5295d39238ccaa,0x7296939238ccab,0x42d653d23afcac,
    0x629613d238ccad,0x429633d238ccae,0x42d691a32facaf,0x151129c62d5d00,0x4296d1731c4d01,0x4296f1731c4d02,
    0x5456d1ac832d03,0x4296b1331c4d04,0x42d6d1521a5d05,0x429711731c4d06,0x54d6d2a485ad07,0x42d6d1121a5d08,
    0x4296b1731c4d09,0x54d6d0a485ad0a,0x429711331c4d0b,0x4296d1331c4d0c,0x1c913eccb46d0d,0x5456d3ac832d0e,
    0x4296f1331c4d0f,0x4696d0f5f4cd20,0x5656b19af23d21,0x4656d19af23d22,0x645713ac832d23,0x44d730e485ad24,
    0x769712f5f4cd25,0x62d733121a5d26,0x5696b2b5f4cd27,0x64d710e485ad28,0x629731331c4d29,0x54d6b0e485ad2a,
    0x62d733521a5d2b,0x5656b3daf23d2c,0x4696d2b5f4cd2d,0x765711daf23d2e,0x4656d3daf23d2f,0x44d6d0e485ad80,
    0x62d713521a5d81,0x62d6d3121a5d82,0x7296b3331c4d83,0x6456d1ec832d84,0x4656f3daf23d85,0x7296d3731c4d86,
    0x751139c62d5d87,0x62d6f3121a5d88,0x6456d3ec832d89,0x559138c42c7d8a,0x7296d3331c4d8b,0x62d713121a5d8c,
    0x44d6d2e485ad8d,0x62d6b3121a5d8e,0x62d6d3521a5d8f,0x4696b0b5f4cda0,0x745731ec832da1,0x669710f5f4cda2,
    0x5657319af23da3,0x565713daf23da4,0x6656d1daf23da5,0x6456b1ec832da6,0x5696d2f5f4cda7,0x6656d39af23da8,
    0x5657119af23da9,0x5696d0b5f4cdaa,0x6456b3ec832dab,0x745733ec832dac,0x44d6b2a485adad,0x565733daf23dae,
    0x669712b5f4cdaf,0x151125c265de00,0x4696d17f5c4e01,0x72d6f0a125ae02,0x5656d1afa32e03,0x44d6d1584a5e04,
    0x44d6b1184a5e05,0x52d6d2a125ae06,0x4697117f5c4e07,0x52d6d0a125ae08,0x44d711584a5e09,0x44d6d1184a5e0a,
    0x4696b17f5c4e0b,0x6296f2b134ce0c,0x5656d3afa32e0d,0x151137c265de0e,0x4696d13f5c4e0f,0x4296d0f134ce20,
    0x5456b198c23e21,0x4456d198c23e22,0x665713afa32e23,0x729712f134ce24,0x42d730e125ae25,0x5296b2b134ce26,
    0x729732f134ce27,0x52d6b0e125ae28,0x729730b134ce29,0x62d710e125ae2a,0x42d732e125ae2b,0x4456d3d8c23e2c,
    0x665711afa32e2d,0x4296d2b134ce2e,0x5456b3d8c23e2f,0x4296b0b134ce80,0x629730f134ce81,0x72d710a125ae82,
    0x54573198c23e83,0x6456d1d8c23e84,0x545713d8c23e85,0x5296d2f134ce86,0x6656b1efa32e87,0x5296d0b134ce88,
    0x6656b3efa32e89,0x6456d398c23e8a,0x54571198c23e8b,0x629712b134ce8c,0x52d730a125ae8d,0x4296b2f134ce8e,
    0x629732b134ce8f,0x42d6d0e125aea0,0x7697137f5c4ea1,0x64d6d3184a5ea2,0x7696b33f5c4ea3,0x7296f2f134cea4,
    0x6656d1efa32ea5,0x7d1139cb7d5ea6,0x7696d37f5c4ea7,0x3591274247cea8,0x7696d33f5c4ea9,0x62d6f0e125aeaa,
    0x6656d3efa32eab,0x64d6d3584a5eac,0x64d6b3184a5ead,0x42d6d2e125aeae,0x7697133f5c4eaf,0x1d0d6d4fac8f00,
    0x469651afac8f01,0x669671afac8f02,0x6695d1afac8f03,0x44d651ac8faf04,0x54d5f1d8caff05,0x669631afac8f06,
    0x64d673ac8faf07,0x64d671ac8faf08,0x669633afac8f09,0x54d5f398caff0a,0x44d653ac8faf0b,0x6695d3afac8f0c,
    0x669673afac8f0d,0x469653afac8f0e,0x1d0d7d4fac8f0f,0x4696519af8cf20,0x74d5b1d8caff21,0x54d5d398caff22,
    0x469691afac8f23,0x669611afac8f24,0x54d651d8caff25,0x54d693ec8faf26,0x569631daf8cf27,0x5696339af8cf28,
    0x74d691d8caff29,0x54d65398caff2a,0x74d613ec8faf2b,0x469693afac8f2c,0x54d5d1d8caff2d,0x74d5b3ec8faf2e,
    0x469653daf8cf2f,0x44d65198caff80,0x74d611d8caff81,0x54d63398caff82,0x44d693ac8faf83,0x7695b1efac8f84,
    0x569651daf8cf85,0x569691efac8f86,0x5695d1daf8cf87,0x5695d39af8cf88,0x7696939af8cf89,0x5696539af8cf8a,
    0x7695b39af8cf8b,0x44d691ac8faf8c,0x54d631d8caff8d,0x74d61398caff8e,0x44d653d8caff8f,0x5695f1efac8fa0,
    0x54d651ec8fafa1,0x74d673ec8fafa2,0x769631efac8fa3,0x569651efac8fa4,0x398d6ec8caffa5,0x7695d1efac8fa6,
    0x769671efac8fa7,0x5696739af8cfa8,0x7695d3efac8fa9,0x398d7f4c8fafaa,0x569653efac8fab,0x769633efac8fac,
    0x54d671d8caffad,0x54d653ec8fafae,0x54d5f3ec8fafaf]

theorem row9_11 : row9 packed9 18 72 matches9_11 = true := by decide +kernel

end Audit43.Binary.Eight.Links
end

-- LinksRows9_3
/-! Explicit witnesses for all nonzero extensions of a pair of equations. -/
noncomputable section
namespace Audit43.Binary.Eight.Links

set_option maxRecDepth 20000
set_option maxHeartbeats 5000000

def matches9_12 : List ℕ :=
  [0x18839118421001,0x2ac5b2e8521002,0x2ac5b1eb431003,0x2785a9ca271004,0x2745aaec341005,0x2b85bbcd571006,
    0x2d45baa9741007,0x18889111842008,0x1d089a33ca2009,0x18889177a6200a,0x15088a1b48200b,0x15888b154c200c,
    0x1c88931fc4200d,0x1c889379e6200e,0x1c889339c6200f,0x1c8472eb712020,0x3c8471e8532021,0x1ec6739d513022,
    0x28525118421023,0x28537118421024,0x38537139431025,0x2a53731f621026,0x3a53737c731027,0x3a539335a31028,
    0x3a539334a31029,0x3a539336a3102a,0x2a539357b2102b,0x3853917c93102c,0x3853917d93102d,0x2853915f92102e,
    0x2853911f82102f,0x188a30ac124040,0x1894111a142041,0x388a32ae524042,0x3894115e342043,0x188a31a8164044,
    0x18941138162045,0x3894117c362046,0x388a33aa564047,0x2855b118421048,0x2855b119421049,0x2855b11a42104a,
    0x2855b11b42104b,0x3855b15f52104c,0x3855b17b53104d,0x2855b13b43104e,0x3855b17853104f,0x1c8a30eb324060,
    0x1c94131d542061,0x3c8a32ef724062,0x3c94135f742063,0x3c94133b562064,0x3c8a31ed364065,0x1c8a33ed764066,
    0x1c94137b762067,0x2a55b37c731068,0x3a55b33e631069,0x3a55b33c63106a,0x3a55b33d63106b,0x2a55b31e62106c,
    0x2a55b31f62106d,0x2a55b31c62106e,0x3a55b35e72106f,0x188af2a1824080,0x18943111842081,0x388af2a5824082,
    0x38943113842083,0x2855d114821084,0x2855d154921085,0x3855d115821086,0x2a55d354b21087,0x188af1a1c64088,
    0x18943171a62089,0x3894313386208a,0x388af3a586408b,0x3a55d335a3108c,0x2855d17493108d,0x3855d17593108e,
    0x3855d13583108f,0x188af2a38240a0,0x189431158420a1,0x388af2a78240a2,0x389431178420a3,0x2855d1168210a4,
    0x2855d1569210a5,0x2a55d316a210a6,0x3855d1579210a7,0x3c943335c620a8,0x3c8af3e3a640a9,0x188af1a7c640aa,
    0x18943177a620ab,0x3855d1769310ac,0x3855d1368310ad,0x2855d1378310ae,0x2855d1779310af,0x1c8af2eba240c0,
    0x1c94331dc420c1,0x3c8af2efa240c2,0x3c94331fc420c3,0x3a55d31fa210c4,0x3a55d35eb210c5,0x2a55d31ea210c6,
    0x3855d15c9210c7,0x3a55d33fa310c8,0x2855d17d9310c9,0x3855d17c9310ca,0x2a55d33ea310cb,0x1c8af1efe640cc,
    0x1c94337fe620cd,0x38943179a620ce,0x388af1a9c640cf,0x1c8af2e9a240e0,0x1c943319c420e1,0x388af2af8240e2,
    0x3894311f8420e3,0x3a55d31da210e4,0x2855d15f9210e5,0x3855d11f8210e6,0x2a55d35db210e7,0x2a55d37cb310e8,
    0x2a55d33da310e9,0x3a55d33ca310ea,0x2855d17e9310eb,0x3c943339c620ec,0x3c8af3e9a640ed,0x1c8af1e9e640ee,
    0x1c943379e620ef,0x150a28c9214200,0x15140a19412201,0x150a2ac8614202,0x15140a58612203,0x350a29ce254204,
    0x35140a3e432205,0x35140a79632206,0x350a2bc9654207,0x3315aa7f351208,0x2315aa19241209,0x3315aa3f25120a,
    0x2315aa1d24120b,0x2315aa5f34120c,0x3315aa7d35120d,0x3315aa3d25120e,0x2315aa1f24120f,0x1d0a38c8314220,
    0x1d141a18512221,0x1d0a3ac9714222,0x1d141a59712223,0x3d141a38532224,0x3d0a39c8354225,0x3d0a3bcb754226,
    0x3d141a7d732227,0x3b15ba3f651228,0x2b15ba19641229,0x3b15ba3a65122a,0x3b15ba3b65122b,0x3b15ba3965122c,
    0x2b15ba1f64122d,0x2b15ba1a64122e,0x3b15ba7975122f,0x44575118421240,0x44577118421241,0x44579118421242,
    0x7457917b531243,0x42d78b1a261244,0x72978a7d351245,0x44d7991c461246,0x76979a39651247,0x4457b118421248,
    0x7697ba39651249,0x7457b17b53124a,0x4297aa1d24124b,0x42d7ab1a26124c,0x4657b31f62124d,0x6657b37c73124e,
    0x7657b33c63124f,0x4457d118421260,0x6457d17b531261,0x4457f118421262,0x44581118421263,0x44583118421264,
    0x74583139431265,0x4658331f621266,0x7658337c731267,0x44585118421268,0x44585119421269,0x4458511a42126a,
    0x6458517b53126b,0x4658531e62126c,0x4658531f62126d,0x6658533c63126e,0x7658537c73126f,0x44587118421280,
    0x44589118421281,0x54587119421282,0x54589119421283,0x4458b118421284,0x4658b35a721285,0x5458b119421286,
    0x4458b158521287,0x6458b138431288,0x7458b179531289,0x6458b17853128a,0x7458b13943128b,0x7458717953128c,
    0x7458917953128d,0x7458913943128e,0x7458713943128f,0x4458711a4212a0,0x4458911a4212a1,0x4458715a5212a2,
    0x4458915a5212a3,0x4458b11a4212a4,0x4658b3587212a5,0x5458b11b4212a6,0x4458b15a5212a7,0x6458b17b5312a8,
    0x7458b13a4312a9,0x6458b13b4312aa,0x7658b3797312ab,0x6458917b5312ac,0x6458717b5312ad,0x6458713b4312ae,
    0x6458913b4312af,0x4658731c6212c0,0x4658931c6212c1,0x4458715d5212c2,0x4458915d5212c3,0x5658b31d6212c4,
    0x4658b35d7212c5,0x4658b31c6212c6,0x4458b15d5212c7,0x7658733c6312c8,0x7658933c6312c9,0x6658933d6312ca,
    0x6658733d6312cb,0x6458b13c4312cc,0x7458b17c5312cd,0x6658b37c7312ce,0x7658b33c6312cf,0x4658731e6212e0,
    0x4658931e6212e1,0x5658731f6212e2,0x5658931f6212e3,0x5658b31f6212e4,0x5458b15e5212e5,0x4658b31e6212e6,
    0x5658b35e7212e7,0x6658933e6312e8,0x6658733e6312e9,0x6458713f4312ea,0x6458913f4312eb,0x6658b37f7312ec,
    0x7658b33f6312ed,0x6458b13f4312ee,0x7458b17f5312ef,0x150469ca162400,0x35846aee352401,0x33136a7d351402,
    0x33136a59341403,0x17066a9c143404,0x23524b1a261405,0x23536b1a261406,0x33536b78371407,0x23538b142a1408,
    0x23138a15281409,0x33138a7c39140a,0x23538b3e2b140b,0x33138a7639140c,0x33138a5738140d,0x23138a3f29140e,
    0x33538b5d3a140f,0x44d7d91c461420,0x6697da39651421,0x66983a39651422,0x76983a5d741423,0x44d8391c461424,
    0x74d8393e471425,0x44d7f91c461426,0x44d8191c461427,0x66985a39651428,0x46985a19641429,0x74d8593e47142a,
    0x64d8595e56142b,0x44d8591c46142c,0x44d8591d46142d,0x64d8595a56142e,0x54d8597b57142f,0x198a38ad134440,
    0x1994191b152441,0x3994195e352442,0x398a3aae534443,0x198a39af174444,0x1994193f172445,0x398a3ba9574446,
    0x39941979372447,0x2955b918461448,0x3955b95e561449,0x3955b97d57144a,0x2955b91f46144b,0x2955b91c46144c,
    0x2955b91d46144d,0x2955b93f47144e,0x2955b93e47144f,0x4458d118421460,0x4458f118421461,0x62d8eb5c361462,
    0x62d8cb5c361463,0x6698fa39651464,0x6698da39651465,0x6458f17b531466,0x6458d17b531467,0x44591118421468,
    0x46991a19641469,0x4459111a42146a,0x62d90b5836146b,0x42d90b1a26146c,0x6459117b53146d,0x46991a1a64146e,
    0x52d90b7837146f,0x44593118421480,0x64593158521481,0x54593119421482,0x74593159521483,0x44595118421484,
    0x44597118421485,0x54595119421486,0x54597119421487,0x44593138431488,0x64593178531489,0x7459317953148a,
    0x5459313943148b,0x6459517853148c,0x6459717853148d,0x5459713943148e,0x5459513943148f,0x4459311a4214a0,
    0x6459315a5214a1,0x5459311b4214a2,0x7459315b5214a3,0x4459511a4214a4,0x4459711a4214a5,0x5459511b4214a6,
    0x5459711b4214a7,0x7459317a5314a8,0x5459313a4314a9,0x4459313b4314aa,0x6459317b5314ab,0x5459713a4314ac,
    0x5459513a4314ad,0x6459517b5314ae,0x6459717b5314af,0x4459311c4214c0,0x6459315d5214c1,0x5459311d4214c2,
    0x7459315c5214c3,0x6459515d5214c4,0x6459715d5214c5,0x5459511d4214c6,0x5459711d4214c7,0x4459513c4314c8,
    0x4459713c4314c9,0x7459717c5314ca,0x7459517c5314cb,0x4459313c4314cc,0x6459317d5314cd,0x7459317c5314ce,
    0x5459313d4314cf,0x4459311e4214e0,0x6459315f5214e1,0x5459311f4214e2,0x7459315e5214e3,0x6459515f5214e4,
    0x6459715f5214e5,0x5459511f4214e6,0x5459711f4214e7,0x7459717f5314e8,0x7459517f5314e9,0x4459513f4314ea,
    0x4459713f4314eb,0x7459317f5314ec,0x5459313e4314ed,0x4459313f4314ee,0x6459317e5314ef,0x158a28ee234600,
    0x15940b1e452601,0x35940b5b652602,0x358a2aed634603,0x358a29ea274604,0x35940b3c472605,0x158a2bec674606,
    0x15940b7a672607,0x2355ab18261608,0x3355ab3b271609,0x2355ab1e26160a,0x3355ab5836160b,0x2355ab1a26160c,
    0x2355ab1b26160d,0x2355ab7837160e,0x2355ab7937160f,0x4658d31f621620,0x4658f31f621621,0x64d8f95a561622,
    0x64d8d95a561623,0x6658f33c631624,0x6658d33c631625,0x6298ea7d351626,0x6298ca7d351627,0x44d91918461628,
    0x5659137c731629,0x6659133c63162a,0x42990a1d24162b,0x44d9191c46162c,0x4659131f62162d,0x54d9193e47162e,
    0x42990a1f24162f,0x42d7cb1a261640,0x6297ca7d351641,0x62982a7d351642,0x72982a59341643,0x42d7eb1a261644,
    0x42d80b1a261645,0x42d82b1a261646,0x72d82b78371647,0x72984a59341648,0x72d84b78371649,0x42d84b1e26164a,
    0x62984a7d35164b,0x42d84b1a26164c,0x52d84b3b27164d,0x62d84b5c36164e,0x42984a1f24164f,0x1d047bcc762660,
    0x39847aa9652661,0x3b137a39651662,0x3b137a5d741663,0x2953791c461664,0x3953793e471665,0x1f067a98543666,
    0x2952591c461667,0x295399749b1668,0x395399549a1669,0x2b139a1ca8166a,0x2b139a7cb9166b,0x3b139a3fa9166c,
    0x3b139a3ea9166d,0x2b139a76b9166e,0x3b139a57b8166f,0x4659331c621680,0x6659335d721681,0x5659331d621682,
    0x7659335c721683,0x5659531d621684,0x5659731d621685,0x4659531c621686,0x4659731c621687,0x4659537c731688,
    0x4659737c731689,0x7659733c63168a,0x7659533c63168b,0x7659333c63168c,0x5659337d73168d,0x4659337c73168e,
    0x6659333d63168f,0x4659331e6216a0,0x6659335f7216a1,0x5659331f6216a2,0x7659335e7216a3,0x5659531f6216a4,
    0x5659731f6216a5,0x4659531e6216a6,0x4659731e6216a7,0x7659733f6316a8,0x7659533f6316a9,0x4659537f7316aa,
    0x4659737f7316ab,0x4659337f7316ac,0x6659333e6316ad,0x7659333f6316ae,0x5659337e7316af,0x4659331a6216c0,
    0x6659335a7216c1,0x5659331b6216c2,0x7659335b7216c3,0x7659535b7216c4,0x7659735b7216c5,0x4659531a6216c6,
    0x4659731a6216c7,0x7659333a6316c8,0x5659337a7316c9,0x4659337b7316ca,0x6659333b6316cb,0x4659537b7316cc,
    0x4659737b7316cd,0x7659733a6316ce,0x7659533a6316cf,0x465933186216e0,0x665933587216e1,0x565933196216e2,
    0x765933597216e3,0x565953196216e4,0x565973196216e5,0x665953587216e6,0x665973587216e7,0x465933787316e8,
    0x665933386316e9,0x765933396316ea,0x565933797316eb,0x565973797316ec,0x565953797316ed,0x665953386316ee,
    0x665973386316ef,0x150ae9c1284800,0x15142a11482801,0x2315ca14281802,0x2315ca34291803,0x350ae9c5284804,
    0x35142a13482805,0x3315ca15281806,0x2355cb342b1807,0x158aeae16e4808,0x15942b716e2809,0x3355cb553a180a,
    0x2315ca7439180b,0x35142a5368280c,0x350aebc568480d,0x2355cb743b180e,0x3315ca5538180f,0x42992a18241820,
    0x62992a38251821,0x42994a18241822,0x42996a18241823,0x52992a19241824,0x72992a39251825,0x52994a19241826,
    0x52996a19241827,0x42992a58341828,0x62992a78351829,0x62994a7835182a,0x62996a7835182b,0x72992a7935182c,
    0x52992a5934182d,0x52996a5934182e,0x52994a5934182f,0x42d86b1a261840,0x42d88b1a261841,0x4298aa18241842,
    0x5298aa39251843,0x52986a19241844,0x52988a19241845,0x42d8ab1a261846,0x52d8ab3b271847,0x6298aa58341848,
    0x72d8ab7a371849,0x72d86b5a36184a,0x72d88b5a36184b,0x6298aa7835184c,0x7298aa5934184d,0x72988a5934184e,
    0x72986a5934184f,0x42d92b1c261860,0x62d92b3d271861,0x52d94b1d261862,0x52d96b1d261863,0x52d92b1d261864,
    0x72d92b3c271865,0x62d94b3d271866,0x62d96b3d271867,0x42d94b7c371868,0x42d96b7c371869,0x72d92b5c36186a,
    0x52d92b7d37186b,0x72d96b5c36186c,0x72d94b5c36186d,0x42d92b7c37186e,0x62d92b5d36186f,0x198afba18a4880,
    0x199439118c2881,0x3955d9158a1882,0x2b15da74b91883,0x3b15da15a81884,0x3b15da75b91885,0x3d0afbc5a84886,
    0x3d143a13c82887,0x198afaa18e4888,0x199439318e2889,0x2b15da54b8188a,0x2b15da34a9188b,0x3b15da35a9188c,
    0x2955d9549a188d,0x3d143a33ca288e,0x3d0afac5ac488f,0x46993a186418a0,0x66993a787518a1,0x66995a787518a2,
    0x66997a787518a3,0x56995a196418a4,0x56997a196418a5,0x56993a196418a6,0x76993a797518a7,0x46993a587418a8,
    0x66993a386518a9,0x46995a587418aa,0x46997a587418ab,0x76997a396518ac,0x76995a396518ad,0x76993a396518ae,
    0x56993a597418af,0x44d9391c4618c0,0x64d9397d5718c1,0x54d9591d4618c2,0x54d9791d4618c3,0x44d9591c4618c4,
    0x44d9791c4618c5,0x54d9391d4618c6,0x74d9397c5718c7,0x64d9595d5618c8,0x64d9795d5618c9,0x74d9395c5618ca,
    0x54d9393d4718cb,0x44d9393c4718cc,0x64d9395d5618cd,0x54d9793d4718ce,0x54d9593d4718cf,0x54d8797b5718e0,
    0x54d8997b5718e1,0x54d8b91b4618e2,0x5698ba797518e3,0x5698ba196418e4,0x54d8b97b5718e5,0x56987a196418e6,
    0x56989a196418e7,0x6698ba587418e8,0x7698ba396518e9,0x76987a396518ea,0x76989a396518eb,0x66989a386518ec,
    0x66987a386518ed,0x6698ba386518ee,0x74d8b95a5618ef,0x158ae9eb2a4a00,0x15942b1d4c2a01,0x3355cb1f2a1a02,
    0x2315ca3d291a03,0x350ae9cd284a04,0x35142a1b482a05,0x3315ca1d281a06,0x3315ca3c291a07,0x2315ca5c381a08,
    0x2315ca7d391a09,0x150aeacd6c4a0a,0x15142a7b6a2a0b,0x2355cb7f3b1a0c,0x2355cb5e3a1a0d,0x35142a796a2a0e,
    0x350aeac96c4a0f,0x42992a1c241a20,0x62992a3d251a21,0x62994a3d251a22,0x62996a3d251a23,0x52992a1d241a24,
    0x72992a3c251a25,0x52994a1d241a26,0x52996a1d241a27,0x62994a7d351a28,0x62996a7d351a29,0x42992a5c341a2a,
    0x62992a7d351a2b,0x72996a7c351a2c,0x72994a7c351a2d,0x72992a7c351a2e,0x52992a5d341a2f,0x52986a3c251a40,
    0x52988a3c251a41,0x4298aa1c241a42,0x5298aa3c251a43,0x52986a1d241a44,0x52988a1d241a45,0x5298aa1d241a46,
    0x4298aa3d251a47,0x72d86b5c361a48,0x72d88b5c361a49,0x6298aa5c341a4a,0x72d8ab7d371a4b,0x62988a7d351a4c,
    0x62986a7d351a4d,0x6298aa7d351a4e,0x72d8ab5c361a4f,0x42d92b1a261a60,0x62d92b3a271a61,0x72d94b3b271a62,
    0x72d96b3b271a63,0x52d92b1b261a64,0x72d92b3b271a65,0x42d94b1a261a66,0x42d96b1a261a67,0x72d92b5a361a68,
    0x52d92b7a371a69,0x62d94b5b361a6a,0x62d96b5b361a6b,0x42d92b7b371a6c,0x62d92b5b361a6d,0x52d96b7a371a6e,
    0x52d94b7a371a6f,0x46993a1c641a80,0x66993a7d751a81,0x46995a1c641a82,0x46997a1c641a83,0x76995a7c751a84,
    0x76997a7c751a85,0x56993a1d641a86,0x76993a7c751a87,0x46995a5c741a88,0x46997a5c741a89,0x46993a5c741a8a,
    0x66993a3d651a8b,0x76993a3c651a8c,0x56993a5d741a8d,0x56997a5d741a8e,0x56995a5d741a8f,0x1d0afbc9a84aa0,
    0x1d143a19c82aa1,0x3955d91f8a1aa2,0x3955d97e9b1aa3,0x2955d91e8a1aa4,0x2955d97f9b1aa5,0x398afbaf8a4aa6,
    0x3994391f8c2aa7,0x3955d95f9a1aa8,0x3955d93e8b1aa9,0x198af9abca4aaa,0x1994395dac2aab,0x3994393d8e2aac,
    0x398afaab8e4aad,0x2955d93f8b1aae,0x3b15da5db81aaf,0x44d8791c461ac0,0x44d8991c461ac1,0x4698ba1c641ac2,
    0x44d8b97d571ac3,0x44d8b91c461ac4,0x4698ba7d751ac5,0x44d8797d571ac6,0x44d8997d571ac7,0x66987a5c741ac8,
    0x66989a5c741ac9,0x6698ba5c741aca,0x74d8b93d471acb,0x6698ba3d651acc,0x7698ba5d741acd,0x76989a5d741ace,
    0x76987a5d741acf,0x44d9391a461ae0,0x64d9397a571ae1,0x74d9597b571ae2,0x74d9797b571ae3,0x64d9597a571ae4,
    0x64d9797a571ae5,0x54d9391b461ae6,0x74d9397b571ae7,0x74d9395a561ae8,0x54d9393a471ae9,0x64d9595b561aea,
    0x64d9795b561aeb,0x74d9795a561aec,0x74d9595a561aed,0x44d9393b471aee,0x64d9395b561aef,0x158ae9e32a4c00,
    0x15942b154c2c01,0x2315ca16281c02,0x3355cb372b1c03,0x358ae8e72e4c04,0x35942b374e2c05,0x2355cb162a1c06,
    0x2355cb362b1c07,0x35942b756e2c08,0x358aeae36e4c09,0x3315ca76391c0a,0x2355cb573a1c0b,0x150aeac76c4c0c,
    0x15142a776a2c0d,0x2315ca57381c0e,0x2315ca77391c0f,0x42992a1a241c20,0x62992a3a251c21,0x62994a3a251c22,
    0x62996a3a251c23,0x52992a1b241c24,0x72992a3b251c25,0x52994a1b241c26,0x52996a1b241c27,0x72992a7a351c28,
    0x52992a5a341c29,0x72996a7a351c2a,0x72994a7a351c2b,0x42992a5b341c2c,0x62992a7b351c2d,0x62994a7b351c2e,
    0x62996a7b351c2f,0x42d86b18261c40,0x42d88b18261c41,0x4298aa1a241c42,0x42d8ab38271c43,0x42986a3a251c44,
    0x42988a3a251c45,0x42d8ab18261c46,0x4298aa3a251c47,0x62d8ab78371c48,0x72d8ab59361c49,0x62d88b58361c4a,
    0x62d86b58361c4b,0x62d8ab58361c4c,0x7298aa7a351c4d,0x62d86b78371c4e,0x62d88b78371c4f,0x42d92b1e261c60,
    0x62d92b3f271c61,0x52d94b1f261c62,0x52d96b1f261c63,0x52d92b1f261c64,0x72d92b3e271c65,0x42d94b1e261c66,
    0x42d96b1e261c67,0x72d96b5f361c68,0x72d94b5f361c69,0x42d92b7f371c6a,0x62d92b5e361c6b,0x62d94b5e361c6c,
    0x62d96b5e361c6d,0x72d92b5f361c6e,0x52d92b7e371c6f,0x44d93918461c80,0x64d93978571c81,0x54d95919461c82,
    0x54d97919461c83,0x44d95918461c84,0x44d97918461c85,0x54d93919461c86,0x74d93979571c87,0x44d93938471c88,
    0x64d93958561c89,0x54d97939471c8a,0x54d95939471c8b,0x44d95938471c8c,0x44d97938471c8d,0x74d93959561c8e,
    0x54d93939471c8f,0x46987a1e641ca0,0x46989a1e641ca1,0x54d8b91f461ca2,0x44d8b97f571ca3,0x44d8b91e461ca4,
    0x4698ba7f751ca5,0x46987a7f751ca6,0x46989a7f751ca7,0x74d8993e471ca8,0x74d8793e471ca9,0x64d8b93f471caa,
    0x7698ba5e741cab,0x64d8b95e561cac,0x74d8b93e471cad,0x76987a3f651cae,0x76989a3f651caf,0x198afba98a4cc0,
    0x199439198c2cc1,0x2b15da1ea81cc2,0x2b15da7fb91cc3,0x2955d91c8a1cc4,0x2955d97d9b1cc5,0x398afbad8a4cc6,
    0x3994391b8c2cc7,0x3b15da3fa91cc8,0x3b15da5eb81cc9,0x3994393b8e2cca,0x398afaad8e4ccb,0x1d0af9cfe84ccc,
    0x1d143a5fe82ccd,0x2b15da5fb81cce,0x3955d93d8b1ccf,0x46993a1e641ce0,0x66993a7f751ce1,0x66995a7f751ce2,
    0x66997a7f751ce3,0x56995a1f641ce4,0x56997a1f641ce5,0x56993a1f641ce6,0x76993a7e751ce7,0x56997a5e741ce8,
    0x56995a5e741ce9,0x76993a3f651cea,0x56993a5e741ceb,0x46993a5f741cec,0x66993a3e651ced,0x46995a5f741cee,
    0x46997a5f741cef,0x158ae8ed2e4e00,0x15942b3b4e2e01,0x3355cb1d2a1e02,0x2315ca3f291e03,0x350ae9cf284e04,
    0x35142a1f482e05,0x3315ca1f281e06,0x2355cb3d2b1e07,0x3315ca7f391e08,0x2355cb5d3a1e09,0x35942b596c2e0a,
    0x358aebe96a4e0b,0x3355cb5c3a1e0c,0x3355cb7d3b1e0d,0x150aebcf684e0e,0x15142a5f682e0f,0x42992a1e241e20,
    0x62992a3f251e21,0x62994a3f251e22,0x62996a3f251e23,0x52992a1f241e24,0x72992a3e251e25,0x52994a1f241e26,
    0x52996a1f241e27,0x72996a7f351e28,0x72994a7f351e29,0x72992a7f351e2a,0x52992a5e341e2b,0x42994a5f341e2c,
    0x42996a5f341e2d,0x42992a5f341e2e,0x62992a7e351e2f,0x42d86b1e261e40,0x42d88b1e261e41,0x52d8ab1f261e42,
    0x42d8ab3f271e43,0x52986a1f241e44,0x52988a1f241e45,0x5298aa1f241e46,0x4298aa3f251e47,0x62d88b5e361e48,
    0x62d86b5e361e49,0x62d8ab7f371e4a,0x7298aa5e341e4b,0x72986a7f351e4c,0x72988a7f351e4d,0x62d8ab5e361e4e,
    0x7298aa7f351e4f,0x42d92b18261e60,0x62d92b38271e61,0x72d94b39271e62,0x72d96b39271e63,0x52d92b19261e64,
    0x72d92b39271e65,0x42d94b18261e66,0x42d96b18261e67,0x42d92b78371e68,0x62d92b58361e69,0x72d96b59361e6a,
    0x72d94b59361e6b,0x72d92b59361e6c,0x52d92b79371e6d,0x42d94b78371e6e,0x42d96b78371e6f,0x46987a1a641e80,
    0x46989a1a641e81,0x4698ba1a641e82,0x5698ba7b751e83,0x44d8b918461e84,0x4698ba7a751e85,0x54d87919461e86,
    0x54d89919461e87,0x64d8b938471e88,0x7698ba5a741e89,0x64d89958561e8a,0x64d87958561e8b,0x76987a3a651e8c,
    0x76989a3a651e8d,0x64d8b958561e8e,0x7698ba3a651e8f,0x44d9391e461ea0,0x64d9397f571ea1,0x54d9591f461ea2,
    0x54d9791f461ea3,0x44d9591e461ea4,0x44d9791e461ea5,0x54d9391f461ea6,0x74d9397e571ea7,0x54d9793e471ea8,
    0x54d9593e471ea9,0x44d9393f471eaa,0x64d9395e561eab,0x74d9395f561eac,0x54d9393e471ead,0x64d9595e561eae,
    0x64d9795e561eaf,0x46993a1a641ec0,0x66993a7a751ec1,0x46995a1a641ec2,0x46997a1a641ec3,0x56995a1b641ec4,
    0x56997a1b641ec5,0x56993a1b641ec6,0x76993a7b751ec7,0x76993a3a651ec8,0x56993a5a741ec9,0x76997a3a651eca,
    0x76995a3a651ecb,0x66995a3b651ecc,0x66997a3b651ecd,0x46993a5b741ece,0x66993a3b651ecf,0x1d0afbc3a84ee0,
    0x1d143a15c82ee1,0x2b15da16a81ee2,0x3955d9779b1ee3,0x3b15da17a81ee4,0x2955d9769b1ee5,0x398af8a7ce4ee6,
    0x39943977ae2ee7,0x39943955ac2ee8,0x398af9a3ca4ee9,0x3b15da36a91eea,0x2955d9579a1eeb,0x3955d9569a1eec,
    0x2b15da37a91eed,0x1d0afac7ac4eee,0x1d143a37ca2eef]

theorem row9_12 : row9 packed9 18 260 matches9_12 = true := by decide +kernel

def matches9_13 : List ℕ :=
  [0x1883b118421001,0x47442665821002,0x4d443e6da31003,0x1888f119142004,0x1888f11d342005,0x1888f11b542006,
    0x1c88f178562007,0x1c88f171d62008,0x1c88f173f62009,0x1888f115e4200a,0x1888f11784200b,0x1888f11ef4200c,
    0x1c88f17fc6200d,0x1888f11be4200e,0x1c88f17d86200f,0x1ac430bbd12020,0x2cc433d9d32021,0x2ac630f7c23022,
    0x478c7748631023,0x2c537118421024,0x2c53711a521025,0x3e53717c631026,0x3e537179731027,0x3e537175b31028,
    0x3e537174a31029,0x2c537116f2102a,0x2c537117c2102b,0x2c53711fb2102c,0x2c53711fa2102d,0x3e53717ac3102e,
    0x3e537179e3102f,0x1889f0ac124040,0x285410ae412041,0x3889f0ae524042,0x385410af612043,0x1c89f3a9164044,
    0x2a5413a8432045,0x3a5413ad632046,0x5d09fe2a362047,0x2855f118421048,0x2a55f17d431049,0x3a55f17c53104a,
    0x3855f11952104b,0x2a55f17843104c,0x3a55f17b53104d,0x3855f11d52104e,0x3a55f17853104f,0x1509e62e542060,
    0x285410ac512061,0x5509e62f742062,0x385410ab712063,0x3a5413aa532064,0x3c89f3ad364065,0x1d09fe2e762066,
    0x2a5413ac732067,0x3a55f17f631068,0x3a55f17e631069,0x3a55f17c63106a,0x3a55f17d63106b,0x2855f11e62106c,
    0x2855f11f62106d,0x2855f11c62106e,0x2a55f17973106f,0x1889f0a1924080,0x285410a4812081,0x5509e623b42082,
    0x385410a6f12083,0x3855f115a21084,0x3a55f175e31085,0x3855f115821086,0x3a55f175d31087,0x1c89f3a1e64088,
    0x2a5413a4f32089,0x3a5413a6d3208a,0x3c89f3a5a6408b,0x3855f115f2108c,0x3a55f175b3108d,0x3855f115d2108e,
    0x2a55f174a3108f,0x1889f0a3b240a0,0x285410a59120a1,0x3889f0a7d240a2,0x385410a7a120a3,0x2855f1168210a4,
    0x2855f1169210a5,0x2a55f177f310a6,0x3855f1179210a7,0x3a5413a5c320a8,0x5d09fe25d620a9,0x1c89f3a78640aa,
    0x2a5413a7c320ab,0x2855f116e210ac,0x3855f117c210ad,0x2a55f1778310ae,0x2a55f1779310af,0x1889f0aba240c0,
    0x285410a9d120c1,0x3889f0abe240c2,0x385410a9f120c3,0x3855f11fa210c4,0x3a55f17be310c5,0x3855f11d8210c6,
    0x2855f11fb210c7,0x3855f11af210c8,0x3a55f17eb310c9,0x2a55f17fb310ca,0x3a55f17d8310cb,0x1d09fe298620cc,
    0x2a5413a8c320cd,0x3a5413adb320ce,0x3c89f3aaf640cf,0x1509e62be420e0,0x285410ac9120e1,0x3889f0af8240e2,
    0x385410abc120e3,0x2855f11e8210e4,0x2855f11f9210e5,0x3a55f17ac310e6,0x2a55f179e310e7,0x2855f118e210e8,
    0x2855f119f210e9,0x2a55f17f8310ea,0x2a55f17e9310eb,0x3a5413afa320ec,0x3c89f3aed640ed,0x1d09fe29e620ee,
    0x2a5413acb320ef,0x1503a547c12200,0x7acc6ef7e23201,0x478427dd923202,0x44599118421203,0x4459b118421204,
    0x4459b11a521205,0x4459b119621206,0x4459b11e721207,0x4459b114d21208,0x4459b115a21209,0x4459b116f2120a,
    0x4459b117c2120b,0x4459b11fb2120c,0x4459b11fa2120d,0x4459b119f2120e,0x4459b11e92120f,0x1b843cbda13220,
    0x7659917c631221,0x1ccc7594e13222,0x7d03bd45c32223,0x7659b17c631224,0x7659b179731225,0x7659b17b531226,
    0x7659b17d431227,0x7659b176931228,0x7659b177931229,0x7659b175b3122a,0x7659b174a3122b,0x7659b17ac3122c,
    0x7659b179e3122d,0x7659b17be3122e,0x7659b17d93122f,0x2314062e421240,0x4459d118421241,0x6314062c521242,
    0x5459d11a521243,0x7699dd4a732244,0x7b141e2f731245,0x3b141e28631246,0x6659d17c631247,0x4459f118421248,
    0x6659f17c631249,0x6659f17e63124a,0x6659f17f63124b,0x7659f17973124c,0x4459f11d42124d,0x5459f11d52124e,
    0x6659f17963124f,0x2314062f621260,0x4299c54a512261,0x6314062b721262,0x6299c54e712263,0x3b141e2d531264,
    0x5699dd4b632265,0x7659d17d431266,0x7b141e2f431267,0x4459f118621268,0x4459f119621269,0x7659f17d43126a,
    0x5459f11972126b,0x4459f11e62126c,0x4459f11f62126d,0x6659f17b53126e,0x5459f11e72126f,0x23140624821280,
    0x4459d114d21281,0x63140625921282,0x6299c546f12283,0x5459f115a21284,0x7659f177f31285,0x5459f115821286,
    0x6659f176f31287,0x7659d177931288,0x7b141e27931289,0x3b141e26a3128a,0x5699dd45c3228b,0x7659f17793128c,
    0x4459f114d2128d,0x5459f115d2128e,0x6659f17693128f,0x231406268212a0,0x4459d116f212a1,0x63140627a212a2,
    0x5459d117c212a3,0x4459f1168212a4,0x4459f1169212a5,0x6659f175e312a6,0x5459f1179212a7,0x3b141e258312a8,
    0x6659d175b312a9,0x7659d174a312aa,0x7b141e24c312ab,0x7659f174a312ac,0x5459f117c212ad,0x6659f175b312ae,
    0x5459f117e212af,0x23140629d212c0,0x4459d11fb212c1,0x6314062c9212c2,0x5459d11fa212c3,0x5459f11fa212c4,
    0x6659f17ac312c5,0x5459f11d8212c6,0x4459f11fb212c7,0x7659f17e9312c8,0x4459f119d212c9,0x5459f118d212ca,
    0x7659f17cb312cb,0x7699dd4da322cc,0x7b141e28f312cd,0x3b141e2bd312ce,0x6659d17ac312cf,0x23140629f212e0,
    0x4299c54fa122e1,0x6314062bc212e2,0x5459d11e9212e3,0x4459f11e8212e4,0x4459f11f9212e5,0x6659f17be312e6,
    0x5459f11e9212e7,0x4459f118e212e8,0x4459f119f212e9,0x6659f17eb312ea,0x5459f119e212eb,0x3b141e28d312ec,
    0x6659d17be312ed,0x7699dd4d9322ee,0x7b141e28c312ef,0x1508e549124400,0x4299a548412401,0x43d3657b513402,
    0x42d9a57c613403,0x1d08fd4d164404,0x4699bd4a432405,0x44d9bd1d623406,0x4dd37d1c523407,0x445a1118421408,
    0x465a117d431409,0x469a1d4f83240a,0x44da1d19c2340b,0x469a1d4483240c,0x429a054e81240d,0x429a054d81240e,
    0x42da057ac1340f,0x3508e54b524420,0x5299a549612421,0x53d3657c613422,0x52d9a57b513423,0x7699bd4b632424,
    0x7d08fd4f564425,0x2dd37d1d623426,0x64d9bd1c523427,0x765a117c531428,0x769a1d4ea32429,0x645a111a52142a,
    0x769a1d4da3242b,0x645a111d52142c,0x769a1d44a3242d,0x529a054fa1242e,0x765a117b53142f,0x1589e7a9146440,
    0x74d9dd1a723441,0x635407aa523442,0x69541ca8513443,0x188fb9cf162444,0x445a3118421445,0x445a5118421446,
    0x54da5d1c523447,0x445a7118421448,0x465a7179431449,0x465a717b43144a,0x465a717a43144b,0x465a717c43144c,
    0x465a717d43144d,0x465a717f43144e,0x465a717e43144f,0x235407ad623460,0x79541caa613461,0x3989fcae726462,
    0x52d9c57d413463,0x44da5d1d623464,0x72da457c613465,0x74da3d1c523466,0x788fb9c9362467,0x745a711a521468,
    0x745a711b521469,0x745a711852146a,0x745a711952146b,0x745a711f52146c,0x745a711e52146d,0x745a711d52146e,
    0x665a717c53146f,0x2355e574c13480,0x62d9e576d13481,0x6315e546812482,0x6299e546812483,0x44da7d14823484,
    0x64da7d16b23485,0x74da7d17823486,0x54da7d15b23487,0x42da6574813488,0x729a6547a12489,0x52da6575b1348a,
    0x629a654681248b,0x3955fd15f2348c,0x64d9fd16d2348d,0x44d9fd14e2348e,0x6955fd16f2348f,0x2315e5458124a0,
    0x4299e5458124a1,0x6355e577f134a2,0x42d9e575e134a3,0x469a7d478324a4,0x769a7d44a324a5,0x74da7d158234a6,
    0x54da7d17b234a7,0x52da6574b134a8,0x629a65478124a9,0x42da65758134aa,0x729a6546a124ab,0x7699fd44a324ac,
    0x7b15fd44a324ad,0x3955fd17f234ae,0x74d9fd15e234af,0x3315e54fa124c0,0x5299e54fa124c1,0x6315e54e8124c2,
    0x6299e54e8124c3,0x469a7d4c8324c4,0x769a7d4da324c5,0x74da7d1f8234c6,0x54da7d1eb234c7,0x2b15fd4c8324c8,
    0x64d9fd1bd234c9,0x7699fd4da324ca,0x7b15fd4da324cb,0x42da657c8134cc,0x62da657db134cd,0x529a654fa124ce,
    0x629a654e8124cf,0x2315e54d8124e0,0x72d9e578e134e1,0x7355e57ac134e2,0x42d9e57be134e3,0x469a7d4f8324e4,
    0x769a7d4ea324e5,0x669a7d4d8324e6,0x54da7d1cb234e7,0x7699fd4ea324e8,0x7955fd19c234e9,0x2b15fd4f8324ea,
    0x74d9fd1be234eb,0x52da657fb134ec,0x72da657e8134ed,0x42da657d8134ee,0x62da657cb134ef,0x1508e54d324600,
    0x4299a54a512601,0x4393654a512602,0x42d9a579713603,0x44d9bd1e423604,0x4f937d4a732605,0x1d08fd4d764606,
    0x4699bd4a732607,0x445a1118621608,0x445a1119621609,0x44da1d1ae2360a,0x469a1d4db3260b,0x445a111e62160c,
    0x445a111f62160d,0x44da1d14e2360e,0x469a1d46b3260f,0x3588e578526620,0x5299a54e712621,0x53d36579713622,
    0x52d9a57d413623,0x3f937d4d532624,0x64d9bd1a723625,0x7699bd4d532626,0x5988fd18346627,0x765a117c631628,
    0x64da1d1bd23629,0x52da0575e1362a,0x765a117e63162b,0x529a054fb1262c,0x64da1d16d2362d,0x52da057be1362e,
    0x769a1d4493262f,0x235407a8423640,0x79541caf713641,0x5589e7ad346642,0x64d9dd1d623643,0x665a317c631644,
    0x5c8fbace742645,0x665a517c631646,0x769a5d4a732647,0x665a717b631648,0x665a717a631649,0x745a711872164a,
    0x665a717963164b,0x665a717d63164c,0x665a717c63164d,0x665a717e63164e,0x665a717f63164f,0x1989fca9326660,
    0x72d9c57c613661,0x635407ac723662,0x69541cab413663,0x445a5119621664,0x54da5d1a723665,0x150faf19326666,
    0x445a3119621667,0x445a7118621668,0x445a7119621669,0x465a717b73166a,0x465a717a73166b,0x445a711e62166c,
    0x445a711f62166d,0x445a711c62166e,0x465a717d73166f,0x3355e575e13680,0x5299e545b12681,0x6315e546912682,
    0x6299e546912683,0x74da7d17a23684,0x54da7d15923685,0x44da7d14a23686,0x769a7d47932687,0x42da6574913688,
    0x62da6576a13689,0x529a6545b1268a,0x629a654691268b,0x6699fd46b3268c,0x6b15fd46b3268d,0x2955fd14e2368e,
    0x4699fd44b3268f,0x2355e575d136a0,0x72d9e576f136a1,0x6315e5479126a2,0x6299e5479126a3,0x669a7d45b326a4,
    0x54da7d179236a5,0x469a7d47b326a6,0x64da7d149236a7,0x52da6574a136a8,0x629a65479126a9,0x429a65459126aa,
    0x729a6546b126ab,0x2b15fd47b326ac,0x4699fd47b326ad,0x7699fd449326ae,0x7b15fd449326af,0x3355e57be136c0,
    0x62d9e57ac136c1,0x6355e578e136c2,0x42d9e57bf136c3,0x669a7d4db326c4,0x569a7d4c9326c5,0x44da7d1ea236c6,
    0x769a7d4e9326c7,0x6699fd4db326c8,0x6b15fd4db326c9,0x2955fd1ae236ca,0x5699fd4c9326cb,0x42da657d9136cc,
    0x62da657ca136cd,0x529a654eb126ce,0x72da657e9136cf,0x3315e54fb126e0,0x5299e54fb126e1,0x6355e579e136e2,
    0x6299e54e9126e3,0x669a7d4eb326e4,0x54da7d1e9236e5,0x469a7d4cb326e6,0x769a7d4d9326e7,0x3955fd1ad236e8,
    0x74d9fd19c236e9,0x7699fd4d9326ea,0x7b15fd4d9326eb,0x529a654fb126ec,0x629a654e9126ed,0x429a654c9126ee,
    0x62da657da136ef,0x1588e571d26800,0x4299a544d12801,0x43d36575b13802,0x42d9a576f13803,0x429a0548412804,
    0x465a1174d31805,0x42da057c513806,0x42da057c613807,0x1988fd11b46808,0x4699bd44932809,0x44d9bd16b2380a,
    0x4f937d4493280b,0x465a117483180c,0x465a117493180d,0x44da1d1c62380e,0x44da1d1c52380f,0x3508e545e24820,
    0x5299a546f12821,0x53936546f12822,0x52d9a575b13823,0x52da057f413824,0x52da057f713825,0x529a054a512826,
    0x765a1175e31827,0x7699bd46d32828,0x5988fd17d46829,0x2dd37d16b2382a,0x64d9bd15f2382b,0x645a1115d2182c,
    0x769a1d4a43282d,0x645a1115f2182e,0x765a1175b3182f,0x3315e54a512840,0x5299e54a512841,0x6315e548612842,
    0x52d9e57d513843,0x429a6548412844,0x62da657b613845,0x529a654a512846,0x72da6578713847,0x469a7d48432848,
    0x769a7d4a732849,0x74da7d1872384a,0x569a7d4a53284b,0x3955fd1f52384c,0x64d9fd1d62384d,0x7699fd4a73284e,
    0x7b15fd4a73284f,0x2355e57c513860,0x72d9e57e613861,0x7355e57c613862,0x52d9e57d413863,0x52da657b413864,
    0x629a6548712865,0x429a6548512866,0x62da657b713867,0x469a7d48732868,0x769a7d4a432869,0x669a7d4853286a,
    0x569a7d4a63286b,0x7699fd4a43286c,0x7955fd1c52386d,0x3b15fd4a63286e,0x5699fd4a63286f,0x1589e7a1e46880,
    0x74d9dd17a23881,0x635407a5923882,0x69541ca5d13883,0x465a7174831884,0x465a7174931885,0x465a7174b31886,
    0x465a7174a31887,0x1c8fbac1942888,0x729a2547c12889,0x52da4575b1388a,0x465a5174a3188b,0x465a7174c3188c,
    0x465a7174d3188d,0x465a7174f3188e,0x465a7174e3188f,0x235407a6d238a0,0x79541ca69138a1,0x3989fca7e268a2,
    0x52d9c574a138a3,0x665a7175b318a4,0x745a7115b218a5,0x665a71758318a6,0x745a71159218a7,0x665a5175b318a8,
    0x745a5115a218a9,0x669a3d45c328aa,0x5c8fbac3b428ab,0x665a7175e318ac,0x745a7115e218ad,0x745a7115d218ae,
    0x665a7175c318af,0x3315e54af128c0,0x72d9e57e9138c1,0x7315e54ad128c2,0x52d9e57d8138c3,0x2b15fd48c328c4,
    0x74d9fd1e9238c5,0x44d9fd1ea238c6,0x7b15fd4ad328c7,0x44da7d18c238c8,0x64da7d1bd238c9,0x74da7d18f238ca,
    0x54da7d1be238cb,0x42da6578c138cc,0x729a654ad128cd,0x52da657be138ce,0x72da6578f138cf,0x2315e548d128e0,
    0x4299e548d128e1,0x6355e57f8138e2,0x52d9e57d9138e3,0x54d9fd1da238e4,0x6955fd1fb238e5,0x3955fd1f8238e6,
    0x64d9fd1d9238e7,0x469a7d48f328e8,0x64da7d1bf238e9,0x74da7d18d238ea,0x569a7d4ac328eb,0x52da657bf138ec,
    0x72da6578e138ed,0x429a6548d128ee,0x729a654ac128ef,0x1588e573f26a00,0x4299a545d12a01,0x43d36574a13a02,
    0x42d9a577813a03,0x42da057d413a04,0x429a0549612a05,0x44da1d1ea23a06,0x469a1d4bd32a07,0x44d9bd14923a08,
    0x4dd37d17a23a09,0x1988fd15f46a0a,0x4699bd47f32a0b,0x445a1116e21a0c,0x445a1116f21a0d,0x44da1d1e423a0e,
    0x469a1d4b632a0f,0x3508e547824a20,0x5299a547c12a21,0x53936547c12a22,0x52d9a574a13a23,0x769a1d49c32a24,
    0x645a1117921a25,0x64da1d1da23a26,0x52da057e613a27,0x3f937d45c32a28,0x64d9bd17a23a29,0x7699bd45c32a2a,
    0x7d08fd43864a2b,0x64da1d1d523a2c,0x64da1d1d623a2d,0x765a1176931a2e,0x645a1117c21a2f,0x2355e57d413a40,
    0x62d9e57c613a41,0x6355e57e613a42,0x6299e549612a43,0x42da6579413a44,0x62da657a613a45,0x52da657a513a46,
    0x629a6549612a47,0x669a7d4b632a48,0x569a7d49532a49,0x44da7d1a423a4a,0x64da7d19623a4b,0x6699fd4b632a4c,
    0x6955fd1d623a4d,0x3955fd1d523a4e,0x5699fd49532a4f,0x2315e549512a60,0x4299e549512a61,0x6315e549712a62,
    0x6299e549712a63,0x52da657a413a64,0x72da6579613a65,0x429a6549512a66,0x62da657a713a67,0x74da7d1a523a68,
    0x54da7d19723a69,0x44da7d1a623a6a,0x769a7d49432a6b,0x2b15fd4b732a6c,0x74d9fd1c523a6d,0x44d9fd1c623a6e,
    0x6b15fd4b532a6f,0x235407a4f23a80,0x79541ca7f13a81,0x3989fca5b26a82,0x52d9c575b13a83,0x745a7117a21a84,
    0x665a7176a31a85,0x745a7117821a86,0x665a7176931a87,0x745a3117c21a88,0x788fb9c5e62a89,0x44da5d14923a8a,
    0x745a5117c21a8b,0x665a7176d31a8c,0x745a7117c21a8d,0x665a7176e31a8e,0x665a7176f31a8f,0x1589e7a5a46aa0,
    0x74d9dd15f23aa1,0x635407a7e23aa2,0x69541ca4c13aa3,0x445a7116821aa4,0x445a7116921aa5,0x445a7116a21aa6,
    0x445a7116b21aa7,0x669a5d45c32aa8,0x629a4547c12aa9,0x158fae93b24aaa,0x445a3116f21aab,0x445a7116e21aac,
    0x445a7116f21aad,0x445a7116c21aae,0x445a7116d21aaf,0x2355e57d913ac0,0x4299e549d12ac1,0x6315e549f12ac2,
    0x6299e549f12ac3,0x6699fd4bd32ac4,0x6b15fd4bd32ac5,0x2955fd1ea23ac6,0x4699fd4bf32ac7,0x669a7d4bd32ac8,
    0x54da7d19c23ac9,0x44da7d1ae23aca,0x769a7d49e32acb,0x429a6549d12acc,0x62da657ac13acd,0x529a654be12ace,
    0x629a6549f12acf,0x2355e57d813ae0,0x62d9e57cb13ae1,0x6355e57e913ae2,0x7299e54bd12ae3,0x3955fd1da23ae4,
    0x64d9fd1fb23ae5,0x54d9fd1f823ae6,0x6955fd1d923ae7,0x669a7d4be32ae8,0x54da7d19e23ae9,0x44da7d1ac23aea,
    0x64da7d19d23aeb,0x52da657ae13aec,0x629a6549e12aed,0x429a6549c12aee,0x729a654bd12aef,0x1508e54ef24c00,
    0x4299a54fb12c01,0x4393654fb12c02,0x42d9a57ac13c03,0x44da1d14823c04,0x429a054e612c05,0x465a117bf31c06,
    0x445a111fb21c07,0x42da0574813c08,0x429a0546e12c09,0x429a0545d12c0a,0x469a1d4d532c0b,0x1d08fd4ab64c0c,
    0x4699bd4d932c0d,0x44d9bd1bd23c0e,0x4dd37d19c23c0f,0x3508e54be24c20,0x5299a549f12c21,0x53d3657ac13c22,
    0x52d9a57be13c23,0x645a111d821c24,0x769a1d44e32c25,0x645a111fa21c26,0x765a117be31c27,0x769a1d4c632c28,
    0x769a1d4e432c29,0x64da1d1a523c2a,0x765a117eb31c2b,0x7699bd4db32c2c,0x7d08fd4af64c2d,0x3f937d4db32c2e,
    0x64d9bd19c23c2f,0x3315e54f512c40,0x72d9e579713c41,0x6315e54e612c42,0x6299e54e612c43,0x42da657c413c44,
    0x729a654d712c45,0x529a654f512c46,0x629a654e612c47,0x3955fd1a523c48,0x64d9fd1b623c49,0x6699fd4e632c4a,
    0x7955fd1b723c4b,0x44da7d1c423c4c,0x64da7d1d623c4d,0x74da7d1f723c4e,0x54da7d1e523c4f,0x3355e57b413c60,
    0x4299e54d512c61,0x6355e578713c62,0x42d9e57b513c63,0x52da657f413c64,0x72da657e613c65,0x42da657d513c66,
    0x729a654c612c67,0x54d9fd1a723c68,0x6b15fd4d532c69,0x2955fd1a623c6a,0x5699fd4c632c6b,0x469a7d4f732c6c,
    0x769a7d4e432c6d,0x74da7d1d523c6e,0x569a7d4c632c6f,0x2355e574813c80,0x5299e545f12c81,0x6315e546e12c82,
    0x42d9e574a13c83,0x3b15fd45f32c84,0x64d9fd16b23c85,0x44d9fd14a23c86,0x7955fd17b23c87,0x42da6574c13c88,
    0x62da6576d13c89,0x52da6575e13c8a,0x629a6546e12c8b,0x469a7d44c32c8c,0x64da7d16d23c8d,0x669a7d46e32c8e,
    0x569a7d45f32c8f,0x2315e545d12ca0,0x4299e545d12ca1,0x6355e577813ca2,0x42d9e575b13ca3,0x54d9fd17a23ca4,
    0x7b15fd44e32ca5,0x3955fd17823ca6,0x64d9fd14923ca7,0x52da6574f13ca8,0x72da6576e13ca9,0x429a6545d12caa,
    0x729a6546c12cab,0x469a7d47f32cac,0x769a7d44e32cad,0x669a7d45d32cae,0x54da7d17c23caf,0x1989fca9826cc0,
    0x74d9dd1da23cc1,0x635407afa23cc2,0x69541cad813cc3,0x465a717c831cc4,0x465a717d931cc5,0x465a717fb31cc6,
    0x445a711fb21cc7,0x465a7178c31cc8,0x445a7119d21cc9,0x465a717bf31cca,0x465a717ae31ccb,0x188fb9cab62ccc,
    0x62da257ac13ccd,0x445a511fb21cce,0x54da5d19c23ccf,0x235407adb23ce0,0x79541caca13ce1,0x3989fca9e26ce2,
    0x64d9dd1d923ce3,0x745a711fa21ce4,0x745a711eb21ce5,0x745a711d821ce6,0x745a711c921ce7,0x665a717be31ce8,
    0x745a711be21ce9,0x665a7178d31cea,0x745a7119c21ceb,0x665a517be31cec,0x72da457ac13ced,0x74da3d19c23cee,
    0x5c8fbacb842cef,0x1588e57fc26e00,0x4299a54fa12e01,0x4393654fa12e02,0x42d9a57e913e03,0x445a111e821e04,
    0x445a111f921e05,0x44da1d14a23e06,0x469a1d46d32e07,0x42da0574913e08,0x429a0546f12e09,0x42da0575813e0a,
    0x465a117e931e0b,0x44d9bd1d923e0c,0x4f937d4da32e0d,0x1988fd1fa46e0e,0x4699bd4da32e0f,0x3588e57d826e20,
    0x5299a54e912e21,0x53d3657e913e22,0x52d9a57d913e23,0x765a117ac31e24,0x64da1d16b23e25,0x64da1d17a23e26,
    0x64da1d14923e27,0x52da0574a13e28,0x64da1d1b623e29,0x52da0575b13e2a,0x529a0547c12e2b,0x2dd37d1d923e2c,
    0x64d9bd1da23e2d,0x7699bd4eb32e2e,0x5988fd1b846e2f,0x3355e57b513e40,0x4299e54d412e41,0x7355e57a713e42,
    0x42d9e57b413e43,0x42da657d413e44,0x62da657c613e45,0x529a654e512e46,0x629a654f612e47,0x54d9fd1a523e48,
    0x6955fd1b623e49,0x2b15fd4f432e4a,0x4699fd4f432e4b,0x74da7d1d723e4c,0x54da7d1c523e4d,0x44da7d1e423e4e,
    0x64da7d1f623e4f,0x2315e54c512e60,0x72d9e579613e61,0x6355e579713e62,0x6299e54e712e63,0x52da657e413e64,
    0x629a654e712e65,0x42da657c513e66,0x62da657d713e67,0x3955fd1a723e68,0x74d9fd19523e69,0x44d9fd1a623e6a,
    0x6b15fd4e532e6b,0x74da7d1f523e6c,0x569a7d4f632e6d,0x44da7d1c623e6e,0x64da7d1d423e6f,0x3355e575b13e80,
    0x4299e544d12e81,0x7315e547c12e82,0x7299e547c12e83,0x6699fd46d32e84,0x6955fd16b23e85,0x3b15fd45c32e86,
    0x5699fd45c32e87,0x42da6574d13e88,0x729a6547c12e89,0x529a6545e12e8a,0x629a6546f12e8b,0x669a7d46d32e8c,
    0x569a7d45c32e8d,0x44da7d14e23e8e,0x64da7d16f23e8f,0x3355e574a13ea0,0x72d9e576913ea1,0x6315e547e12ea2,
    0x6299e547e12ea3,0x3955fd17a23ea4,0x64d9fd14b23ea5,0x6699fd45e32ea6,0x6955fd14923ea7,0x52da6574e13ea8,
    0x72da6576f13ea9,0x429a6545c12eaa,0x729a6546d12eab,0x74da7d15f23eac,0x54da7d17e23ead,0x469a7d47c32eae,
    0x769a7d44d32eaf,0x235407a8c23ec0,0x79541ca8f13ec1,0x5589e7aed46ec2,0x52d9c57be13ec3,0x665a717db31ec4,
    0x665a717ca31ec5,0x665a717e831ec6,0x745a711e921ec7,0x665a717bd31ec8,0x665a717ac31ec9,0x665a7178e31eca,
    0x745a7119e21ecb,0x665a317ac31ecc,0x5c8fbac9e42ecd,0x665a517ac31ece,0x769a5d4da32ecf,0x1589e7aaf46ee0,
    0x72d9c57ac13ee1,0x635407abc23ee2,0x69541ca8c13ee3,0x445a711e821ee4,0x465a717e931ee5,0x465a717cb31ee6,
    0x445a711db21ee7,0x445a7118e21ee8,0x445a7119f21ee9,0x445a711ac21eea,0x445a711bd21eeb,0x445a5119f21eec,
    0x54da5d1da23eed,0x158fae9b824eee,0x769a3d4d932eef]

theorem row9_13 : row9 packed9 18 288 matches9_13 = true := by decide +kernel

def matches9_14 : List ℕ :=
  [0x1883d118421001,0x2ac5d2e8521002,0x2cc5d3ea431003,0x1a88f119142004,0x1a88f15e342005,0x1e88f31e542006,
    0x1e88f35e742007,0x18891111842008,0x18891373c62009,0x1c89117786200a,0x1c891135a6200b,0x1c89135fe4200c,
    0x1c89131fc4200d,0x1889115fa4200e,0x1889111f84200f,0x1e8472eb712020,0x3a8473ea532021,0x1cc671dc713022,
    0x2e52531a521023,0x4a8ca8c8421024,0x4a8caacf521025,0x4e8cb8cf621026,0x4e8cbacf721027,0x2c539114c21028,
    0x3c539334f31029,0x3e539136d3102a,0x3e539177c3102b,0x2e53935bf2102c,0x2e53931be2102d,0x2c53915bd2102e,
    0x2c53911bc2102f,0x188a50ac124040,0x285450ae412041,0x388a52ab524042,0x385452a9612043,0x1c8a53aa164044,
    0x2a5453ad432045,0x3a5451af632046,0x3c8a51ae564047,0x28561118421048,0x28561119421049,0x3856115852104a,
    0x3a56113d53104b,0x3856115f52104c,0x2a56117943104d,0x2a56117b43104e,0x2856111f42104f,0x1c8a50eb324060,
    0x2a5450e9512061,0x3c8a52eb724062,0x3a5452e9712063,0x385453ec532064,0x388a53e8364065,0x188a51ec764066,
    0x285451ee732067,0x2a561318621068,0x2856133d731069,0x3a56135872106a,0x3a56135972106b,0x3856137963106c,
    0x2a56131f62106d,0x3a56135f72106e,0x3856137b63106f,0x188b12a1824080,0x18947111842081,0x388b10a5c24082,
    0x38947153a42083,0x28563114821084,0x28563154921085,0x2a563314a21086,0x2a563354b21087,0x188b13e1e64088,
    0x18947331e62089,0x38947373c6208a,0x388b11e5a6408b,0x38563375a3108c,0x2a56313493108d,0x28563334b3108e,
    0x3a56317583108f,0x1c8b12e3a240a0,0x1c947315c420a1,0x3c8b10e7e240a2,0x3c947357e420a3,0x285631168210a4,
    0x285631569210a5,0x2a563316a210a6,0x2a563356b210a7,0x3c947135a620a8,0x3c8b13a3c640a9,0x1c8b11a78640aa,
    0x1c9471778620ab,0x3a5631369310ac,0x28563377a310ad,0x2a5631778310ae,0x38563336b310af,0x1c8b10efe240c0,
    0x1c94735fe420c1,0x3c8b12efa240c2,0x3c94731fc420c3,0x3a56331fa210c4,0x3a56335eb210c5,0x2a56331ea210c6,
    0x2a56335fb210c7,0x2a56317c8310c8,0x2a56313d9310c9,0x2856333fb310ca,0x2856337ea310cb,0x1c8b13adc640cc,
    0x1c94713ba620cd,0x3c94717b8620ce,0x3c8b11ad8640cf,0x188b10afc240e0,0x1894715fa420e1,0x388b12af8240e2,
    0x3894711f8420e3,0x2856311e8210e4,0x2856315f9210e5,0x3856311f8210e6,0x3856315e9210e7,0x3a56313f9310e8,
    0x3a56317e8310e9,0x3856337ca310ea,0x3856333db310eb,0x3894733be620ec,0x388b13ede640ed,0x188b11eda640ee,
    0x1894737bc620ef,0x188d254f412200,0x1899c8c8421201,0x188d3548612202,0x1899cacf521203,0x7899d9c8731204,
    0x788d2f4f732205,0x788d3f4d532206,0x7899dbc9631207,0x445a9118421208,0x745a933f731209,0x745a933d73120a,
    0x445a915952120b,0x445a915f52120c,0x745a933873120d,0x745a933a73120e,0x445a911f42120f,0x1c8d2748512220,
    0x1c99d8cf621221,0x1c8d3748712222,0x1c99dacf721223,0x7c8d2d4e632224,0x7c99c9ca531225,0x7c99cbcb431226,
    0x7c8d3d4c432227,0x465a9318621228,0x465a9319621229,0x465a935872122a,0x765a917c43122b,0x765a913853122c,
    0x465a931f62122d,0x465a935f72122e,0x765a913a53122f,0x3a97767b715240,0x5c5811d8423241,0x2c57d2bd513242,
    0x445ab118421243,0x445ad118421244,0x545ad15f521245,0x465ad31f621246,0x565ad35f721247,0x445af118421248,
    0x545af159521249,0x465af31a62124a,0x565af35b72124b,0x565af35f72124c,0x465af31f62124d,0x545af15f52124e,
    0x445af11f42124f,0x4e57d39c623260,0x665ab13a531261,0x3e5810fa713262,0x6e977e5a245263,0x645ad379631264,
    0x745ad338731265,0x665ad13a531266,0x765ad17b431267,0x665af13a531268,0x765af17b431269,0x645af37963126a,
    0x745af33873126b,0x745af33d73126c,0x645af37d63126d,0x765af17d43126e,0x665af13d53126f,0x285890a4812280,
    0x445b1118421281,0x285892a4a12282,0x445b1158521283,0x445b3118421284,0x545b3159521285,0x545b3119421286,
    0x445b3158521287,0x665b313a531288,0x765b317b431289,0x645b337963128a,0x745b333873128b,0x665b113a53128c,
    0x6a5891a5a3228d,0x785893e493228e,0x745b137863128f,0x2a5890e49122a0,0x465b13186212a1,0x2a5892e4b122a2,
    0x465b13587212a3,0x565b33196212a4,0x465b33587212a5,0x465b33186212a6,0x565b33597212a7,0x665b31794312a8,
    0x765b31385312a9,0x645b333a7312aa,0x745b337b6312ab,0x685891e5b322ac,0x645b133a7312ad,0x765b11784312ae,
    0x7a5893a48322af,0x285890ac8122c0,0x445b111c4212c1,0x285892aea122c2,0x445b115d5212c3,0x445b311c4212c4,
    0x465b335d7212c5,0x545b311d4212c6,0x445b315d5212c7,0x745b133f7312c8,0x785891efb322c9,0x785893ed9322ca,
    0x745b137e6312cb,0x645b333e7312cc,0x745b337e6312cd,0x645b337f6312ce,0x745b333f7312cf,0x3a5892edb122e0,
    0x565b135e7212e1,0x385890af8122e2,0x545b111f4212e3,0x565b331f6212e4,0x465b335f7212e5,0x545b311f4212e6,
    0x445b315f5212e7,0x685891eeb322e8,0x645b133d7312e9,0x765b117c4312ea,0x7a5893ac8322eb,0x665b317d4312ec,
    0x765b313d5312ed,0x645b333d7312ee,0x765b317c4312ef,0x150de54f124400,0x445b5118421401,0x445b7118421402,
    0x445b9118421403,0x1d0dfd49164404,0x465b517b431405,0x465b917b431406,0x465b717b431407,0x445bb118421408,
    0x445bb119421409,0x445bb11a42140a,0x465bb17e43140b,0x465bb17843140c,0x465bb17943140d,0x465bb17b43140e,
    0x445bb11f42140f,0x645b515f521420,0x350df548524421,0x645b915f521422,0x645b715f521423,0x7d0ded4d564424,
    0x765b513a531425,0x765b913a531426,0x765b713a531427,0x765bb13d531428,0x645bb158521429,0x645bb15b52142a,
    0x645bb15a52142b,0x765bb13853142c,0x645bb15d52142d,0x645bb15e52142e,0x645bb15f52142f,0x1b8e5cad136440,
    0x445bd118421441,0x445bf118421442,0x465bf17b431443,0x189019cf162444,0x445c1118421445,0x445c3118421446,
    0x465c317b431447,0x445c5118421448,0x445c5119421449,0x465c517b43144a,0x445c511b42144b,0x465c517c43144c,
    0x465c517d43144d,0x465c517f43144e,0x445c511f42144f,0x665bf13a531460,0x745bf15f521461,0x745bd15f521462,
    0x2b8e4ea9736463,0x745c315f521464,0x665c313a531465,0x78901bca362466,0x745c115f521467,0x665c513a531468,
    0x745c515a521469,0x745c515952146a,0x745c515852146b,0x665c513f53146c,0x745c515f52146d,0x665c513c53146e,
    0x665c513d53146f,0x445c7118421480,0x645c715a521481,0x545c7119421482,0x745c715b521483,0x445c9118421484,
    0x445cb118421485,0x545c9119421486,0x545cb119421487,0x665c913a531488,0x665cb13a531489,0x565cb17943148a,
    0x565c917943148b,0x465c717843148c,0x665c713a53148d,0x765c713b53148e,0x565c717943148f,0x445c711a4214a0,
    0x645c71585214a1,0x545c711b4214a2,0x745c71595214a3,0x645c91585214a4,0x645cb1585214a5,0x745c91595214a6,
    0x745cb1595214a7,0x765cb1385314a8,0x765c91385314a9,0x465c917b4314aa,0x465cb17b4314ab,0x765c71385314ac,
    0x565c717a4314ad,0x465c717b4314ae,0x665c71395314af,0x445c711c4214c0,0x645c715f5214c1,0x545c711d4214c2,
    0x745c715e5214c3,0x645c915f5214c4,0x645cb15f5214c5,0x745c915e5214c6,0x745cb15e5214c7,0x465c717c4314c8,
    0x665c713f5314c9,0x765c713e5314ca,0x565c717d4314cb,0x465c917c4314cc,0x465cb17c4314cd,0x565cb17d4314ce,
    0x565c917d4314cf,0x445c711e4214e0,0x645c715d5214e1,0x545c711f4214e2,0x745c715c5214e3,0x445c911e4214e4,
    0x445cb11e4214e5,0x545c911f4214e6,0x545cb11f4214e7,0x765c713d5314e8,0x565c717e4314e9,0x465c717f4314ea,
    0x665c713c5314eb,0x765cb13d5314ec,0x765c913d5314ed,0x665c913c5314ee,0x665cb13c5314ef,0x178e4ce9236600,
    0x465bd31f621601,0x465bf31f621602,0x445bf338731603,0x465c331f621604,0x445c3338731605,0x1c900bca762606,
    0x465c131f621607,0x445c5338731608,0x465c5319621609,0x465c531a62160a,0x445c533a73160b,0x445c533f73160c,
    0x465c531f62160d,0x445c533c73160e,0x445c533d73160f,0x645bf379631620,0x765bf35f721621,0x765bd35f721622,
    0x278e5ee9436623,0x7c9009ca562624,0x765c135f721625,0x765c335f721626,0x645c3379631627,0x765c535b721628,
    0x645c537b631629,0x645c537963162a,0x765c535872162b,0x645c537c63162c,0x645c537d63162d,0x645c537f63162e,
    0x765c535f72162f,0x665b535f721640,0x3d0df748724641,0x665b935f721642,0x665b735f721643,0x745b9379631644,
    0x745b7379631645,0x750dff4b364646,0x745b5379631647,0x665bb359721648,0x665bb358721649,0x745bb37e63164a,
    0x745bb37f63164b,0x745bb37b63164c,0x665bb35f72164d,0x745bb37863164e,0x745bb37963164f,0x1d0de748324660,
    0x465b531f621661,0x465b731f621662,0x465b931f621663,0x445b9338731664,0x445b7338731665,0x150def4f764666,
    0x445b5338731667,0x465bb318621668,0x445bb33d731669,0x445bb33f73166a,0x445bb33e73166b,0x465bb31e62166c,
    0x465bb31f62166d,0x445bb33873166e,0x445bb33973166f,0x465c731c621680,0x665c735f721681,0x565c731d621682,
    0x765c735e721683,0x765c935e721684,0x765cb35e721685,0x665c935f721686,0x665cb35f721687,0x445c733c731688,
    0x645c737f631689,0x745c737e63168a,0x545c733d73168b,0x545cb33d73168c,0x545c933d73168d,0x645c937f63168e,
    0x645cb37f63168f,0x465c731e6216a0,0x665c735d7216a1,0x565c731f6216a2,0x765c735c7216a3,0x565c931f6216a4,
    0x565cb31f6216a5,0x465c931e6216a6,0x465cb31e6216a7,0x745c737d6316a8,0x545c733e7316a9,0x445c733f7316aa,
    0x645c737c6316ab,0x445c933f7316ac,0x445cb33f7316ad,0x545cb33e7316ae,0x545c933e7316af,0x465c731a6216c0,
    0x665c73587216c1,0x565c731b6216c2,0x765c73597216c3,0x765c93597216c4,0x765cb3597216c5,0x665c93587216c6,
    0x665cb3587216c7,0x545cb33a7316c8,0x545c933a7316c9,0x645c93796316ca,0x645cb3796316cb,0x445c733b7316cc,
    0x645c73796316cd,0x745c73786316ce,0x545c733a7316cf,0x465c73186216e0,0x665c735a7216e1,0x565c73196216e2,
    0x765c735b7216e3,0x565c93196216e4,0x565cb3196216e5,0x465c93186216e6,0x465cb3186216e7,0x445c93387316e8,
    0x445cb3387316e9,0x745cb37b6316ea,0x745c937b6316eb,0x745c737b6316ec,0x545c73397316ed,0x445c73387316ee,
    0x645c737a6316ef,0x189088c1842800,0x445cd118421801,0x445cf118421802,0x465cf138531803,0x445d1118421804,
    0x465d1138531805,0x445d3118421806,0x445d5118421807,0x18908ac1a42808,0x445cd158521809,0x445cf15852180a,
    0x465cf17843180b,0x465d117843180c,0x445d115852180d,0x445d515852180e,0x445d315852180f,0x645d1119421820,
    0x765d1139531821,0x645d3119421822,0x645d5119421823,0x589088c3842824,0x645cd119421825,0x645cf119421826,
    0x765cf139531827,0x645d1159521828,0x765d1179431829,0x645d315952182a,0x645d515952182b,0x645cd15952182c,
    0x58908ac3a4282d,0x765cf17943182e,0x645cf15952182f,0x445d7118421840,0x445d9118421841,0x445db118421842,
    0x445dd118421843,0x565db138531844,0x565dd138531845,0x565d9138531846,0x565d7138531847,0x545db158521848,
    0x545dd158521849,0x545d715852184a,0x545d915852184b,0x465d717843184c,0x465d917843184d,0x465dd17843184e,
    0x465db17843184f,0x665db139531860,0x665dd139531861,0x665d9139531862,0x665d7139531863,0x645d7119421864,
    0x645d9119421865,0x645db119421866,0x645dd119421867,0x765d9179431868,0x765d7179431869,0x765db17943186a,
    0x765dd17943186b,0x745dd15952186c,0x745db15952186d,0x745d915952186e,0x745d715952186f,0x1c9098c1c42880,
    0x465cd318621881,0x465cf318621882,0x445cf378631883,0x465d3318621884,0x465d5318621885,0x465d1318621886,
    0x445d1378631887,0x189099c1e62888,0x445cd338731889,0x465cf35872188a,0x445cf33873188b,0x445d533873188c,
    0x445d333873188d,0x445d133873188e,0x465d135872188f,0x665d13196218a0,0x745d13796318a1,0x745d33796318a2,
    0x745d53796318a3,0x665cf3196218a4,0x745cf3796318a5,0x78909bc3c628a6,0x745cd3796318a7,0x665d13597218a8,
    0x745d13397318a9,0x665d33597218aa,0x665d53597218ab,0x745cf3397318ac,0x665cf3597218ad,0x665cd3597218ae,
    0x5c909ac3e428af,0x645db3796318c0,0x645dd3796318c1,0x645d93796318c2,0x645d73796318c3,0x665db3196218c4,
    0x665dd3196218c5,0x665d73196218c6,0x665d93196218c7,0x745d93397318c8,0x745d73397318c9,0x745db3397318ca,
    0x745dd3397318cb,0x765d93597218cc,0x765d73597218cd,0x765dd3597218ce,0x765db3597218cf,0x465d73186218e0,
    0x465d93186218e1,0x465db3186218e2,0x465dd3186218e3,0x545d93786318e4,0x545d73786318e5,0x545db3786318e6,
    0x545dd3786318e7,0x565db3587218e8,0x565dd3587218e9,0x565d73587218ea,0x565d93587218eb,0x445dd3387318ec,
    0x445db3387318ed,0x445d73387318ee,0x445d93387318ef,0x189088c5842a00,0x445cd11a421a01,0x445cf11a421a02,
    0x465cf13b531a03,0x445d111a421a04,0x465d113b531a05,0x445d311a421a06,0x445d511a421a07,0x445cf15a521a08,
    0x465cf17b431a09,0x1c908bc7862a0a,0x465cd17b431a0b,0x465d517b431a0c,0x465d317b431a0d,0x465d117b431a0e,
    0x445d115a521a0f,0x645d111b421a20,0x765d113a531a21,0x765d313a531a22,0x765d513a531a23,0x7c9089c5a62a24,
    0x765cd13a531a25,0x645cf11b421a26,0x765cf13a531a27,0x645d315b521a28,0x645d515b521a29,0x645d115b521a2a,
    0x765d117a431a2b,0x765cf17a431a2c,0x645cf15b521a2d,0x645cd15b521a2e,0x58908ac7a42a2f,0x445d711a421a40,
    0x445d911a421a41,0x445db11a421a42,0x445dd11a421a43,0x565db13b531a44,0x565dd13b531a45,0x565d913b531a46,
    0x565d713b531a47,0x545d715a521a48,0x545d915a521a49,0x545db15a521a4a,0x545dd15a521a4b,0x465dd17b431a4c,
    0x465db17b431a4d,0x465d717b431a4e,0x465d917b431a4f,0x665db13a531a60,0x665dd13a531a61,0x665d913a531a62,
    0x665d713a531a63,0x645d711b421a64,0x645d911b421a65,0x645db11b421a66,0x645dd11b421a67,0x765db17a431a68,
    0x765dd17a431a69,0x765d917a431a6a,0x765d717a431a6b,0x745d915b521a6c,0x745d715b521a6d,0x745dd15b521a6e,
    0x745db15b521a6f,0x665d131b621a80,0x745d137a631a81,0x665d331b621a82,0x665d531b621a83,0x665cf31b621a84,
    0x745cf37a631a85,0x5c9098c7c42a86,0x665cd31b621a87,0x745d333a731a88,0x745d533a731a89,0x665d135b721a8a,
    0x745d133a731a8b,0x745cd33a731a8c,0x789099c5e62a8d,0x745cf33a731a8e,0x665cf35b721a8f,0x18909bc7c62aa0,
    0x445cd37b631aa1,0x465cf31a621aa2,0x445cf37b631aa3,0x445d337b631aa4,0x445d537b631aa5,0x465d131a621aa6,
    0x445d137b631aa7,0x465cf35a721aa8,0x445cf33b731aa9,0x1c909ac5e42aaa,0x465cd35a721aab,0x445d133b731aac,
    0x465d135a721aad,0x465d535a721aae,0x465d335a721aaf,0x465d731a621ac0,0x465d931a621ac1,0x465db31a621ac2,
    0x465dd31a621ac3,0x545d937b631ac4,0x545d737b631ac5,0x545db37b631ac6,0x545dd37b631ac7,0x565d735a721ac8,
    0x565d935a721ac9,0x565db35a721aca,0x565dd35a721acb,0x445d733b731acc,0x445d933b731acd,0x445dd33b731ace,
    0x445db33b731acf,0x645db37a631ae0,0x645dd37a631ae1,0x645d937a631ae2,0x645d737a631ae3,0x665db31b621ae4,
    0x665dd31b621ae5,0x665d731b621ae6,0x665d931b621ae7,0x745db33a731ae8,0x745dd33a731ae9,0x745d933a731aea,
    0x745d733a731aeb,0x765dd35b721aec,0x765db35b721aed,0x765d935b721aee,0x765d735b721aef,0x1c9089cba62c00,
    0x465cd13d531c01,0x445cf11c421c02,0x465cf13d531c03,0x445d111c421c04,0x465d113d531c05,0x465d313d531c06,
    0x465d513d531c07,0x465d117c431c08,0x445d115d521c09,0x465d517c431c0a,0x465d317c431c0b,0x1c908bc9862c0c,
    0x465cd17c431c0d,0x445cf15d521c0e,0x465cf17c431c0f,0x645d111d421c20,0x765d113c531c21,0x765d313c531c22,
    0x765d513c531c23,0x7c9089c9a62c24,0x765cd13c531c25,0x645cf11d421c26,0x765cf13c531c27,0x765cd17d431c28,
    0x7c908bcb862c29,0x765cf17d431c2a,0x645cf15c521c2b,0x645d115c521c2c,0x765d117d431c2d,0x765d317d431c2e,
    0x765d517d431c2f,0x445d711c421c40,0x445d911c421c41,0x445db11c421c42,0x445dd11c421c43,0x565db13d531c44,
    0x565dd13d531c45,0x565d913d531c46,0x565d713d531c47,0x465d717c431c48,0x465d917c431c49,0x465dd17c431c4a,
    0x465db17c431c4b,0x545db15d521c4c,0x545dd15d521c4d,0x545d715d521c4e,0x545d915d521c4f,0x665db13c531c60,
    0x665dd13c531c61,0x665d913c531c62,0x665d713c531c63,0x645d711d421c64,0x645d911d421c65,0x645db11d421c66,
    0x645dd11d421c67,0x745dd15c521c68,0x745db15c521c69,0x745d915c521c6a,0x745d715c521c6b,0x765d917d431c6c,
    0x765d717d431c6d,0x765db17d431c6e,0x765dd17d431c6f,0x645db37f631c80,0x645dd37f631c81,0x645d937f631c82,
    0x645d737f631c83,0x665db31f621c84,0x665dd31f621c85,0x665d731f621c86,0x665d931f621c87,0x765d935e721c88,
    0x765d735e721c89,0x765dd35e721c8a,0x765db35e721c8b,0x745d933e731c8c,0x745d733e731c8d,0x745db33e731c8e,
    0x745dd33e731c8f,0x465d731e621ca0,0x465d931e621ca1,0x465db31e621ca2,0x465dd31e621ca3,0x545d937e631ca4,
    0x545d737e631ca5,0x545db37e631ca6,0x545dd37e631ca7,0x445dd33f731ca8,0x445db33f731ca9,0x445d733f731caa,
    0x445d933f731cab,0x565db35f721cac,0x565dd35f721cad,0x565d735f721cae,0x565d935f721caf,0x18909bcdc62cc0,
    0x445cd37e631cc1,0x465cf31e621cc2,0x445cf37e631cc3,0x445d337e631cc4,0x445d537e631cc5,0x465d131e621cc6,
    0x445d137e631cc7,0x465d535f721cc8,0x465d335f721cc9,0x445d133f731cca,0x465d135f721ccb,0x1c909acfe42ccc,
    0x465cd35f721ccd,0x465cf35f721cce,0x445cf33f731ccf,0x665d131f621ce0,0x745d137f631ce1,0x665d331f621ce2,
    0x665d531f621ce3,0x665cf31f621ce4,0x745cf37f631ce5,0x5c9098cfc42ce6,0x665cd31f621ce7,0x745cf33e731ce8,
    0x665cf35e721ce9,0x745cd33e731cea,0x789099cde62ceb,0x665d135e721cec,0x745d133e731ced,0x745d333e731cee,
    0x745d533e731cef,0x1c9089cda62e00,0x465cd13e531e01,0x445cf11e421e02,0x465cf13e531e03,0x445d111e421e04,
    0x465d113e531e05,0x465d313e531e06,0x465d513e531e07,0x445d515f521e08,0x445d315f521e09,0x465d117f431e0a,
    0x445d115f521e0b,0x445cf15f521e0c,0x465cf17f431e0d,0x18908acfa42e0e,0x445cd15f521e0f,0x645d111f421e20,
    0x765d113f531e21,0x645d311f421e22,0x645d511f421e23,0x589088cf842e24,0x645cd11f421e25,0x645cf11f421e26,
    0x765cf13f531e27,0x765cf17e431e28,0x645cf15e521e29,0x765cd17e431e2a,0x7c908bcd862e2b,0x765d317e431e2c,
    0x765d517e431e2d,0x645d115e521e2e,0x765d117e431e2f,0x445d711e421e40,0x445d911e421e41,0x445db11e421e42,
    0x445dd11e421e43,0x565db13e531e44,0x565dd13e531e45,0x565d913e531e46,0x565d713e531e47,0x465dd17f431e48,
    0x465db17f431e49,0x465d717f431e4a,0x465d917f431e4b,0x545d715f521e4c,0x545d915f521e4d,0x545db15f521e4e,
    0x545dd15f521e4f,0x665db13f531e60,0x665dd13f531e61,0x665d913f531e62,0x665d713f531e63,0x645d711f421e64,
    0x645d911f421e65,0x645db11f421e66,0x645dd11f421e67,0x745d915e521e68,0x745d715e521e69,0x745dd15e521e6a,
    0x745db15e521e6b,0x765db17e431e6c,0x765dd17e431e6d,0x765d917e431e6e,0x765d717e431e6f,0x465d731c621e80,
    0x465d931c621e81,0x465db31c621e82,0x465dd31c621e83,0x545d937d631e84,0x545d737d631e85,0x545db37d631e86,
    0x545dd37d631e87,0x445d733c731e88,0x445d933c731e89,0x445dd33c731e8a,0x445db33c731e8b,0x565d735d721e8c,
    0x565d935d721e8d,0x565db35d721e8e,0x565dd35d721e8f,0x645db37c631ea0,0x645dd37c631ea1,0x645d937c631ea2,
    0x645d737c631ea3,0x665db31d621ea4,0x665dd31d621ea5,0x665d731d621ea6,0x665d931d621ea7,0x765dd35c721ea8,
    0x765db35c721ea9,0x765d935c721eaa,0x765d735c721eab,0x745db33d731eac,0x745dd33d731ead,0x745d933d731eae,
    0x745d733d731eaf,0x665d131d621ec0,0x745d137c631ec1,0x745d337c631ec2,0x745d537c631ec3,0x665cf31d621ec4,
    0x745cf37c631ec5,0x78909bc9c62ec6,0x745cd37c631ec7,0x745cd33d731ec8,0x789099cbe62ec9,0x745cf33d731eca,
    0x665cf35c721ecb,0x745d333d731ecc,0x745d533d731ecd,0x665d135c721ece,0x745d133d731ecf,0x18909bcbc62ee0,
    0x445cd37d631ee1,0x465cf31c621ee2,0x445cf37d631ee3,0x445d337d631ee4,0x445d537d631ee5,0x465d131c621ee6,
    0x445d137d631ee7,0x445d133c731ee8,0x465d135d721ee9,0x445d533c731eea,0x445d333c731eeb,0x465cf35d721eec,
    0x445cf33c731eed,0x189099c9e62eee,0x445cd33c731eef]

theorem row9_14 : row9 packed9 18 292 matches9_14 = true := by decide +kernel

def matches9_15 : List ℕ :=
  [0x1883f118421001,0x4544a629241002,0x2ac5f1e9431003,0x1888b119142004,0x1888b319342005,0x18c8f11b452006,
    0x18c8f31b652007,0x18893111842008,0x18893113842009,0x18893315a4200a,0x1889311784200b,0x1889311984200c,
    0x1889311b84200d,0x1889311d84200e,0x1889331da4200f,0x188450ad412020,0x28c4739c632021,0x2ac650fc623022,
    0x28d250eb531023,0x2853b118421024,0x2853b318521025,0x3e53b33c631026,0x3e53b17c731027,0x2853f314921028,
    0x2853f315921029,0x2853f11682102a,0x2853f31792102b,0x2853f31d92102c,0x2853f31c92102d,0x2853f31f92102e,
    0x2853f11f82102f,0x1706c62b142040,0x4a8d0acc421041,0x5706c66b342042,0x6a8d1acc521043,0x1a8a31ad164044,
    0x1a94117c162045,0x3a94133c362046,0x3a8a33ed564047,0x2c55d118421048,0x2c55d119421049,0x3c55d31852104a,
    0x2c55d11b42104b,0x2c55d11c42104c,0x2c55d11d42104d,0x2c55d11e42104e,0x3c55d31c52104f,0x1a89f0a8324060,
    0x2c5412a9512061,0x3a89f0e8724062,0x3c5412e9712063,0x3e94537d562064,0x3e8a51ed364065,0x1e8a53ad764066,
    0x1e94513d762067,0x3c56331a721068,0x3c56331b721069,0x2c56311a62106a,0x3c56331972106b,0x3c56331d72106c,
    0x3c56331c72106d,0x3c56331f72106e,0x2c56311d62106f,0x188a10e1c24080,0x2c5432a4c12081,0x388a10e5c24082,
    0x3c5432a6c12083,0x28565114821084,0x28565314921085,0x38565115821086,0x38565315921087,0x188b33a1864088,
    0x18949371a62089,0x38949373a6208a,0x388b33a586408b,0x2c567114c2108c,0x2c567314d2108d,0x3c567315d2108e,
    0x3c567115c2108f,0x188a10a38240a0,0x2c5432e5e120a1,0x388a10e7c240a2,0x3c5432a7c120a3,0x285651168210a4,
    0x285653169210a5,0x385651178210a6,0x385653179210a7,0x38949375a620a8,0x388b33a38640a9,0x188b31e7c640aa,
    0x189491378620ab,0x3c567317d210ac,0x3c567117c210ad,0x2c567116c210ae,0x2c567316d210af,0x188a10edc240c0,
    0x2c5432a8c120c1,0x388a10e9c240c2,0x3c5432aac120c3,0x2856511c8210c4,0x2856531d9210c5,0x3856511d8210c6,
    0x3856531c9210c7,0x2c567118c210c8,0x2c567319d210c9,0x3c567318d210ca,0x3c567119c210cb,0x188b33a98640cc,
    0x1894937ba620cd,0x38949379a620ce,0x388b33ad8640cf,0x188a10efc240e0,0x2c5432a9c120e1,0x388a10af8240e2,
    0x3c5432e9e120e3,0x2856511e8210e4,0x2856531f9210e5,0x3856511f8210e6,0x3856531e9210e7,0x3c56731ad210e8,
    0x3c56711bc210e9,0x2c56711ac210ea,0x2c56731bd210eb,0x3894913d8620ec,0x388b31efc640ed,0x188b33af8640ee,
    0x1894937da620ef,0x1747c5d9215200,0x2859b0a8412201,0x1cccb79d513202,0x3e59b2bc613203,0x4ad78f9a267204,
    0x685ad1ab432205,0x4c5ad19f623206,0x685833a9432207,0x445df118421208,0x445df119421209,0x445df11a42120a,
    0x445df11b42120b,0x445df11c42120c,0x445df11d42120d,0x445df11e42120e,0x445df11f42120f,0x1747c7d9715220,
    0x2859b0e8612221,0x1cccb59d613222,0x3e59b2fc513223,0x685ad3eb632224,0x4ad79d9a567225,0x685831e9632226,
    0x4c5ad39f523227,0x445df318521228,0x445df319521229,0x445df31a52122a,0x445df31b52122b,0x445df31d52122c,
    0x445df31c52122d,0x445df31f52122e,0x445df31e52122f,0x270a25cc245240,0x4e99d5cb713241,0x6714067c523242,
    0x6e8d3ecb623243,0x3518c8ce164244,0x445e1118421245,0x539be5f9153246,0x445e3118421247,0x445e5118421248,
    0x445e5119421249,0x445e511a42124a,0x445e511b42124b,0x445e511c42124c,0x445e511d42124d,0x445e511e42124e,
    0x445e511f42124f,0x2714063c623260,0x4e8d2ecb523261,0x670a27cc745262,0x6e99d7cb413263,0x545e3318521264,
    0x339be7b9253265,0x545e1318521266,0x7518d8ce564267,0x545e531a521268,0x545e531b521269,0x545e531852126a,
    0x545e531952126b,0x545e531f52126c,0x545e531e52126d,0x545e531d52126e,0x545e531c52126f,0x1515a622814280,
    0x285a90e5a12281,0x5515a626814282,0x385a90e7a12283,0x445e7118421284,0x445e731a521285,0x545e7119421286,
    0x545e731b521287,0x445e9118421288,0x545e931b521289,0x445e931a52128a,0x545e911942128b,0x5c58b39db2328c,
    0x4c5b339e92328d,0x5c5b339d92328e,0x4c58b39eb2328f,0x1515a662c142a0,0x285a90a58122a1,0x5515a6278142a2,
    0x385a90e6a122a3,0x445e711a4212a4,0x445e73185212a5,0x545e711b4212a6,0x545e73195212a7,0x445e93185212a8,
    0x545e911b4212a9,0x445e911a4212aa,0x545e93195212ab,0x5c5b339f9232ac,0x4c58b39cb232ad,0x5c58b39fb232ae,
    0x4c5b339c9232af,0x1515a62a8142c0,0x285a90efa122c1,0x5515a62e8142c2,0x385a90eda122c3,0x445e711c4212c4,
    0x445e731f5212c5,0x545e711d4212c6,0x545e731e5212c7,0x4c58b1948232c8,0x5c5b3195a232c9,0x5c5b33949232ca,
    0x4c58b395b232cb,0x445e911c4212cc,0x545e931e5212cd,0x445e931f5212ce,0x545e911d4212cf,0x1515a62b8142e0,
    0x285a90eea122e1,0x5515a66ac142e2,0x385a90af8122e3,0x445e711e4212e4,0x445e731d5212e5,0x545e711f4212e6,
    0x545e731c5212e7,0x5c5b33969232e8,0x4c58b397b232e9,0x5c58b394b232ea,0x4c5b33959232eb,0x445e931d5212ec,
    0x545e911f4212ed,0x445e911e4212ee,0x545e931c5212ef,0x1505054f142400,0x1519aa1e142401,0x7505074f342402,
    0x7519ba1e342403,0x15cccb98153404,0x15d9ab18163405,0x45d9b918263406,0x45ccd998253407,0x445eb118421408,
    0x445eb119421409,0x745eb31852140a,0x445eb11b42140b,0x445eb11c42140c,0x445eb11d42140d,0x445eb11e42140e,
    0x745eb31c52140f,0x1513a54e214420,0x231b462e241421,0x7513a74e614422,0x731b466e341423,0x445ed118421424,
    0x399b8ce8427425,0x199b9ca8327426,0x745ed318521427,0x445ef118421428,0x445ef119421429,0x745ef31852142a,
    0x445ef11b42142b,0x445ef11c42142c,0x445ef11d42142d,0x445ef11e42142e,0x745ef31c52142f,0x17c7072e143440,
    0x27d9cae9173441,0x6312a62d241442,0x631a26fe341443,0x17cd2f2e163444,0x27cd3d6e263445,0x671a5dd9362446,
    0x571a4fd9162447,0x445f1118421448,0x445f1119421449,0x645f131a52144a,0x445f111b42144b,0x445f111c42144c,
    0x445f111d42144d,0x445f111e42144e,0x645f131e52144f,0x17d445f9325460,0x331bc6ab241461,0x6314a629271462,
    0x731c06bb241463,0x445f3118421464,0x645f3318521465,0x4f5c371c245466,0x3f5c351c745467,0x445f5118421468,
    0x445f5119421469,0x645f531a52146a,0x445f511b42146b,0x445f511c42146c,0x445f511d42146d,0x445f511e42146e,
    0x645f531e52146f,0x33150665381480,0x231cc624281481,0x73150664381482,0x631cc625281483,0x445f7118421484,
    0x645f7319521485,0x545f7119421486,0x745f7318521487,0x445f9118421488,0x645f9319521489,0x745f931852148a,
    0x545f911942148b,0x445fb11842148c,0x445fd11842148d,0x545fd11942148e,0x545fb11942148f,0x2315062c2814a0,
    0x331cc66d3814a1,0x7315066c3814a2,0x631cc62d2814a3,0x445f711a4214a4,0x645f731b5214a5,0x545f711b4214a6,
    0x745f731a5214a7,0x745f931a5214a8,0x545f911b4214a9,0x445f911a4214aa,0x645f931b5214ab,0x545fd11b4214ac,
    0x545fb11b4214ad,0x645fb31b5214ae,0x645fd31b5214af,0x231506262814c0,0x331cc6663814c1,0x731506673814c2,
    0x631cc6272814c3,0x445f711c4214c4,0x645f731c5214c5,0x545f711d4214c6,0x745f731d5214c7,0x645fb31c5214c8,
    0x645fd31c5214c9,0x545fd11d4214ca,0x545fb11d4214cb,0x445f911c4214cc,0x645f931c5214cd,0x745f931d5214ce,
    0x545f911d4214cf,0x3315066e3814e0,0x231cc62e2814e1,0x7315066f3814e2,0x631cc62f2814e3,0x445f711e4214e4,
    0x645f731e5214e5,0x545f711f4214e6,0x745f731f5214e7,0x545fd11f4214e8,0x545fb11f4214e9,0x445fb11e4214ea,
    0x445fd11e4214eb,0x745f931f5214ec,0x545f911f4214ed,0x445f911e4214ee,0x645f931e5214ef,0x1509854f234600,
    0x445ff118421601,0x45d3a7ae416602,0x1bdb8be8465603,0x27982d4b156604,0x5f1b9e6c673605,0x19cdfd1d456606,
    0x7d5b95fb245607,0x44601118421608,0x44601119421609,0x4460111a42160a,0x4460111b42160b,0x4460111c42160c,
    0x4460111d42160d,0x4460111e42160e,0x4460111f42160f,0x15d3a5ee216620,0x3bdb99a8165621,0x7509874f634622,
    0x745ff318521623,0x4d5b97bb745624,0x29cdef1d256625,0x6f1b8e2c573626,0x77983f4b756627,0x7460131a521628,
    0x7460131b521629,0x7460131852162a,0x7460131952162b,0x7460131f52162c,0x7460131e52162d,0x7460131d52162e,
    0x7460131c52162f,0x27ca45ee247640,0x44603118421641,0x7514c62f472642,0x2f1c2f9a562643,0x2358e5e9143644,
    0x59dbc9f8425645,0x53dc25ce152646,0x5890354d724647,0x44605118421648,0x44605119421649,0x4460511a42164a,
    0x4460511b42164b,0x4460511c42164c,0x4460511d42164d,0x4460511e42164e,0x4460511f42164f,0x17ca47ae547660,
    0x64603318521661,0x5514c66f672662,0x5f1c3d9a762663,0x19dbdbb8125664,0x3358e7a9243665,0x1890374d324666,
    0x43dc27ce352667,0x64605318521668,0x64605319521669,0x6460531a52166a,0x6460531b52166b,0x6460531d52166c,
    0x6460531c52166d,0x6460531f52166e,0x6460531e52166f,0x2316a628261680,0x44607118421681,0x6316a629261682,
    0x54607119421683,0x44609118421684,0x6460931b521685,0x54609119421686,0x7460931a521687,0x4460b118421688,
    0x4460d118421689,0x5460d11942168a,0x5460b11942168b,0x4460f11842168c,0x7460f31a52168d,0x6460f31b52168e,
    0x5460f11942168f,0x2316a62e2616a0,0x4460711a4216a1,0x6316a62f2616a2,0x5460711b4216a3,0x4460911a4216a4,
    0x646093195216a5,0x5460911b4216a6,0x746093185216a7,0x5460d11b4216a8,0x5460b11b4216a9,0x7460b3185216aa,
    0x7460d3185216ab,0x6460f3195216ac,0x5460f11b4216ad,0x4460f11a4216ae,0x7460f3185216af,0x3316a66c3616c0,
    0x6460731e5216c1,0x6316a62b2616c2,0x5460711d4216c3,0x4460911c4216c4,0x6460931e5216c5,0x5460911d4216c6,
    0x7460931f5216c7,0x4460f11c4216c8,0x7460f31f5216c9,0x6460f31e5216ca,0x5460f11d4216cb,0x4460b11c4216cc,
    0x4460d11c4216cd,0x5460d11d4216ce,0x5460b11d4216cf,0x2316a62c2616e0,0x4460711e4216e1,0x6316a62d2616e2,
    0x5460711f4216e3,0x4460911e4216e4,0x6460931c5216e5,0x5460911f4216e6,0x7460931d5216e7,0x6460f31c5216e8,
    0x5460f11f4216e9,0x4460f11e4216ea,0x7460f31d5216eb,0x6460d31c5216ec,0x6460b31c5216ed,0x4460b11e4216ee,
    0x4460d11e4216ef,0x150be541284800,0x44611118421801,0x55152621482802,0x44613118421803,0x151928c2184804,
    0x44615118421805,0x439d0544192806,0x44617118421807,0x1890b541824808,0x44619118421809,0x4461b11842180a,
    0x4461d11842180b,0x4461f11842180c,0x4462111842180d,0x4462311842180e,0x4462511842180f,0x15164542418820,
    0x44627118421821,0x5516c631864822,0x44629118421823,0x4462b118421824,0x4462d118421825,0x4462f118421826,
    0x44631118421827,0x44633118421828,0x44635118421829,0x4463711842182a,0x4463911842182b,0x4463b11842182c,
    0x4463d11842182d,0x4463f11842182e,0x4464111842182f,0x350be545284840,0x64611119421841,0x75152623482842,
    0x64613119421843,0x351928c6184844,0x64615119421845,0x539d0546192846,0x64617119421847,0x64619119421848,
    0x5890b545824849,0x6461d11942184a,0x6461b11942184b,0x6462111942184c,0x6461f11942184d,0x6462511942184e,
    0x6462311942184f,0x3516454a418860,0x64627119421861,0x7516c635864862,0x64629119421863,0x6462b119421864,
    0x6462d119421865,0x6462f119421866,0x64631119421867,0x64635119421868,0x64633119421869,0x6463911942186a,
    0x6463711942186b,0x6463d11942186c,0x6463b11942186d,0x6464111942186e,0x6463f11942186f,0x150be741684880,
    0x44611318521881,0x55152661682882,0x44613318521883,0x44615318521884,0x151938c2584885,0x44617318521886,
    0x439d0744392887,0x1890b741c24888,0x44619318521889,0x4461b31852188a,0x4461d31852188b,0x4462131852188c,
    0x4461f31852188d,0x4462531852188e,0x4462331852188f,0x15164742c188a0,0x446273185218a1,0x5516c671c648a2,
    0x446293185218a3,0x4462d3185218a4,0x4462b3185218a5,0x446313185218a6,0x4462f3185218a7,0x446333185218a8,
    0x446353185218a9,0x446373185218aa,0x446393185218ab,0x4463d3185218ac,0x4463b3185218ad,0x446413185218ae,
    0x4463f3185218af,0x351526636828c0,0x746133195218c1,0x750be7456848c2,0x746113195218c3,0x746173195218c4,
    0x339d07463928c5,0x746153195218c6,0x751938c65848c7,0x7461d3195218c8,0x7461b3195218c9,0x746193195218ca,
    0x7890b745c248cb,0x746233195218cc,0x746253195218cd,0x7461f3195218ce,0x746213195218cf,0x3516c675c648e0,
    0x746293195218e1,0x7516474ac188e2,0x746273195218e3,0x746313195218e4,0x7462f3195218e5,0x7462d3195218e6,
    0x7462b3195218e7,0x746393195218e8,0x746373195218e9,0x746353195218ea,0x746333195218eb,0x7463f3195218ec,
    0x746413195218ed,0x7463b3195218ee,0x7463d3195218ef,0x150be549284a00,0x4461111a421a01,0x55152629482a02,
    0x4461311a421a03,0x151928ca184a04,0x4461511a421a05,0x439d054d192a06,0x4461711a421a07,0x4461b11a421a08,
    0x4461d11a421a09,0x1890b543824a0a,0x4461911a421a0b,0x4462311a421a0c,0x4462511a421a0d,0x4461f11a421a0e,
    0x4462111a421a0f,0x15164543418a20,0x4462711a421a21,0x5516c637864a22,0x4462911a421a23,0x4462b11a421a24,
    0x4462d11a421a25,0x4462f11a421a26,0x4463111a421a27,0x4463711a421a28,0x4463911a421a29,0x4463311a421a2a,
    0x4463511a421a2b,0x4463f11a421a2c,0x4464111a421a2d,0x4463b11a421a2e,0x4463d11a421a2f,0x350be54d284a40,
    0x6461111b421a41,0x7515262b482a42,0x6461311b421a43,0x351928ce184a44,0x6461511b421a45,0x539d054f192a46,
    0x6461711b421a47,0x6461d11b421a48,0x6461b11b421a49,0x6461911b421a4a,0x5890b547824a4b,0x6462511b421a4c,
    0x6462311b421a4d,0x6462111b421a4e,0x6461f11b421a4f,0x3516454b418a60,0x6462711b421a61,0x7516c633864a62,
    0x6462911b421a63,0x6462b11b421a64,0x6462d11b421a65,0x6462f11b421a66,0x6463111b421a67,0x6463911b421a68,
    0x6463711b421a69,0x6463511b421a6a,0x6463311b421a6b,0x6464111b421a6c,0x6463f11b421a6d,0x6463d11b421a6e,
    0x6463b11b421a6f,0x15164743c18a80,0x4462731a521a81,0x5516c677c64a82,0x4462931a521a83,0x4462d31a521a84,
    0x4462b31a521a85,0x4463131a521a86,0x4462f31a521a87,0x4463731a521a88,0x4463931a521a89,0x4463331a521a8a,
    0x4463531a521a8b,0x4464131a521a8c,0x4463f31a521a8d,0x4463d31a521a8e,0x4463b31a521a8f,0x150be749684aa0,
    0x4461131a521aa1,0x55152669682aa2,0x4461331a521aa3,0x4461531a521aa4,0x151938ca584aa5,0x4461731a521aa6,
    0x439d074d392aa7,0x4461b31a521aa8,0x4461d31a521aa9,0x1890b743c24aaa,0x4461931a521aab,0x4462531a521aac,
    0x4462331a521aad,0x4462131a521aae,0x4461f31a521aaf,0x3516c673c64ac0,0x7462931b521ac1,0x7516474bc18ac2,
    0x7462731b521ac3,0x7463131b521ac4,0x7462f31b521ac5,0x7462d31b521ac6,0x7462b31b521ac7,0x7463531b521ac8,
    0x7463331b521ac9,0x7463931b521aca,0x7463731b521acb,0x7463b31b521acc,0x7463d31b521acd,0x7463f31b521ace,
    0x7464131b521acf,0x3515266b682ae0,0x7461331b521ae1,0x750be74d684ae2,0x7461131b521ae3,0x7461731b521ae4,
    0x339d074f392ae5,0x7461531b521ae6,0x751938ce584ae7,0x7461931b521ae8,0x7890b747c24ae9,0x7461d31b521aea,
    0x7461b31b521aeb,0x7461f31b521aec,0x7462131b521aed,0x7462331b521aee,0x7462531b521aef,0x150be543284c00,
    0x4461111c421c01,0x55152625482c02,0x4461311c421c03,0x151928c3184c04,0x4461511c421c05,0x439d0545192c06,
    0x4461711c421c07,0x4461f11c421c08,0x4462111c421c09,0x4462311c421c0a,0x4462511c421c0b,0x1890b549824c0c,
    0x4461911c421c0d,0x4461b11c421c0e,0x4461d11c421c0f,0x15164546418c20,0x4462711c421c21,0x5516c639864c22,
    0x4462911c421c23,0x4462b11c421c24,0x4462d11c421c25,0x4462f11c421c26,0x4463111c421c27,0x4463b11c421c28,
    0x4463d11c421c29,0x4463f11c421c2a,0x4464111c421c2b,0x4463311c421c2c,0x4463511c421c2d,0x4463711c421c2e,
    0x4463911c421c2f,0x350be547284c40,0x6461111d421c41,0x75152627482c42,0x6461311d421c43,0x351928c7184c44,
    0x6461511d421c45,0x539d0547192c46,0x6461711d421c47,0x6462111d421c48,0x6461f11d421c49,0x6462511d421c4a,
    0x6462311d421c4b,0x6461911d421c4c,0x5890b54d824c4d,0x6461d11d421c4e,0x6461b11d421c4f,0x3516454e418c60,
    0x6462711d421c61,0x7516c63d864c62,0x6462911d421c63,0x6462b11d421c64,0x6462d11d421c65,0x6462f11d421c66,
    0x6463111d421c67,0x6463d11d421c68,0x6463b11d421c69,0x6464111d421c6a,0x6463f11d421c6b,0x6463511d421c6c,
    0x6463311d421c6d,0x6463911d421c6e,0x6463711d421c6f,0x35152665682c80,0x7461331c521c81,0x750be743684c82,
    0x7461131c521c83,0x7461731c521c84,0x339d0745392c85,0x7461531c521c86,0x751938c3584c87,0x7462331c521c88,
    0x7462531c521c89,0x7461f31c521c8a,0x7462131c521c8b,0x7461d31c521c8c,0x7461b31c521c8d,0x7461931c521c8e,
    0x7890b749c24c8f,0x3516c679c64ca0,0x7462931c521ca1,0x75164746c18ca2,0x7462731c521ca3,0x7463131c521ca4,
    0x7462f31c521ca5,0x7462d31c521ca6,0x7462b31c521ca7,0x7463f31c521ca8,0x7464131c521ca9,0x7463b31c521caa,
    0x7463d31c521cab,0x7463931c521cac,0x7463731c521cad,0x7463531c521cae,0x7463331c521caf,0x150be747684cc0,
    0x4461131d521cc1,0x55152667682cc2,0x4461331d521cc3,0x4461531d521cc4,0x151938c7584cc5,0x4461731d521cc6,
    0x439d0747392cc7,0x4462131d521cc8,0x4461f31d521cc9,0x4462531d521cca,0x4462331d521ccb,0x1890b74dc24ccc,
    0x4461931d521ccd,0x4461b31d521cce,0x4461d31d521ccf,0x1516474ec18ce0,0x4462731d521ce1,0x5516c67dc64ce2,
    0x4462931d521ce3,0x4462d31d521ce4,0x4462b31d521ce5,0x4463131d521ce6,0x4462f31d521ce7,0x4463d31d521ce8,
    0x4463b31d521ce9,0x4464131d521cea,0x4463f31d521ceb,0x4463331d521cec,0x4463531d521ced,0x4463731d521cee,
    0x4463931d521cef,0x150be54b284e00,0x4461111e421e01,0x5515262d482e02,0x4461311e421e03,0x151928cb184e04,
    0x4461511e421e05,0x439d054c192e06,0x4461711e421e07,0x4462311e421e08,0x4462511e421e09,0x4461f11e421e0a,
    0x4462111e421e0b,0x4461b11e421e0c,0x4461d11e421e0d,0x1890b54b824e0e,0x4461911e421e0f,0x15164547418e20,
    0x4462711e421e21,0x5516c63f864e22,0x4462911e421e23,0x4462b11e421e24,0x4462d11e421e25,0x4462f11e421e26,
    0x4463111e421e27,0x4463f11e421e28,0x4464111e421e29,0x4463b11e421e2a,0x4463d11e421e2b,0x4463711e421e2c,
    0x4463911e421e2d,0x4463311e421e2e,0x4463511e421e2f,0x350be54f284e40,0x6461111f421e41,0x7515262f482e42,
    0x6461311f421e43,0x351928cf184e44,0x6461511f421e45,0x539d054e192e46,0x6461711f421e47,0x6462511f421e48,
    0x6462311f421e49,0x6462111f421e4a,0x6461f11f421e4b,0x6461d11f421e4c,0x6461b11f421e4d,0x6461911f421e4e,
    0x5890b54f824e4f,0x3516454f418e60,0x6462711f421e61,0x7516c63b864e62,0x6462911f421e63,0x6462b11f421e64,
    0x6462d11f421e65,0x6462f11f421e66,0x6463111f421e67,0x6464111f421e68,0x6463f11f421e69,0x6463d11f421e6a,
    0x6463b11f421e6b,0x6463911f421e6c,0x6463711f421e6d,0x6463511f421e6e,0x6463311f421e6f,0x3516c67fc64e80,
    0x7462931e521e81,0x75164747c18e82,0x7462731e521e83,0x7463131e521e84,0x7462f31e521e85,0x7462d31e521e86,
    0x7462b31e521e87,0x7463b31e521e88,0x7463d31e521e89,0x7463f31e521e8a,0x7464131e521e8b,0x7463531e521e8c,
    0x7463331e521e8d,0x7463931e521e8e,0x7463731e521e8f,0x3515266d682ea0,0x7461331e521ea1,0x750be74b684ea2,
    0x7461131e521ea3,0x7461731e521ea4,0x339d074c392ea5,0x7461531e521ea6,0x751938cb584ea7,0x7461f31e521ea8,
    0x7462131e521ea9,0x7462331e521eaa,0x7462531e521eab,0x7461931e521eac,0x7890b74bc24ead,0x7461d31e521eae,
    0x7461b31e521eaf,0x1516474fc18ec0,0x4462731f521ec1,0x5516c67bc64ec2,0x4462931f521ec3,0x4462d31f521ec4,
    0x4462b31f521ec5,0x4463131f521ec6,0x4462f31f521ec7,0x4464131f521ec8,0x4463f31f521ec9,0x4463d31f521eca,
    0x4463b31f521ecb,0x4463731f521ecc,0x4463931f521ecd,0x4463331f521ece,0x4463531f521ecf,0x150be74f684ee0,
    0x4461131f521ee1,0x5515266f682ee2,0x4461331f521ee3,0x4461531f521ee4,0x151938cf584ee5,0x4461731f521ee6,
    0x439d074e392ee7,0x4462531f521ee8,0x4462331f521ee9,0x4462131f521eea,0x4461f31f521eeb,0x4461b31f521eec,
    0x4461d31f521eed,0x1890b74fc24eee,0x4461931f521eef]

theorem row9_15 : row9 packed9 18 320 matches9_15 = true := by decide +kernel

end Audit43.Binary.Eight.Links
end

-- LinksRows9_4
/-! Explicit witnesses for all nonzero extensions of a pair of equations. -/
noncomputable section
namespace Audit43.Binary.Eight.Links

set_option maxRecDepth 20000
set_option maxHeartbeats 5000000

def matches9_16 : List ℕ :=
  [0x18841118421001,0x2ec610e6821002,0x2ec611ee831003,0x1a88d119142004,0x1e88d11d342005,0x1cc9135e452006,
    0x1ac9135b652007,0x1a893111842008,0x1a893153842009,0x1e893115a4200a,0x1e893157a4200b,0x1a89313986200c,
    0x1a89317b86200d,0x1e89317da6200e,0x1e89313fa6200f,0x188492a6812020,0x388493ae832021,0x2cc690b6e23022,
    0x28529118421023,0x2853d118421024,0x2a53d11a521025,0x2e53d31e621026,0x2c53d31c721027,0x2c53f314b21028,
    0x2c53f355b21029,0x2e53f316a2102a,0x2e53f357a2102b,0x3c53f37eb3102c,0x3c53f33fb3102d,0x3e53f33ca3102e,
    0x3e53f37da3102f,0x1e8af0ee124040,0x1e94335c142041,0x3a8af0ec524042,0x3a943358342043,0x1e8af1ef164044,
    0x1e94337d162045,0x3a943339362046,0x3a8af3ed564047,0x4a8d68c8421048,0x6e8d6acb521049,0x6a8d78c852104a,
    0x4e8d7acb42104b,0x3e55b17a53104c,0x2c55b17943104d,0x2e55b31e42104e,0x2e55b33a43104f,0x1a8ab0a8324060,
    0x1e94731e542061,0x3e8ab0aa724062,0x3a94731a742063,0x3e94733b562064,0x3a8ab1ab364065,0x1e8ab3a9764066,
    0x1a94737f762067,0x3e55f11a721068,0x2c55f159621069,0x2e55f31a62106a,0x3c55f35972106b,0x3e56137963106c,
    0x2c56137a73106d,0x3e56115f72106e,0x2e56113973106f,0x188a70e1c24080,0x2c5472a4c12081,0x388a72e5c24082,
    0x3c5470a6c12083,0x2c565134c31084,0x2c565374d31085,0x3c565175c31086,0x3c565335d31087,0x1a8b31e1d64088,
    0x2c5491e4e32089,0x3c5493e6e3208a,0x3a8b33e5d6408b,0x2c569114c2108c,0x2c569314d2108d,0x3c569355d2108e,
    0x3c569155c2108f,0x1c8a70e38240a0,0x2e5472a5e120a1,0x3c8a72e78240a2,0x3e5470a7e120a3,0x2e565377c310a4,
    0x2e565137d310a5,0x3e565336c310a6,0x3e565176d310a7,0x3e5493e5c320a8,0x3e8b33e39640a9,0x1e8b31e79640aa,
    0x2e5491e7c320ab,0x3e569157d210ac,0x3e569357c210ad,0x2e569316c210ae,0x2e569116d210af,0x1a8b30ecd240c0,
    0x2c5490eae120c1,0x3a8b32e8d240c2,0x3c5492e8e120c3,0x2c569138c310c4,0x2c569339d310c5,0x3c569179c310c6,
    0x3c569378d310c7,0x2c565118c210c8,0x2c565359d210c9,0x3c565318d210ca,0x3c565159c210cb,0x188a71edc640cc,
    0x2c5473a8c320cd,0x3c5471aac320ce,0x388a73e9c640cf,0x1e8b32ea9240e0,0x2e5492e9c120e1,0x3e8b30ee9240e2,
    0x3e5490ebc120e3,0x2e56937bc310e4,0x2e56917ad310e5,0x3e56933ac310e6,0x3e56913bd310e7,0x3e56511ad210e8,
    0x3e56535bc210e9,0x2e56531ac210ea,0x2e56515bd210eb,0x3e5473abe320ec,0x3c8a71eb8640ed,0x1c8a73ef8640ee,
    0x2e5471a9e320ef,0x1c8d8545a12200,0x3c59f0f6d13201,0x188d9546812202,0x3e59f2b4e13203,0x285e70a8412204,
    0x2a5e70a9612205,0x285e72aa412206,0x2a5e72ab612207,0x285e50a4812208,0x2a5e52a7a12209,0x2a5e50a5a1220a,
    0x285e52a681220b,0x6a58b3ad63220c,0x685b31ac43220d,0x6a5b31af63220e,0x6858b3ae43220f,0x1c8d8745812220,
    0x3c59f0b6e13221,0x188d9746a12222,0x3e59f2f4d13223,0x2a5e70e9412224,0x285e70e8612225,0x2a5e72eb412226,
    0x285e72ea612227,0x285e50e4a12228,0x2a5e52e7812229,0x2a5e50e581222a,0x285e52e6a1222b,0x685b33ec63222c,
    0x6a58b1ed43222d,0x6858b1ee63222e,0x6a5b33ef43222f,0x3a58b2ab612240,0x285b30a8412241,0x3a58b0a9612242,
    0x285b32aa412243,0x685e51ac832244,0x7a5e53ada32245,0x685e53ae832246,0x7a5e51afa32247,0x7c8d8d4fa32248,
    0x5c59f1dbd23249,0x5c59f398d2324a,0x7c8d9d4da3224b,0x685e71ac43224c,0x7a5e71af63224d,0x7a5e73ad63224e,
    0x685e73ae43224f,0x2a58b0e9412260,0x385b32ea612261,0x2a58b2eb412262,0x385b30e8612263,0x6a5e53ef832264,
    0x785e51eea32265,0x6a5e51ed832266,0x785e53eca32267,0x4c59f198e23268,0x5c8d8f4d832269,0x5c8d9f4f83226a,
    0x4c59f3dbe2326b,0x785e71ee63226c,0x6a5e71ed43226d,0x6a5e73ef43226e,0x785e73ec63226f,0x2ed7b4e5816280,
    0x3a5af2e7812281,0x2e5852f4913282,0x2e5af0f7a13283,0x5ed7bded876284,0x6a5af3ef832285,0x5e5af1dda23286,
    0x5e5853dd923287,0x2c5df0b4c13288,0x5c5df3dbc23289,0x2e5df0f5c1328a,0x3e5df2b6c1328b,0x4464311842128c,
    0x7464317d43128d,0x4664331a42128e,0x5664335b42128f,0x28d7b4e4e162a0,0x385af2e6a122a1,0x2c5852f5a132a2,
    0x2c5af0f69132a3,0x785af1eea322a4,0x68d7afece762a5,0x4c58519ca232a6,0x4c5af39c9232a7,0x2c5df0f4f132a8,
    0x5c5df1dbf232a9,0x2e5df0b5f132aa,0x3e5df2f6f132ab,0x7464333d5312ac,0x446433185212ad,0x5664315b5212ae,
    0x4664311a5212af,0x3e5872bac132c0,0x3e5b10fbf132c1,0x3c5890f8e132c2,0x5c5891d6e232c3,0x446451184212c4,
    0x446471184212c5,0x446491184212c6,0x6464913c4312c7,0x4c5e71948232c8,0x5c5e73d78232c9,0x4e5e73968232ca,
    0x5e5e71d58232cb,0x2c5e70bc8132cc,0x3c5e72ff8132cd,0x2e5e70fd8132ce,0x3e5e72be8132cf,0x2e5890f9d132e0,
    0x5e589397d232e1,0x2c5872bbf132e2,0x2c5b10fac132e3,0x6664917e5312e4,0x5664911a5212e5,0x5664711a5212e6,
    0x5664511a5212e7,0x5e5e7196b232e8,0x4e5e73d5b232e9,0x5c5e7394b232ea,0x4c5e71d7b232eb,0x2e5e72feb132ec,
    0x3e5e70bdb132ed,0x2c5e72bfb132ee,0x3c5e70fcb132ef,0x15ce89e31f5400,0x151a8a351a2401,0x671f1912584402,
    0x671f19375c4403,0x15ce8ae71a5404,0x151a8a56182405,0x671f1956584406,0x671f19735c4407,0x171f0b12184408,
    0x171f0b771c4409,0x45ce9ba34f540a,0x751a9a753a240b,0x171f0b331c440c,0x171f0b5618440d,0x751a9a5638240e,
    0x45ce9aa74a540f,0x18a2a548214420,0x38a2ad4a254421,0x4464b118421422,0x4464d118421423,0x18a2b54c214424,
    0x38a2bd4e254425,0x5464b17d431426,0x5464d17d431427,0x7464b318521428,0x7464d318521429,0x78a2a74861442a,
    0x58a2bf4a65442b,0x6464d33d53142c,0x6464b33d53142d,0x58a2af4e65442e,0x78a2b74c61442f,0x1bce9bac1f5440,
    0x1d1a9a7f1a2441,0x6f1f0b1a584442,0x6f1f0b7b5c4443,0x1bce99a91f5444,0x1d1a9a3d1a2445,0x6f1f0b5e584446,
    0x6f1f0b3f5c4447,0x4bce89ec4f5448,0x7d1a8a3f3a2449,0x1f1f191a18444a,0x1f1f193b1c444b,0x7d1a8a7d3a244c,
    0x4bce8be94f544d,0x1f1f197f1c444e,0x1f1f195e18444f,0x1ca2a749214460,0x3ca2bf4f254461,0x4664b31a421462,
    0x4664d31a421463,0x1ca2b74d214464,0x3ca2af4b254465,0x4664b35b421466,0x4664d35b421467,0x7ca2a549614468,
    0x5ca2ad4f654469,0x7664b11a52146a,0x7664d11a52146b,0x5ca2bd4b65446c,0x7ca2b54d61446d,0x7664d15b52146e,
    0x7664b15b52146f,0x151d6541284480,0x4464f118421481,0x47a41d125f6482,0x44651118421483,0x27a40d545f6484,
    0x54651159421485,0x551d7545284486,0x5464f159421487,0x17a40f123f6488,0x74651318521489,0x751d674168448a,
    0x7464f31852148b,0x6464f35952148c,0x351d774568448d,0x6465135952148e,0x77a41f543f648f,0x1ba405783964a0,
    0x7665117e5314a1,0x7664f17e5314a2,0x7d1d7d4b6c44a3,0x6664f13f5314a4,0x3d1d6d4f6c44a5,0x7ba4153e3964a6,
    0x6665113f5314a7,0x5664f33e4314a8,0x5d1d6f4b2c44a9,0x2ba407385964aa,0x5665133e4314ab,0x4665137f4314ac,
    0x4ba4177e5964ad,0x1d1d7f4f2c44ae,0x4664f37f4314af,0x17a407313964c0,0x7465133d5314c1,0x7464f33d5314c2,
    0x751d6f476c44c3,0x6464f37c5314c4,0x351d7f436c44c5,0x77a417773964c6,0x6465137c5314c7,0x27a405715964c8,
    0x5465117d4314c9,0x5464f17d4314ca,0x551d7d472c44cb,0x151d6d432c44cc,0x4464f13c4314cd,0x4465113c4314ce,
    0x47a415375964cf,0x1d1d67492844e0,0x4664f31a4214e1,0x4ba40f1d5f64e2,0x4665131a4214e3,0x2ba41f5b5f64e4,
    0x5665135b4214e5,0x5d1d774d2844e6,0x5664f35b4214e7,0x7d1d65496844e8,0x7664f11a5214e9,0x1ba41d1d3f64ea,
    0x7665111a5214eb,0x6665115b5214ec,0x7ba40d5b3f64ed,0x6664f15b5214ee,0x3d1d754d6844ef,0x189148c8542600,
    0x18a068c8641601,0x44653118421602,0x4665313f531603,0x44653159421604,0x4665317e531605,0x1c914bc9762606,
    0x1ca06bca751607,0x44655118421608,0x44657118421609,0x6aa2e74871460a,0x6ea2ff4e35460b,0x6ea2ef4a35460c,
    0x6aa2f74c71460d,0x4465715942160e,0x4465515942160f,0x1aa2e548314620,0x3ea2ed4e754621,0x74655318521622,
    0x74657318521623,0x74655359521624,0x74657359521625,0x1aa2f54c314626,0x3ea2fd4a754627,0x74653318521628,
    0x6665337f431629,0x789158c874262a,0x78a078c874162b,0x78a07ac974162c,0x78915aca74262d,0x6665333e43162e,
    0x7465335952162f,0x1ea2e749314640,0x3aa2ff4b754641,0x7665511a521642,0x7665711a521643,0x7665515b521644,
    0x7665715b521645,0x1ea2f74d314646,0x3aa2ef4f754647,0x7c9148cc742648,0x7ca068cc741649,0x7665311a52164a,
    0x6465313c43164b,0x6465317d43164c,0x7665315b52164d,0x7ca06acd74164e,0x7c914ace74264f,0x18915bcd762660,
    0x18a07bce751661,0x4665331a421662,0x4465337c531663,0x4665335b421664,0x4465333d531665,0x1c915ace542666,
    0x1ca07acd641667,0x6ea2e549714668,0x6aa2ed4b354669,0x4465533d53166a,0x4465733d53166b,0x4665735b42166c,
    0x4665535b42166d,0x6aa2fd4f35466e,0x6ea2f54d71466f,0x44659118421680,0x4465b118421681,0x4465d118421682,
    0x7465d17d431683,0x6465913c431684,0x6465b13c431685,0x5465d159421686,0x6465d13c431687,0x4465f118421688,
    0x44661118421689,0x4466311842168a,0x6466313c43168b,0x7466117d43168c,0x7465f17d43168d,0x7466317d43168e,
    0x5466315942168f,0x746633185216a0,0x5466337c5316a1,0x7465f3185216a2,0x746613185216a3,0x646633595216a4,
    0x4466333d5316a5,0x4465f33d5316a6,0x4466133d5316a7,0x7465d3185216a8,0x4465d33d5316a9,0x746593185216aa,
    0x7465b3185216ab,0x5465d37c5316ac,0x6465d3595216ad,0x5465b37c5316ae,0x5465937c5316af,0x4665931a4216c0,
    0x4665b31a4216c1,0x4665d31a4216c2,0x7665d33e4316c3,0x5665935b4216c4,0x5665b35b4216c5,0x5665d35b4216c6,
    0x6665d37f4316c7,0x4666331a4216c8,0x6666337f4316c9,0x4665f31a4216ca,0x4666131a4216cb,0x7666333e4316cc,
    0x5666335b4216cd,0x5666135b4216ce,0x5665f35b4216cf,0x7666311a5216e0,0x5666313f5316e1,0x7665f11a5216e2,
    0x7666111a5216e3,0x6666315b5216e4,0x4666317e5316e5,0x6665f15b5216e6,0x6666115b5216e7,0x7665911a5216e8,
    0x7665b11a5216e9,0x7665d11a5216ea,0x4665d17e5316eb,0x6665b15b5216ec,0x6665915b5216ed,0x5665d13f5316ee,
    0x6665d15b5216ef,0x150f2541284800,0x18a268c2841801,0x551ce621482802,0x67221634685803,0x151c68c2184804,
    0x27e2df242e7805,0x44665118421806,0x44667118421807,0x18917541824808,0x1aa28ac2841809,0x4763771268380a,
    0x4466911842180b,0x17a0ebb31b780c,0x4466b11842180d,0x4466d11842180e,0x559daf254f680f,0x189e6542814820,
    0x38a2ccc2a45821,0x4466f118421822,0x44671118421823,0x44673118421824,0x44675118421825,0x44677118421826,
    0x44679118421827,0x18a09542814828,0x3ea31ec2e45829,0x4467b11842182a,0x4467d11842182b,0x4467f11842182c,
    0x4468111842182d,0x4468311842182e,0x4468511842182f,0x58a26ac3841840,0x350f3545284841,0x57220671685842,
    0x751cf623482843,0x17e2cf232e7844,0x351c6ac6184845,0x64667159421846,0x64665159421847,0x58916545824848,
    0x4aa288c3841849,0x7763675168384a,0x6466915942184b,0x27a0e9f41b784c,0x6466b15942184d,0x6466d15942184e,
    0x759dbf234f684f,0x78a2dec7a45860,0x589e7546814861,0x64671159421862,0x6466f159421863,0x64675159421864,
    0x64673159421865,0x64679159421866,0x64677159421867,0x58a08546814868,0x4ea30cc7e45869,0x6467b15942186a,
    0x6467d15942186b,0x6467f15942186c,0x6468115942186d,0x6468315942186e,0x6468515942186f,0x150f2741684880,
    0x18a278c2941881,0x551ce661682882,0x67221674385883,0x27e2cd645e7884,0x151c78c2584885,0x44667318521886,
    0x44665318521887,0x18917741c24888,0x1aa29ac2941889,0x4763751258388a,0x4466931852188b,0x4466b31852188c,
    0x17a0f9f36b788d,0x559dbd652f688e,0x4466d31852188f,0x189e6742c148a0,0x38a2dcc2f458a1,0x4466f3185218a2,
    0x446713185218a3,0x446753185218a4,0x446733185218a5,0x446793185218a6,0x446773185218a7,0x18a09742c148a8,
    0x3ea30ec2b458a9,0x4467b3185218aa,0x4467d3185218ab,0x446813185218ac,0x4467f3185218ad,0x446853185218ae,
    0x446833185218af,0x172206313858c0,0x351cf6636828c1,0x78a27ac39418c2,0x750f37456848c3,0x746653595218c4,
    0x746673595218c5,0x751c7ac65848c6,0x67e2dd635e78c7,0x276365515838c8,0x746693595218c9,0x78916745c248ca,
    0x6aa298c39418cb,0x159dad632f68cc,0x7466d3595218cd,0x7466b3595218ce,0x47a0fbb46b78cf,0x746713595218e0,
    0x7466f3595218e1,0x58a2cec7f458e2,0x789e7746c148e3,0x746773595218e4,0x746793595218e5,0x746733595218e6,
    0x746753595218e7,0x7467b3595218e8,0x7467d3595218e9,0x78a08746c148ea,0x6ea31cc7b458eb,0x746853595218ec,
    0x746833595218ed,0x746813595218ee,0x7467f3595218ef,0x1d0f2549684a00,0x1ca268c6941a01,0x5d1ce629682a02,
    0x6f22163c385a03,0x29e2df2a5e7a04,0x1d1c68ca584a05,0x4666711a521a06,0x4666511a521a07,0x4d63771a583a08,
    0x4666911a521a09,0x1c917543c24a0a,0x1ea28ac6941a0b,0x599daf2a2f6a0c,0x4666d11a521a0d,0x4666b11a521a0e,
    0x1ba0ebb86b7a0f,0x1c9e6543c14a20,0x3ca2ccc6f45a21,0x4666f11a521a22,0x4667111a521a23,0x4667511a521a24,
    0x4667311a521a25,0x4667911a521a26,0x4667711a521a27,0x4667b11a521a28,0x4667d11a521a29,0x1ca09543c14a2a,
    0x3aa31ec6b45a2b,0x4668511a521a2c,0x4668311a521a2d,0x4668111a521a2e,0x4667f11a521a2f,0x1f220679385a40,
    0x3d1cf62b682a41,0x7ca26ac7941a42,0x7d0f354d684a43,0x7666515b521a44,0x7666715b521a45,0x7d1c6ace584a46,
    0x69e2cf2d5e7a47,0x7c916547c24a48,0x6ea288c7941a49,0x2d636759583a4a,0x7666915b521a4b,0x7666b15b521a4c,
    0x4ba0e9ff6b7a4d,0x199dbf2c2f6a4e,0x7666d15b521a4f,0x7667115b521a60,0x7666f15b521a61,0x5ca2dec3f45a62,
    0x7c9e7547c14a63,0x7667715b521a64,0x7667915b521a65,0x7667315b521a66,0x7667515b521a67,0x7ca08547c14a68,
    0x6aa30cc3b45a69,0x7667b15b521a6a,0x7667d15b521a6b,0x7668115b521a6c,0x7667f15b521a6d,0x7668515b521a6e,
    0x7668315b521a6f,0x1c9e6743814a80,0x3ca2dcc6a45a81,0x4666f31a421a82,0x4667131a421a83,0x4667331a421a84,
    0x4667531a421a85,0x4667731a421a86,0x4667931a421a87,0x4667b31a421a88,0x4667d31a421a89,0x1ca09743814a8a,
    0x3aa30ec6e45a8b,0x4668331a421a8c,0x4668531a421a8d,0x4667f31a421a8e,0x4668131a421a8f,0x1d0f2749284aa0,
    0x1ca278c6841aa1,0x5d1ce669482aa2,0x6f22167c685aa3,0x1d1c78ca184aa4,0x29e2cd6a2e7aa5,0x4666531a421aa6,
    0x4666731a421aa7,0x4d63751a683aa8,0x4666931a421aa9,0x1c917743824aaa,0x1ea29ac6841aab,0x4666d31a421aac,
    0x599dbd6a4f6aad,0x1ba0f9f81b7aae,0x4666b31a421aaf,0x7ca2cec3a45ac0,0x5c9e7747814ac1,0x6667135b421ac2,
    0x6666f35b421ac3,0x6667535b421ac4,0x6667335b421ac5,0x6667935b421ac6,0x6667735b421ac7,0x6667b35b421ac8,
    0x6667d35b421ac9,0x5ca08747814aca,0x4aa31cc3e45acb,0x6668335b421acc,0x6668535b421acd,0x6667f35b421ace,
    0x6668135b421acf,0x5ca27ac7841ae0,0x3d0f374d284ae1,0x5f220639685ae2,0x7d1cf66b482ae3,0x19e2dd6d2e7ae4,
    0x3d1c7ace184ae5,0x6666735b421ae6,0x6666535b421ae7,0x7d636559683ae8,0x6666935b421ae9,0x5c916747824aea,
    0x4ea298c7841aeb,0x6666d35b421aec,0x799dad6c4f6aed,0x2ba0fbbf1b7aee,0x6666b35b421aef,0x150f2d432c4c00,
    0x18a269ca851c01,0x67221e126d5c02,0x551cee254a2c03,0x151c69c31c4c04,0x27e2d726297c05,0x4466713c431c06,
    0x4466513c431c07,0x17a0ea921c7c08,0x4466b13c431c09,0x559da721496c0a,0x4466d13c431c0b,0x18917d49864c0c,
    0x1aa28bca851c0d,0x4466913c431c0e,0x47637f346b3c0f,0x18a2c5c8a15c20,0x389e6d4a854c21,0x5466f13c431c22,
    0x5467113c431c23,0x5467513c431c24,0x5467313c431c25,0x5467713c431c26,0x5467913c431c27,0x5468113c431c28,
    0x5467f13c431c29,0x5468313c431c2a,0x5468513c431c2b,0x1ea317cce15c2c,0x38a09d4a854c2d,0x5467b13c431c2e,
    0x5467d13c431c2f,0x17e2c721297c40,0x351c6bc71c4c41,0x6466517d431c42,0x6466717d431c43,0x58a26bcb851c44,
    0x350f3d472c4c45,0x751cfe274a2c46,0x57220e576d5c47,0x58916d4d864c48,0x4aa289cb851c49,0x6466917d431c4a,
    0x77636f776b3c4b,0x27a0e8d51c7c4c,0x6466b17d431c4d,0x759db727496c4e,0x6466d17d431c4f,0x7467317d431c60,
    0x7467517d431c61,0x7467917d431c62,0x7467717d431c63,0x789e7d4e854c64,0x58a2d7cda15c65,0x7467117d431c66,
    0x7466f17d431c67,0x6ea305c9e15c68,0x78a08d4e854c69,0x7467b17d431c6a,0x7467d17d431c6b,0x7468117d431c6c,
    0x7467f17d431c6d,0x7468317d431c6e,0x7468517d431c6f,0x159da561296c80,0x7466d37c531c81,0x47a0fa926c7c82,
    0x7466b37c531c83,0x27636d745b3c84,0x7466937c531c85,0x6aa299ca951c86,0x78916f49c64c87,0x17220e123d5c88,
    0x351cfe656a2c89,0x750f3f436c4c8a,0x78a27bca951c8b,0x7466537c531c8c,0x7466737c531c8d,0x67e2d566597c8e,
    0x751c7bc35c4c8f,0x6468337c531ca0,0x6468537c531ca1,0x6468137c531ca2,0x6467f37c531ca3,0x6467d37c531ca4,
    0x6467b37c531ca5,0x58a08f4ac54ca6,0x4ea315ccb15ca7,0x6466f37c531ca8,0x6467137c531ca9,0x78a2c7c8f15caa,
    0x589e7f4ac54cab,0x6467937c531cac,0x6467737c531cad,0x6467337c531cae,0x6467537c531caf,0x18917f4dc64cc0,
    0x1aa29bcb951cc1,0x4466933d531cc2,0x47637d375b3cc3,0x4466b33d531cc4,0x17a0f8d56c7cc5,0x4466d33d531cc6,
    0x559db567296cc7,0x27e2c561597cc8,0x151c79c75c4cc9,0x4466533d531cca,0x4466733d531ccb,0x150f2f476c4ccc,
    0x18a279cb951ccd,0x67221e573d5cce,0x551cee676a2ccf,0x1ea307c9b15ce0,0x38a09f4ec54ce1,0x5467b33d531ce2,
    0x5467d33d531ce3,0x5467f33d531ce4,0x5468133d531ce5,0x5468533d531ce6,0x5468333d531ce7,0x5467333d531ce8,
    0x5467533d531ce9,0x5467933d531cea,0x5467733d531ceb,0x18a2d5cdf15cec,0x389e6f4ec54ced,0x5466f33d531cee,
    0x5467133d531cef,0x1c916d4bc64e00,0x1ea289ce951e01,0x4666917e531e02,0x4d636f7c5b3e03,0x4666b17e531e04,
    0x1ba0e8d96c7e05,0x4666d17e531e06,0x599db72e296e07,0x4666517e531e08,0x4666717e531e09,0x29e2c728597e0a,
    0x1d1c6bcb5c4e0b,0x6f220e5a3d5e0c,0x5d1cfe2d6a2e0d,0x1d0f3d4b6c4e0e,0x1ca26bce951e0f,0x1aa305c8b15e20,
    0x3ca08d4bc54e21,0x5667b17e531e22,0x5667d17e531e23,0x5667f17e531e24,0x5668117e531e25,0x5668517e531e26,
    0x5668317e531e27,0x5667917e531e28,0x5667717e531e29,0x5667317e531e2a,0x5667517e531e2b,0x5666f17e531e2c,
    0x5667117e531e2d,0x1ca2d7ccf15e2e,0x3c9e7d4bc54e2f,0x199da728296e40,0x7666d13f531e41,0x4ba0ea9e6c7e42,
    0x7666b13f531e43,0x2d637f3f5b3e44,0x7666913f531e45,0x6ea28bcf951e46,0x7c917d4fc64e47,0x7d0f2d4f6c4e48,
    0x7ca269cf951e49,0x1f221e1f3d5e4a,0x3d1cee2f6a2e4b,0x69e2d72f597e4c,0x7d1c69cf5c4e4d,0x7666513f531e4e,
    0x7666713f531e4f,0x6668313f531e60,0x6668513f531e61,0x6668113f531e62,0x6667f13f531e63,0x6667d13f531e64,
    0x6667b13f531e65,0x5ca09d4fc54e66,0x4aa317cdb15e67,0x7ca2c5c9f15e68,0x5c9e6d4fc54e69,0x6666f13f531e6a,
    0x6667113f531e6b,0x6667313f531e6c,0x6667513f531e6d,0x6667913f531e6e,0x6667713f531e6f,0x7667333e431e80,
    0x7667533e431e81,0x7667933e431e82,0x7667733e431e83,0x7c9e6f4b854e84,0x5ca2d5cca15e85,0x7667133e431e86,
    0x7666f33e431e87,0x7667b33e431e88,0x7667d33e431e89,0x6aa307c8e15e8a,0x7ca09f4b854e8b,0x7668333e431e8c,
    0x7668533e431e8d,0x7668133e431e8e,0x7667f33e431e8f,0x19e2c568297ea0,0x3d1c79cb1c4ea1,0x6666533e431ea2,
    0x6666733e431ea3,0x5ca279ce851ea4,0x3d0f2f4b2c4ea5,0x7d1cee6d4a2ea6,0x5f221e5a6d5ea7,0x6666933e431ea8,
    0x7d637d3c6b3ea9,0x5c917f4b864eaa,0x4ea29bce851eab,0x799db56e496eac,0x6666d33e431ead,0x2ba0f8d91c7eae,
    0x6666b33e431eaf,0x1ca2c7c9a15ec0,0x3c9e7f4f854ec1,0x5666f37f431ec2,0x5667137f431ec3,0x5667537f431ec4,
    0x5667337f431ec5,0x5667737f431ec6,0x5667937f431ec7,0x5668337f431ec8,0x5668537f431ec9,0x5668137f431eca,
    0x5667f37f431ecb,0x5667b37f431ecc,0x5667d37f431ecd,0x1aa315cde15ece,0x3ca08f4f854ecf,0x1d0f3f4f2c4ee0,
    0x1ca27bcf851ee1,0x6f220e1f6d5ee2,0x5d1cfe6f4a2ee3,0x1d1c7bcf1c4ee4,0x29e2d56f297ee5,0x4666737f431ee6,
    0x4666537f431ee7,0x599da568496ee8,0x4666d37f431ee9,0x1ba0fa9e1c7eea,0x4666b37f431eeb,0x4666937f431eec,
    0x4d636d7f6b3eed,0x1c916f4f864eee,0x1ea299cf851eef]

theorem row9_16 : row9 packed9 18 328 matches9_16 = true := by decide +kernel

def matches9_17 : List ℕ :=
  [0x1884d118421001,0x2cc6b0ad421002,0x1ac6d13c432003,0x1504ca1a124004,0x1889511b342005,0x1746ca5f234006,
    0x1ac9f17c472007,0x188b7111842008,0x188b7113842009,0x150b6a1524800a,0x150b6a1d24800b,0x188b711984200c,
    0x188b711b84200d,0x150b6a1724800e,0x150b6a1f24800f,0x1c84d0ac412020,0x28c511ac423021,0x2cc6d0b8423022,
    0x2ed2b0ab431023,0x1ed370fe135024,0x2ed3b39a165025,0x1ad412bc235026,0x2854d11b721027,0x28553114821028,
    0x28553115821029,0x2855311682102a,0x2855311782102b,0x2855311c82102c,0x2855311d82102d,0x2855311e82102e,
    0x2855311f82102f,0x1d04c62c142040,0x18d3717f153041,0x4d46c668243042,0x2cd4133e253043,0x1887f199146044,
    0x1ad3731a163045,0x278d1acf135046,0x2cca33e9475047,0x1ad5d3121a5048,0x1ad5d3171a5049,0x1ad5d3181a504a,
    0x1ad5d31d1a504b,0x1ad5d3131a504c,0x1ad5d3161a504d,0x1ad5d3191a504e,0x1ad5d31c1a504f,0x1c8950a8324060,
    0x28d3b3ab156061,0x2cc9f0f8427062,0x3a54d0ac712063,0x1cd372ab136064,0x2ec99399357065,0x1aca33dd457066,
    0x2e54b1e9732067,0x2856d118621068,0x2856d119621069,0x2856d11a62106a,0x2856d11b62106b,0x2856d11e62106c,
    0x2856d11f62106d,0x2856d11c62106e,0x2856d11d62106f,0x1c8b70a1824080,0x2a5530a4812081,0x5d0b6625284082,
    0x3a5530a6812083,0x1cd5d2a215a084,0x2a56d0a8612085,0x2cd5d2a815a086,0x3a56d0aa612087,0x188c3191846088,
    0x3c9550b5826089,0x3895513386208a,0x3c8c31a586408b,0x1c9671a21c808c,0x2e56f3a863208d,0x2c56f39c62308e,
    0x3896719f18c08f,0x1d0b66292840a0,0x2a5530a58120a1,0x3c8b70a78240a2,0x3a5530a78120a3,0x1cd5d2a715a0a4,
    0x2a56d0a96120a5,0x2cd5d2ad15a0a6,0x3a56d0ab6120a7,0x389551358620a8,0x3c8c31a38640a9,0x1c8c31a78640aa,
    0x189551378620ab,0x2c56f39e6230ac,0x3c9671a61c80ad,0x1896719b18c0ae,0x3c56f39d6230af,0x1c8b70a98240c0,
    0x2a5530ac8120c1,0x5d0b66272840c2,0x3a5530ae8120c3,0x1cd5d2a315a0c4,0x2a56d0ae6120c5,0x2cd5d2a915a0c6,
    0x3a56d0ac6120c7,0x1896719218c0c8,0x3c56f3996230c9,0x3e56f3ac6320ca,0x3c9671ab1c80cb,0x1c8c31a98640cc,
    0x189551398620cd,0x1c9550bb8260ce,0x388c319f8460cf,0x1c8b70ab8240e0,0x2a5530ad8120e1,0x5d0b662f2840e2,
    0x3a5530af8120e3,0x1cd5d2a615a0e4,0x2a56d0af6120e5,0x2cd5d2ac15a0e6,0x3a56d0ad6120e7,0x2c56f3986230e8,
    0x3896719618c0e9,0x1896719a18c0ea,0x3c56f39b6230eb,0x3895513d8620ec,0x3c8c31ab8640ed,0x1c8c31af8640ee,
    0x1895513f8620ef,0x1984c549241100,0x1507ea9d641101,0x4b86c56e342102,0x2ccd19ac531103,0x17136a7d351104,
    0x17536b1c361105,0x27940b5f352106,0x278a2bee574107,0x1755cb125a1108,0x1755cb135a1109,0x1755cb185a110a,
    0x1755cb195a110b,0x1755cb175a110c,0x1755cb165a110d,0x1755cb1d5a110e,0x1755cb1c5a110f,0x19d3657f513120,
    0x28d9ad5d623121,0x4d5405ee523122,0x385a5358421123,0x285b7118421124,0x385b913b431125,0x385bf318421126,
    0x385c3358421127,0x285cf114821128,0x285cf115821129,0x285cf11682112a,0x285cf11782112b,0x285cf11c82112c,
    0x285cf11d82112d,0x285cf11e82112e,0x285cf11f82112f,0x2f050748342140,0x29d9b95e263141,0x59d2a54f143142,
    0x795a45d9241143,0x2f19ba3b362144,0x29ccdafb263145,0x7b1a46bc142146,0x5f1a2fdf251147,0x3d1f1912584148,
    0x3d1f1916584149,0x399f1a1a48514a,0x399f1a1f48514b,0x3d1f191758414c,0x3d1f191358414d,0x399f1a1e48514e,
    0x399f1a1b48514f,0x29d3a7ab516160,0x35983d48456161,0x6b14c62c172162,0x33dbcbbf325163,0x3b1b866f143164,
    0x23db8aec235165,0x7b1c26bc142166,0x1758feef673167,0x28653118621168,0x28653119621169,0x2865311a62116a,
    0x2865311b62116b,0x2865311e62116c,0x2865311f62116d,0x2865311c62116e,0x2865311d62116f,0x2b152624182180,
    0x2861b154821181,0x6b152626182182,0x7961a555281183,0x2b1ce624182184,0x39636756283185,0x6b1ce626182186,
    0x69636755283187,0x28613134831188,0x2861d174831189,0x3861d17583118a,0x3861313583118b,0x3d221e164d518c,
    0x2866917483118d,0x3866917583118e,0x7d221e134d518f,0x2b15262c1821a0,0x2961a55c2811a1,0x6b15262e1821a2,
    0x7961a55d2811a3,0x2b1ce62c1821a4,0x3963675e2831a5,0x6b1ce62e1821a6,0x6963675d2831a7,0x3861d1768311a8,
    0x386131368311a9,0x286131378311aa,0x2861d1778311ab,0x386691768311ac,0x7d221e1e4d51ad,0x3d221e1b4d51ae,
    0x286691778311af,0x2b1526251821c0,0x2961a5562811c1,0x6b1526271821c2,0x3861b15d8211c3,0x2b1ce6251821c4,
    0x396367542831c5,0x6b1ce6271821c6,0x696367572831c7,0x3d221e124d51c8,0x2866917c8311c9,0x3866917d8311ca,
    0x7d221e174d51cb,0x2861313c8311cc,0x2861d17c8311cd,0x3861d17d8311ce,0x3861313d8311cf,0x2b15262d1821e0,
    0x2861b15e8211e1,0x6b15262f1821e2,0x7961a55f2811e3,0x2b1ce62d1821e4,0x3963675c2831e5,0x6b1ce62f1821e6,
    0x6963675f2831e7,0x3866917e8311e8,0x7d221e1a4d51e9,0x3d221e1f4d51ea,0x2866917f8311eb,0x3861d17e8311ec,
    0x3861313e8311ed,0x2861313f8311ee,0x2861d17f8311ef,0x1584c8ca214200,0x17d368fd531201,0x2786c8df324202,
    0x175409df532203,0x27050ace324204,0x27d3ab9c561205,0x27d2a8c8134206,0x2314ca19127207,0x23152a14128208,
    0x23152a1c128209,0x23152a1612820a,0x23152a1e12820b,0x23152a1512820c,0x23152a1d12820d,0x23152a1712820e,
    0x23152a1f12820f,0x1d07e728614220,0x2ed9aceb632221,0x1acd159e513222,0x2a5a52ec412223,0x27d9b4ef236224,
    0x39983ccc465225,0x235a49ea214226,0x4ddbc7bc352227,0x2a61b0e4812228,0x2a61b0e6812229,0x2a61b0e581222a,
    0x2a61b0e781222b,0x2a61b0ec81222c,0x2361a8ee21822d,0x2a61b0ed81222e,0x2361a8ef21822f,0x1f13667b315240,
    0x231b6a1a124241,0x4b9406e9325242,0x331beb1a124243,0x2719b63f326244,0x331b8a58134245,0x331a4b3a124246,
    0x331c2b3a124247,0x231cea14128248,0x231cea1c128249,0x231cea1612824a,0x231cea1e12824b,0x231cea1512824c,
    0x231cea1d12824d,0x231cea1712824e,0x231cea1f12824f,0x1d5366ab316260,0x3a5b90bf413261,0x4b8a27dd547262,
    0x2a5c32ec412263,0x27ccd779236264,0x2ddb875e253265,0x171a2fed215266,0x4d58ff59637267,0x33636ae6238268,
    0x33636aee238269,0x33636ae523826a,0x33636aed23826b,0x33636ae423826c,0x33636aec23826d,0x33636ae723826e,
    0x33636aef23826f,0x1d55c6a251a280,0x2a5cf0a4812281,0x4d55c6a851a282,0x3a5cf0a6812283,0x351f14a2548284,
    0x2a6530a8612285,0x559f162a458286,0x3a6530aa612287,0x2a6130b4813288,0x3a61d0f6813289,0x2a61d0f581328a,
    0x3a6130b781328b,0x35221e2245d28c,0x3a6690fe81328d,0x2a6690fd81328e,0x75221e2f45d28f,0x1d55c6a351a2a0,
    0x2a5cf0a58122a1,0x4d55c6a951a2a2,0x3a5cf0a78122a3,0x359f16274582a4,0x2a6530a96122a5,0x751f14ae5482a6,
    0x3a6530ab6122a7,0x2a61d0f48132a8,0x3a6130b68132a9,0x2a6130b58132aa,0x3a61d0f78132ab,0x2a6690fc8132ac,
    0x75221e2a45d2ad,0x35221e2745d2ae,0x3a6690ff8132af,0x1d55c6a751a2c0,0x2a5cf0ac8122c1,0x4d55c6ad51a2c2,
    0x3a5cf0ae8122c3,0x351f14a75482c4,0x2a6530ae6122c5,0x559f162e4582c6,0x3a6530ac6122c7,0x35221e2645d2c8,
    0x3a6690f68132c9,0x2a6690f58132ca,0x75221e2b45d2cb,0x2a6130bc8132cc,0x3a61d0fe8132cd,0x2a61d0fd8132ce,
    0x3a6130bf8132cf,0x1d55c6a651a2e0,0x2a5cf0ad8122e1,0x4d55c6ac51a2e2,0x3a5cf0af8122e3,0x351f14a35482e4,
    0x2a6530af6122e5,0x559f162b4582e6,0x3a6530ad6122e7,0x2a6690f48132e8,0x75221e2e45d2e9,0x35221e2345d2ea,
    0x3a6690f78132eb,0x2a61d0fc8132ec,0x3a6130be8132ed,0x2a6130bd8132ee,0x3a61d0ff8132ef,0x158948cf423300,
    0x179369cc631301,0x2789e8fb724302,0x174a2bbe754303,0x2713abcc651304,0x27c98b9c753305,0x3354c8c9217306,
    0x23d4aaea237307,0x2316ca18126308,0x2316ca1e126309,0x2316ca1a12630a,0x2316ca1c12630b,0x2316ca1912630c,
    0x2316ca1f12630d,0x2316ca1b12630e,0x2316ca1d12630f,0x1b9365c9613320,0x2ecccf7d632321,0x4d4a27bc745322,
    0x18da37ea512323,0x335b88d8314324,0x2f9b873f352325,0x235c29ea214326,0x4b98ff38736327,0x3a6371e6832328,
    0x3a6371e4832329,0x3a6371e583232a,0x3a6371e783232b,0x3a6371ee83232c,0x3a6371ec83232d,0x3a6371ed83232e,
    0x3a6371ef83232f,0x2f13a7cf615340,0x395b856a341341,0x6954c54a271342,0x795c25d9241343,0x3c983e2d654344,
    0x2e5b91ef532345,0x3e5bd3dd523346,0x1ad8fde8376347,0x23252a18126348,0x23252a1e126349,0x23252a1a12634a,
    0x23252a1c12634b,0x23252a1912634c,0x23252a1f12634d,0x23252a1b12634e,0x23252a1d12634f,0x29c987aa735360,
    0x239b8ab9325361,0x5dd4a75e273362,0x2798febc763363,0x2c5b91de523364,0x18d7fddc467365,0x2cd8fdd9367366,
    0x4e900f4a364367,0x3a67b1ee832368,0x3a67b1ec832369,0x3367aaed23836a,0x3367aae523836b,0x3a67b1e683236c,
    0x3a67b1e483236d,0x3367aaef23836e,0x3367aae723836f,0x2b16c628162380,0x386371d6823381,0x6b16c62a162382,
    0x286371d5823383,0x2b252628162384,0x3867b1de823385,0x6b25262a162386,0x6967a75d283387,0x18994e12845388,
    0x2e5d31a4932389,0x2c5d319692338a,0x3c994e2685438b,0x2a64b1a843238c,0x2c6553a873238d,0x2e65539d72338e,
    0x3864b19f42338f,0x2b16c62e1623a0,0x386371d48233a1,0x6b16c62c1623a2,0x286371d78233a3,0x2b25262e1623a4,
    0x3967a7562833a5,0x6b25262c1623a6,0x2867b1df8233a7,0x2c5d31949233a8,0x3c994e238543a9,0x1c994e278543aa,
    0x3c5d31979233ab,0x2e65539f7233ac,0x3a64b1a94323ad,0x2864b19e4233ae,0x3e65539c7233af,0x2b16c6291623c0,
    0x386371de8233c1,0x6b16c62b1623c2,0x286371dd8233c3,0x2b2526291623c4,0x3867b1d68233c5,0x6b25262b1623c6,
    0x6967a75f2833c7,0x2864b1984233c8,0x3e6553997233c9,0x3c6553ad7323ca,0x3a64b1ae4323cb,0x1c994e2a8543cc,
    0x3c5d319c9233cd,0x3e5d31af9323ce,0x38994e1f8453cf,0x2b16c62f1623e0,0x386371dc8233e1,0x6b16c62d1623e2,
    0x286371df8233e3,0x2b25262f1623e4,0x3867b1d48233e5,0x6b25262d1623e6,0x6967a7572833e7,0x2e6553987233e8,
    0x3864b1994233e9,0x2864b19a4233ea,0x3e65539b7233eb,0x2c5d319d9233ec,0x3c994e2b8543ed,0x1c994e2f8543ee,
    0x3c5d319e9233ef,0x198b6541482800,0x1795c9c2a51801,0x358b68c5428802,0x2795c9c8a51803,0x235528c4218804,
    0x2356c8c8216805,0x335528c6218806,0x3356c8ca216807,0x158c2ac1468808,0x15166a93c81809,0x35154a5326880a,
    0x2396eb9c32680b,0x15154a5126880c,0x3396eb9f32680d,0x358c2ac546880e,0x35166a9fc8180f,0x1b95c5c2a15820,
    0x3c9f0d42854821,0x4b95c5c8a15822,0x789f0cca845823,0x235ce8c4218824,0x236528c8216825,0x335ce8c6218826,
    0x336528ca216827,0x236128d4318828,0x38a21d42d54829,0x2361c8f531882a,0x236688fd31882b,0x3361c8f631882c,
    0x336688fe31882d,0x336128d731882e,0x78a21d4fd5482f,0x29552544281840,0x295ce544281841,0x69552546281842,
    0x695ce546281843,0x2b21a634182844,0x3b236736382845,0x7b21a635182846,0x6b236735382847,0x23212a54138848,
    0x39a21d165d4849,0x3321ca7513884a,0x33268a7513884b,0x2321ca7413884c,0x23268a7413884d,0x33212a5513884e,
    0x79a21d135d484f,0x2956c548261860,0x29652548261861,0x6956c54a261862,0x6965254a261863,0x33236ab6328864,
    0x3b27a73e382865,0x23236ab5328866,0x2327aabd328867,0x15995542458868,0x2324aa9c324869,0x239d2a9632986a,
    0x23e54b9d32786b,0x339d2a9532986c,0x33e54b9e32786d,0x3599554645886e,0x3324aa9f32486f,0x198c2741486880,
    0x29612564381881,0x7d154663286882,0x7961c575381883,0x2b212664183884,0x199958c2485885,0x7b21c675183886,
    0x4f9d2726392887,0x1c90ef41c64888,0x1ea1d9c2951889,0x4468711842188a,0x4f61cf1359188b,0x15e1daa215988c,
    0x1d1fb9935c488d,0x4be1d71319588e,0x4468911842188f,0x1d166723c188a0,0x3ca21cc2d458a1,0x4dd6e7ca2638a2,
    0x7966857d3818a3,0x35a21ca654d8a4,0x2b24a72c3428a5,0x7b2686751838a6,0x5fa547ca2738a7,0x1aa1d5c29158a8,
    0x389faec2c458a9,0x1561cea35198aa,0x62e888cd2148ab,0x666890ac4128ac,0x4468b1184218ad,0x351fb5a654c8ae,
    0x42a8aa1a1248af,0x1d1546612868c0,0x3961c5763818c1,0x7d0c27276848c2,0x696125673818c3,0x2b21c6741838c4,
    0x3f9d27253928c5,0x7b2126651838c6,0x7d1958a75848c7,0x1be1d7121958c8,0x6468911c4218c9,0x35e1daa31598ca,
    0x7d1fb9965c48cb,0x666870ac4128cc,0x3f61cf165918cd,0x5890eecdc468ce,0x6ea1d9cb9518cf,0x3f96e7af3628e0,
    0x3966857e3818e1,0x5996674a81c8e2,0x5ca21ccfd458e3,0x2b2686741838e4,0x3de547ae3728e5,0x15a21ca354d8e6,
    0x6964a74a2438e7,0x151fb5a354c8e8,0x4668b0a84128e9,0x566890a84128ea,0x66a8a62a1428eb,0x3561cea65198ec,
    0x74e8854f2418ed,0x4aa1d5cb9158ee,0x5c9faf4ec548ef,0x198b6543482900,0x1795c9c3a51901,0x358b68cd428902,
    0x2795c9c9a51903,0x235528cc218904,0x2356c8ce216905,0x335528ce218906,0x3356c8cc216907,0x15166a92c81908,
    0x158c2ac9468909,0x33d6ebcc23690a,0x35154a5b26890b,0x3396eb9932690c,0x15154a5926890d,0x35166a9ec8190e,
    0x358c2acd46890f,0x1b95c5c7a15920,0x3c9f0d46854921,0x4b95c5cda15922,0x789f0ccf845923,0x235ce8cc218924,
    0x236528ce216925,0x335ce8ce218926,0x336528cc216927,0x38a21d46d54928,0x236128dc318929,0x236688f531892a,
    0x2361c8fd31892b,0x336688f631892c,0x3361c8fe31892d,0x78a21d4bd5492e,0x336128df31892f,0x29552545281940,
    0x295ce545281941,0x69552547281942,0x695ce547281943,0x2b21a636182944,0x3b236734382945,0x7b21a637182946,
    0x6b236737382947,0x39a21d125d4948,0x23212a5c138949,0x33268a7d13894a,0x3321ca7d13894b,0x23268a7c13894c,
    0x2321ca7c13894d,0x79a21d175d494e,0x33212a5d13894f,0x2956c549261960,0x29652549261961,0x6956c54b261962,
    0x6965254b261963,0x33236abe328964,0x3b27a73c382965,0x23236abd328966,0x2327aab5328967,0x2324aa98324968,
    0x1599554a458969,0x33a54bcd23796a,0x239d2a9f32996b,0x33e54b9932796c,0x339d2a9c32996d,0x3324aa9b32496e,
    0x3599554e45896f,0x19954561682980,0x2961c574381981,0x798c2747486982,0x79612565381983,0x3b21c676183984,
    0x3ddd2745293985,0x6b212667183986,0x799958c7485987,0x1f61cf12591988,0x54e86549241989,0x3ea1d9c395198a,
    0x5d10f9956c498b,0x5468911942198c,0x3be1d71619598d,0x5d1fb9975c498e,0x65e1daab15998f,0x2f96e7ae3629a0,
    0x2966857c3819a1,0x7996674e81c9a2,0x1ca21cc7d459a3,0x3b2686761839a4,0x2de547af3729a5,0x55a21cab54d9a6,
    0x7964a74b2439a7,0x64e8854c2419a8,0x4561ceaa5199a9,0x1c9faf46c549aa,0x3aa1d5c79159ab,0x6668b0ae4129ac,
    0x559fb72b45c9ad,0x76a8a6291429ae,0x76a8862b1429af,0x3d0c27236849c0,0x396125663819c1,0x599545676829c2,
    0x6961c5773819c3,0x3b2126661839c4,0x3d1958a35849c5,0x6b21c6771839c6,0x5ddd27472939c7,0x3d1fb9925c49c8,
    0x45e1daaa1599c9,0x7468911d4219ca,0x6be1d7171959cb,0x4ea1d9ca9519cc,0x5c90ef49c649cd,0x6f61cf175919ce,
    0x7468711d4219cf,0x3d166727c189e0,0x7ca21ccad459e1,0x5dd6e7cb2639e2,0x6966857f3819e3,0x75a21cae54d9e4,
    0x3b24a72d3429e5,0x6b2686771839e6,0x4fa547cb2739e7,0x7468b11d4219e8,0x46a8862a1429e9,0x72a8aa1f1249ea,
    0x759fb72f45c9eb,0x589faecbc459ec,0x6aa1d5ce9159ed,0x42e888cb2149ee,0x6561ceaf5199ef,0x198b6549482a00,
    0x1795c9c7a51a01,0x358b68c7428a02,0x2795c9cda51a03,0x235528c5218a04,0x2356c8c9216a05,0x335528c7218a06,
    0x3356c8cb216a07,0x35154a55268a08,0x2396eb9e326a09,0x150c2a95648a0a,0x15966ace8c1a0b,0x358c2ac3468a0c,
    0x35166a97c81a0d,0x359548d7628a0e,0x23d6ebcb236a0f,0x1b95c5c3a15a20,0x3c9f0d47854a21,0x4b95c5c9a15a22,
    0x789f0cce845a23,0x235ce8c5218a24,0x236528c9216a25,0x335ce8c7218a26,0x336528cb216a27,0x2361c8f4318a28,
    0x236688fc318a29,0x236128d5318a2a,0x38a21d47d54a2b,0x336128d6318a2c,0x78a21d4ad54a2d,0x3361c8f7318a2e,
    0x336688ff318a2f,0x2955254c281a40,0x295ce54c281a41,0x6955254e281a42,0x695ce54e281a43,0x2321aa36128a44,
    0x3b23673e382a45,0x7b21a63d182a46,0x6b23673d382a47,0x3321ca76138a48,0x33268a76138a49,0x23212a57138a4a,
    0x39a21d1b5d4a4b,0x33212a56138a4c,0x79a21d1e5d4a4d,0x2321ca77138a4e,0x23268a77138a4f,0x2956c54e261a60,
    0x2965254e261a61,0x6956c54c261a62,0x6965254c261a63,0x33236ab4328a64,0x3b27a736382a65,0x23236ab7328a66,
    0x2327aabf328a67,0x239d2a94329a68,0x23e54b9f327a69,0x15195516548a6a,0x2364aacb234a6b,0x35995543458a6c,
    0x3324aa9d324a6d,0x23dd2ac7239a6e,0x23a54bcb237a6f,0x1996674381ca80,0x3ca21cc6d45a81,0x4f96e7aa362a82,
    0x79668575381a83,0x35a21ca254da84,0x2964a74c243a85,0x7b26867d183a86,0x5de547aa372a87,0x1561cea2519a88,
    0x54e88549241a89,0x1aa1d5c3915a8a,0x3c9faf47c54a8b,0x351fb5a254ca8c,0x7668b0ad412a8d,0x666890ad412a8e,
    0x56a8a62f142a8f,0x1d0c2729684aa0,0x2961256c381aa1,0x7d15466b286aa2,0x7961c57d381aa3,0x2b21266c183aa4,
    0x1d1958aa584aa5,0x7b21c67d183aa6,0x4f9d272f392aa7,0x42a86a1a124aa8,0x4f61cf1a591aa9,0x1590f72746caaa,
    0x1ea1d9c7951aab,0x4be1d71a195aac,0x42a88a1a124aad,0x15e1daa7159aae,0x199fba9f4c5aaf,0x2dd6e7ce263ac0,
    0x39668576381ac1,0x7d16672ec18ac2,0x5ca21ccbd45ac3,0x2b26867c183ac4,0x2fa547cf273ac5,0x15a21ca754dac6,
    0x7b24a72b342ac7,0x66a8862c142ac8,0x62e8a8ce214ac9,0x159fb72645caca,0x74e8a549241acb,0x4aa1d5ca915acc,
    0x789faecac45acd,0x3561cea7519ace,0x72e888ce214acf,0x3995456d682ae0,0x3961c57e381ae1,0x7d0c272f684ae2,
    0x6961256f381ae3,0x2b21c67c183ae4,0x2ddd274d293ae5,0x7b21266d183ae6,0x7d1958af584ae7,0x35e1daa6159ae8,
    0x599fba9b4c5ae9,0x1be1d71b195aea,0x52a88a1b124aeb,0x5890eec9c46aec,0x6ea1d9ce951aed,0x666870ad412aee,
    0x3f61cf1f591aef,0x158b68cb428b00,0x1795c9c6a51b01,0x598b654f482b02,0x2795c9cca51b03,0x235528cd218b04,
    0x2356c8cf216b05,0x335528cf218b06,0x3356c8cd216b07,0x33d6ebcf236b08,0x159548d9628b09,0x15966acf8c1b0a,
    0x158c2acf468b0b,0x35966ac78c1b0c,0x350c2a9b648b0d,0x3396eb9b326b0e,0x15154a5f268b0f,0x1b95c5c6a15b20,
    0x389f0cc3845b21,0x4b95c5cca15b22,0x5c9f0d4b854b23,0x235ce8cd218b24,0x236528cf216b25,0x335ce8cf218b26,
    0x336528cd216b27,0x236688f4318b28,0x2361c8fc318b29,0x38a21d43d54b2a,0x236128dd318b2b,0x78a21d4ed54b2c,
    0x336128de318b2d,0x336688f7318b2e,0x3361c8ff318b2f,0x2955254d281b40,0x295ce54d281b41,0x6955254f281b42,
    0x695ce54f281b43,0x2b21a63e182b44,0x3b23673c382b45,0x3321aa3f128b46,0x6b23673f382b47,0x33268a7e138b48,
    0x3321ca7e138b49,0x39a21d1f5d4b4a,0x23212a5f138b4b,0x79a21d1a5d4b4c,0x33212a5e138b4d,0x23268a7f138b4e,
    0x2321ca7f138b4f,0x2956c54f261b60,0x2965254f261b61,0x6956c54d261b62,0x6965254d261b63,0x33236abc328b64,
    0x3327aab4328b65,0x23236abf328b66,0x6b27a737382b67,0x33a54bce237b68,0x33dd2acc239b69,0x2364aacf234b6a,
    0x1599554f458b6b,0x3364aacd234b6c,0x3519551b548b6d,0x33e54b9b327b6e,0x339d2a9e329b6f,0x3dd6e7cf263b80,
    0x29668574381b81,0x5d16672ac18b82,0x1ca21cc3d45b83,0x3b26867e183b84,0x3fa547ce273b85,0x55a21caf54db86,
    0x6b24a72a342b87,0x1c9faf43c54b88,0x3aa1d5c6915b89,0x64e88548241b8a,0x4561ceab519b8b,0x42e8a8c8214b8c,
    0x76a8862f142b8d,0x64e8a54a241b8e,0x559fb72e45cb8f,0x19954569682ba0,0x2961c57c381ba1,0x5d0c272d684ba2,
    0x7961256d381ba3,0x3b21c67e183ba4,0x3ddd274c293ba5,0x6b21266f183ba6,0x5d1958ae584ba7,0x3ea1d9c6951ba8,
    0x3890eec3c46ba9,0x1f61cf1b591baa,0x466870ab412bab,0x799fba9a4c5bac,0x65e1daae159bad,0x62a88a1e124bae,
    0x3be1d71f195baf,0x3996674781cbc0,0x7ca21cced45bc1,0x5f96e7ab362bc2,0x69668577381bc3,0x75a21caa54dbc4,
    0x3964a74d243bc5,0x6b26867f183bc6,0x4de547ab372bc7,0x5668b0ab412bc8,0x551fb5ab54cbc9,0x46a8a62c142bca,
    0x466890ab412bcb,0x42e888ca214bcc,0x6561ceae519bcd,0x589faecfc45bce,0x6aa1d5cf915bcf,0x3d0c272b684be0,
    0x3961256e381be1,0x5995456f682be2,0x6961c57f381be3,0x3b21266e183be4,0x3d1958ab584be5,0x6b21c67f183be6,
    0x5ddd274e293be7,0x72a88a1f124be8,0x6be1d71e195be9,0x399fba9e4c5bea,0x45e1daaf159beb,0x6f61cf1e591bec,
    0x72a86a1f124bed,0x4ea1d9cf951bee,0x5590f72f46cbef]

theorem row9_17 : row9 packed9 18 1026 matches9_17 = true := by decide +kernel

def matches9_18 : List ℕ :=
  [0x1884f118421001,0x1ac6f119412002,0x1ac6f139432003,0x1504ea12184004,0x1ac97139372005,0x18ca1118452006,
    0x18ca1138472007,0x1746ea11294008,0x170a0a15284009,0x1a8b711584200a,0x1a8b713586200b,0x1746ea5329400c,
    0x170a0a5728400d,0x1a8b715d84200e,0x1a8b717d86200f,0x188552ac412020,0x388553ac432021,0x28c750b8423022,
    0x2852d118421023,0x1893f2a9124024,0x3893f3a9164025,0x28d49198265026,0x3854f138731027,0x1a9530a1824028,
    0x3a9531a1864029,0x3855513683102a,0x3855713783102b,0x1a9532a982402c,0x3a9533a986402d,0x3855517e83102e,
    0x3855717f83102f,0x188852a9124040,0x18d39179153041,0x2ccaf2ea425042,0x28d4317a253043,0x188853a9164044,
    0x18d39159163045,0x28d4315a263046,0x2ccaf3ea475047,0x278d78c21a5048,0x1a95b316184049,0x18d5d1181a504a,
    0x18d5d1791f504b,0x278d7ac31a504c,0x1a95b35718404d,0x18d5d1591a504e,0x18d5d1381f504f,0x1889d0a8324060,
    0x28d3f1a8156061,0x28cb30fc427062,0x3894f15f742063,0x18d3f0a8136064,0x3889d1a8364065,0x18cb31dc457066,
    0x1894f17f762067,0x1a96d0a1648068,0x3a96d3a76c8069,0x3e96f3a36c806a,0x3857117d63106b,0x1a96d2a764806c,
    0x3a96d1a16c806d,0x3e96f1a56c806e,0x3857113b63106f,0x1a8b90b1826080,0x18951111842081,0x28cbf0a4825082,
    0x28d53132853083,0x1ad5f0f315f084,0x1896b111684085,0x28d650a815a086,0x28d6d1746f5087,0x1a8b9191846088,
    0x18951131862089,0x28d5311286308a,0x28cbf1a487508b,0x1ad5f1d31af08c,0x1896b1316c408d,0x28d6d1546a508e,
    0x28d651a81fa08f,0x1ccbd0a38250a0,0x2ad531a18560a1,0x2ccc30a68250a2,0x28d571378530a3,0x1c9630a61480a4,
    0x2ad6d3a76fa0a5,0x28d672f915f0a6,0x28d7113b6f50a7,0x1ad530a18360a8,0x2ccbd1a38750a9,0x1ccc31a68750aa,
    0x18d571178630ab,0x1ad6d2a765a0ac,0x3c9631a61c80ad,0x18d673d91af0ae,0x18d7111b6a50af,0x1a8b92f98260c0,
    0x189511598420c1,0x28cbf2ac8250c2,0x28d5317a8530c3,0x1ad5f2b215f0c4,0x1896b1576840c5,0x28d652a915a0c6,
    0x28d6d1326f50c7,0x1ad5f3921af0c8,0x1896b1776c40c9,0x28d6d1126a50ca,0x28d653a91fa0cb,0x1a8b93d98460cc,
    0x189511798620cd,0x28d5315a8630ce,0x28cbf3ac8750cf,0x1ccbd2ab8250e0,0x2ad533a98560e1,0x2ccc32ae8250e2,
    0x28d5717f8530e3,0x1c9632a71480e4,0x2ad6d1a16fa0e5,0x28d670b815f0e6,0x28d7117d6f50e7,0x1ad6d0a165a0e8,
    0x3c9633a71c80e9,0x18d671981af0ea,0x18d7115d6a50eb,0x1ad532a98360ec,0x2ccbd3ab8750ed,0x1ccc33ae8750ee,
    0x18d5715f8630ef,0x150849c2491100,0x15084bc6491101,0x2ccd78aa521102,0x2ccd79aa531103,0x17138a75391104,
    0x17138a36391105,0x1555ab18461106,0x1555ab38471107,0x278ae9e25a4108,0x27142a363a2109,0x1715ca1a58110a,
    0x1715ca3a59110b,0x27142a753a210c,0x278aebe75a410d,0x1715ca7f59110e,0x1715ca5f58110f,0x285a1118421120,
    0x285a115c421121,0x385a7318421122,0x385a735c421123,0x285bb118421124,0x285bb15c421125,0x385c5318421126,
    0x385c535c421127,0x285d1114821128,0x385d1134831129,0x385d313683112a,0x385d513783112b,0x385d117c83112c,
    0x285d115c82112d,0x385d517f83112e,0x385d317e83112f,0x285eb118421140,0x285eb15c421141,0x385f1318421142,
    0x385f135c421143,0x285eb138431144,0x285eb17c431145,0x385f137c431146,0x385f1338431147,0x331f0b12184148,
    0x331f0b731c4149,0x29ce9bac4f514a,0x2f1a9a7d3a214b,0x331f0b321c414c,0x331f0b5318414d,0x2f1a9a3e3a214e,
    0x29ce99a84f514f,0x28601118621160,0x2860115e621161,0x3c605118721162,0x3c60515f721163,0x3860117e631164,
    0x38601138631165,0x2c605138731166,0x2c60517f731167,0x28655118621168,0x28657119621169,0x5ca2e74961416a,
    0x7ca2ff4f65416b,0x2865715f62116c,0x2865515e62116d,0x7ca2ef4965416e,0x5ca2f74f61416f,0x231928c1284180,
    0x2861f154821181,0x38615115821182,0x38621155821183,0x231c68c1284184,0x33a0e9f13b7185,0x45e2df254e7186,
    0x3866b155821187,0x231929c12c4188,0x2861f174831189,0x3862117583118a,0x3861513583118b,0x231c69c12c418c,
    0x33a0e8d13c718d,0x3866b17583118e,0x45e2d72549718f,0x199d05484921a0,0x286231568211a1,0x386171178211a2,
    0x386251578211a3,0x286651168211a4,0x2866d1568211a5,0x386671178211a6,0x4b9dbf2d5f61a7,0x386231768311a8,
    0x799d0d484b21a9,0x286171378311aa,0x286251778311ab,0x3866d1768311ac,0x386651368311ad,0x286671378311ae,
    0x2b9db72d5961af,0x2861f11c8211c0,0x23192ac32841c1,0x3862111d8211c2,0x3861515d8211c3,0x33a0ebb23b71c4,
    0x231c6ac32841c5,0x3866b11d8211c6,0x45e2cf214e71c7,0x33a0ea923c71c8,0x231c6bc32c41c9,0x45e2c7214971ca,
    0x3866b13d8311cb,0x2861f13c8311cc,0x23192bc32c41cd,0x3861517d8311ce,0x3862113d8311cf,0x2862311e8211e0,
    0x199d154c4921e1,0x3862511f8211e2,0x3861715f8211e3,0x2866d11e8211e4,0x2866515e8211e5,0x4b9daf285f61e6,
    0x3866715f8211e7,0x3866517e8311e8,0x3866d13e8311e9,0x2b9da7285961ea,0x2866717f8311eb,0x799d1d4c4b21ec,
    0x3862313e8311ed,0x2862513f8311ee,0x2861717f8311ef,0x154b88d2618200,0x1755e8f5f31201,0x154b8a94618202,
    0x1755eabaf31203,0x15150a14218204,0x1516aa18416205,0x15150a56218206,0x1516aa5c416207,0x270be8c2548208,
    0x271648c5a81209,0x27152a1632820a,0x2716ca3a54620b,0x27152a5532820c,0x2716ca7f54620d,0x270beac754820e,
    0x27164acfa8120f,0x188da744812220,0x28da6ce4832221,0x188db74c812222,0x28da7eec832223,0x285f70e8412224,
    0x2a6090e9612225,0x285f72ec412226,0x2a6092ef612227,0x2c6190e4912228,0x2c6350e6912229,0x2e61d0e591222a,
    0x2e6390e791222b,0x2e61d2ec91222c,0x2e6392ee91222d,0x2c6192ed91222e,0x2c6352ef91222f,0x285930a8412240,
    0x285c70a8412241,0x285932ac412242,0x285c72ac412243,0x2321ea32148244,0x3c60f2fb713245,0x2321ea73148246,
    0x3c60f0bc713247,0x33214a12158248,0x4ea2df4e754249,0x33220a7315824a,0x3326aa7315824b,0x33220a3215824c,
    0x3326aa3215824d,0x33214a5315824e,0x4ea2cf4975424f,0x285950e8412260,0x2c5c90aa512261,0x285952ec412262,
    0x2c5c92af512263,0x2c5fb2f9513264,0x3e60b2ba713265,0x2c5fb0bc513266,0x3e60b0fd713267,0x4a9178c8542268,
    0x4aa098c9641269,0x35637aa513826a,0x2e67b0a791226b,0x356378a413826c,0x2e67b2ae91226d,0x4a917acd54226e,
    0x4aa09acf64126f,0x18986622814280,0x285d70a4812281,0x28d926a4c16282,0x2c5db0b6913283,0x231d68c1248284,
    0x286590a8612285,0x33a408f1369286,0x3e6632aa712287,0x271925c164c288,0x3c6410f6913289,0x2e6230f591328a,
    0x3e62d0b791328b,0x239da8d136928c,0x33e629c12a728d,0x33e2c8d137928e,0x3c6832ff91328f,0x1cd8a6a3b162a0,
    0x2a5db0a58122a1,0x28d946b4c172a2,0x2e5d90b79132a3,0x35a41ca456f2a4,0x2a65d0a96122a5,0x2c64f0fc5132a6,
    0x3c65f2ab7122a7,0x2c6210f49132a8,0x3c62f0b69132a9,0x2e6170b59132aa,0x3e63b0f79132ab,0x2e6652bc9132ac,
    0x3e6812fe9132ad,0x35a0f72547c2ae,0x3c6792bf9132af,0x28d934a8c162c0,0x2c5db2ff9132c1,0x1898762a8142c2,
    0x285d72ac8122c3,0x33a40ab23692c4,0x3e6630ad7122c5,0x231d6ac32482c6,0x286592ae6122c7,0x33e2ca923792c8,
    0x3c6830b69132c9,0x239daa923692ca,0x33e62bc32a72cb,0x2e6232bc9132cc,0x3e62d2fe9132cd,0x271937c764c2ce,
    0x3c6412bf9132cf,0x28d954f8c172e0,0x2e5d92fe9132e1,0x1cd8b4a8b162e2,0x2a5db2ad8122e3,0x2c64f2b95132e4,
    0x3c65f0ac7122e5,0x35a40ea156f2e6,0x2a65d2af6122e7,0x35a0e72147c2e8,0x3c6790f69132e9,0x2e6650f59132ea,
    0x3e6810b79132eb,0x2e6172fc9132ec,0x3e63b2be9132ed,0x2c6212bd9132ee,0x3c62f2ff9132ef,0x154b89f2698300,
    0x1755e9d5f21301,0x1755eb9af21302,0x154b8bb4698303,0x15150a34298304,0x1516aa38476305,0x1516aa7c476306,
    0x15150a76298307,0x270be9c25c8308,0x271649c5a91309,0x2716ca1a52630a,0x27152a363a830b,0x27152a753a830c,
    0x2716ca5f52630d,0x27164bcfa9130e,0x270bebc75c830f,0x18da65e4812320,0x388daf44832321,0x388dbf4c832322,
    0x18da77ec812323,0x3a6091e9632324,0x385f71e8432325,0x385f73ec432326,0x3a6093ef632327,0x3c6351e6932328,
    0x3c6191e4932329,0x3e61d1e593232a,0x3e6391e793232b,0x3e6393ee93232c,0x3e61d3ec93232d,0x3c6193ed93232e,
    0x3c6353ef93232f,0x2321ea121c8340,0x3c60f3db723341,0x3c60f19c723342,0x2321ea531c8343,0x285931a8432344,
    0x285c71a8432345,0x285c73ac432346,0x285933ac432347,0x33220a121d8348,0x3326aa121d8349,0x4ea2c74971434a,
    0x33214a731d834b,0x33214a321d834c,0x4ea2d74e71434d,0x3326aa531d834e,0x33220a531d834f,0x2e60b39a723360,
    0x3c5fb3d9523361,0x3c5fb19c523362,0x2e60b1dd723363,0x3c5c91aa532364,0x385951e8432365,0x385953ec432366,
    0x3c5c93af532367,0x3e67b3ae932368,0x656379a41b8369,0x6a917bcd56236a,0x6aa09bcf65136b,0x6aa099c965136c,
    0x6a9179c856236d,0x65637ba51b836e,0x3e67b1a793236f,0x27192cc168c380,0x3c6411d6923381,0x3e62d197923382,
    0x2e6231d5923383,0x239da9f13f9384,0x33e628c12d7385,0x3c6833df923386,0x33e2c9f13e9387,0x18986e22854388,
    0x285d71a4832389,0x2c5db19692338a,0x28d92fa4c7638b,0x231d69c12c838c,0x286591a863238d,0x3e6633aa73238e,
    0x33a409d13f938f,0x2c62f1969233a0,0x3c6211d49233a1,0x3e6171959233a2,0x2e63b1d79233a3,0x2e6813de9233a4,
    0x3e66539c9233a5,0x55a0ff254bc3a6,0x2c67939f9233a7,0x3a5db1a58323a8,0x2cd8afa3b763a9,0x18d94f94c673aa,
    0x3e5d91979233ab,0x3a65d1a96323ac,0x55a415a459f3ad,0x3c64f1dc5233ae,0x2c65f3ab7323af,0x2e62339c9233c0,
    0x3e62d3de9233c1,0x3c64139f9233c2,0x27193ec768c3c3,0x33e2cbb23e93c4,0x3c6831969233c5,0x33e62ac32d73c6,
    0x239dabb23f93c7,0x33a40b923f93c8,0x3e6631ad7323c9,0x286593ae6323ca,0x231d6bc32c83cb,0x28d93da8c763cc,
    0x2c5db3df9233cd,0x285d73ac8323ce,0x18987e2a8543cf,0x2e63b39e9233e0,0x3e6173dc9233e1,0x3c62139d9233e2,
    0x2c62f3df9233e3,0x2c6791d69233e4,0x55a0ef214bc3e5,0x3e6651d59233e6,0x2e6811979233e7,0x2c65f1ac7323e8,
    0x3c64f3995233e9,0x55a407a159f3ea,0x3a65d3af6323eb,0x3e5d93de9233ec,0x18d95dd8c673ed,0x2cd8bda8b763ee,
    0x3a5db3ad8323ef,0x150549c12c4800,0x1513e9c2491801,0x155528c2418802,0x155529c2498803,0x35054bc32c4804,
    0x3513ebc6491805,0x35552ac6418806,0x35552bc6498807,0x270748d2384808,0x27148a96582809,0x33154a5316880a,
    0x33154a731e880b,0x2312ca1218480c,0x3314ea5318780d,0x33156a5317880e,0x33156a731f880f,0x189de542814820,
    0x389ded42854821,0x5521a62148a822,0x4468d118421823,0x589df54a814824,0x789dfd4a854825,0x7521b62548a826,
    0x6468d15c421827,0x58a1a548a14828,0x78a1ad48a54829,0x1aa87e5192682a,0x4468f11842182b,0x42a8ca1218482c,
    0x62a8ca321c482d,0x42a8ea1218482e,0x4469111842182f,0x231a0a12184840,0x231baa12184841,0x231d0a12148842,
    0x331d0a731c8843,0x231a0a321c4844,0x231baa321c4845,0x331d0a53148846,0x231d0a321c8847,0x331a6b12184848,
    0x331c4b12184849,0x331d2a5316884a,0x331d4a731f884b,0x331a6b321c484c,0x331c4b321c484d,0x331d4a5317884e,
    0x331d2a731e884f,0x15200621468860,0x75201e254e8861,0x35223e2546e862,0x44693118421863,0x35201625468864,
    0x55200e214e8865,0x15222e2146e866,0x6469315c421867,0x59e7a7c8a9e868,0x44695118421869,0x572894a158f86a,
    0x4469711842186b,0x5469513843186c,0x29e7aec8a7e86d,0x17289da157f86e,0x5469713843186f,0x150da721248880,
    0x231f68e1284881,0x23a188e1249882,0x23e1c9e12c9883,0x271a74e3248884,0x236088e1296885,0x23a348e1269886,
    0x23e389e12e9887,0x150daf212c8888,0x231f69e12c4889,0x23e1c8e125988a,0x23a189e12d988b,0x271a7de32c888c,
    0x236089e12f688d,0x23e388e127988e,0x23a349e12f988f,0x189e87428148a0,0x38a37cc2a458a1,0x5521c62148b8a2,
    0x446991184218a3,0x35a056254788a4,0x4469b1184218a5,0x7522562548f8a6,0x4469d1184218a7,0x18a375c2a158a8,
    0x389e8f428548a9,0x1521ce2143b8aa,0x546991384318ab,0x5469b1384318ac,0x55a05e254f88ad,0x35225e2547f8ae,
    0x5469d1384318af,0x171a66e12488c0,0x33608ae32968c1,0x33a34ae32698c2,0x33e38be32e98c3,0x350db7232488c4,
    0x331f6ae32848c5,0x33a18ae32498c6,0x33e1cbe32c98c7,0x350dbf232c88c8,0x331f6be32c48c9,0x33e1cae32598ca,
    0x33a18be32d98cb,0x171a6fe12c88cc,0x33608be32f68cd,0x33e38ae32798ce,0x33a34be32f98cf,0x15a046214788e0,
    0x6469b15c4218e1,0x5522462148f8e2,0x6469d15c4218e3,0x589e974a8148e4,0x78a36ec8a458e5,0x7521d62548b8e6,
    0x6469915c4218e7,0x58a367c8a158e8,0x789e9f4a8548e9,0x3521de2543b8ea,0x7469917c4318eb,0x7469b17c4318ec,
    0x75a04e214f88ed,0x15224e2147f8ee,0x7469d17c4318ef,0x1509c8c2483900,0x1713e8c3681901,0x1556c8c4816902,
    0x1556c9c4876903,0x2713eac5681904,0x3509cac6483905,0x3556cbcc876906,0x3556cacc816907,0x270b28f27c4908,
    0x170b2ab57c4909,0x35d6ebcc83690a,0x35d6eacc85690b,0x3514ea342f790c,0x1514ea762f790d,0x33170a731d690e,
    0x33170a531b690f,0x18a00546814920,0x38a00d46854921,0x5f27a7a9e8a922,0x52a94a53184923,0x78a01d4e854924,
    0x58a0154e814925,0x42a94a12184926,0x2f27b5a7e8a927,0x38a23d46e54928,0x18a23546e14929,0x58e88cc8f1592a,
    0x18e89ec7f1592b,0x42a92a1218492c,0x62a92a321c492d,0x42a96a1218492e,0x52a96a5318492f,0x23200a12186940,
    0x33200a731e6941,0x23254a12186942,0x23256a321f6943,0x23200a321e6944,0x33200a53186945,0x23256a12196946,
    0x23254a321e6947,0x33a04a12187948,0x23a04a53187949,0x55a2e72149694a,0x75a2f72549694b,0x33a04a321f794c,
    0x23a04a731f794d,0x75a2ff254f694e,0x55a2ef214f694f,0x4469f118421960,0x446a1118421961,0x446a3118421962,
    0x746a317c431963,0x646a115c421964,0x6469f15c421965,0x546a3138431966,0x646a315c421967,0x42aa2a12184968,
    0x52aa2a53184969,0x3d25e727c6896a,0x5d25f72bc6896b,0x72aa2a731c496c,0x62aa2a321c496d,0x7d25ef27ce896e,
    0x1d25ff2bce896f,0x231948e1284980,0x239fa9f1395981,0x455178a4285982,0x3aa378c3841983,0x239c88c12a5984,
    0x33e0a9d13a7985,0x456098a4196986,0x23e7a9c12e9987,0x231949e12c4988,0x239fa8d13c5989,0x3aa379c385198a,
    0x455179a42d598b,0x239c89c12f598c,0x33e0a8f13d798d,0x23e7a8c127998e,0x456099a41f698f,0x19a545468749a0,
    0x29e64d58ec59a1,0x38a0a7468149a2,0x1ea3bcc7e459a3,0x446a51184219a4,0x446a71184219a5,0x446a91184219a6,
    0x446ab1184219a7,0x59e64578e959a8,0x79a54d468349a9,0x18a0af468549aa,0x3ea3b5c7e159ab,0x546a71384319ac,
    0x546a51384319ad,0x546a91384319ae,0x546ab1384319af,0x23e0ab923a79c0,0x339c8ac32a59c1,0x33e7abc32e99c2,
    0x65609aa51969c3,0x339fabb23959c4,0x33194ae32849c5,0x6aa37acb8419c6,0x65517aa62859c7,0x339faa923c59c8,
    0x33194be32c49c9,0x65517ba62d59ca,0x6aa37bcb8519cb,0x23e0aab23d79cc,0x339c8bc32f59cd,0x65609ba51f69ce,
    0x33e7aac32799cf,0x646a715c4219e0,0x646a515c4219e1,0x646ab15c4219e2,0x646a915c4219e3,0x69e65d16ec59e4,
    0x59a5554e8749e5,0x6ea3aec9e459e6,0x78a0b74e8149e7,0x39a55d4e8349e8,0x19e65536e959e9,0x4ea3a7c9e159ea,
    0x58a0bf4e8549eb,0x746a517c4319ec,0x746a717c4319ed,0x746ab17c4319ee,0x746a917c4319ef,0x178bc8c2538a00,
    0x159628c4861a01,0x175528c3618a02,0x1756c9c5a76a03,0x27552ac5618a04,0x2756cbcfa76a05,0x278bcac7538a06,
    0x35962acc861a07,0x278c28c2568a08,0x271669f5f91a09,0x178c2ac7568a0a,0x17166bbaf91a0b,0x27156a55378a0c,
    0x27170a5f5b6a0d,0x17156a16378a0e,0x17170a1a5b6a0f,0x151e8721428a20,0x3ca04d47854a21,0x15236ea152aa22,
    0x52a9aa53184a23,0x35237ca452aa24,0x42a9aa12184a25,0x351e9725428a26,0x5ca05d4f854a27,0x58a1c548b14a28,
    0x78a24d48f54a29,0x18a1d543b14a2a,0x38a25d47f54a2b,0x42a98a12184a2c,0x42a9ca12184a2d,0x52a98a53184a2e,
    0x52a9ca53184a2f,0x1d1d0629284a40,0x23264a12168a41,0x33222a73168a42,0x3326ca73168a43,0x23222a32168a44,
    0x2326ca32168a45,0x7d1d162b284a46,0x33264a53168a47,0x33216a12178a48,0x33266a12178a49,0x23216a53178a4a,
    0x23266a53178a4b,0x33224a32178a4c,0x4d5dbf4f6d5a4d,0x23224a73178a4e,0x2d5daf496d5a4f,0x1d254627468a60,
    0x42aa4a12184a61,0x5f26467958ea62,0x52aa6a53184a63,0x2f26563c58ea64,0x42aa6a12184a65,0x7d255623468a66,
    0x52aa4a53184a67,0x3520a721468a68,0x42aa8a12184a69,0x1520b725468a6a,0x52aa8a53184a6b,0x15e3bca457ea6c,
    0x42aaaa12184a6d,0x35e3aea157ea6e,0x52aaaa53184a6f,0x1798a5c163ba80,0x3ca41cc6f45a81,0x23a208f1349a82,
    0x23e649d13c9a83,0x235da8c1258a84,0x2365c8c1296a85,0x33a2e8d1369a86,0x33e809f13e9a87,0x271945d174ca88,
    0x23a4e8f13c5a89,0x23e168d1359a8a,0x3ca0ef47c54a8b,0x23dd88d1379a8c,0x33a5e9c12b7a8d,0x33e3a8f1379a8e,
    0x33a789d13f9a8f,0x198f4748496aa0,0x1ca358c6941aa1,0x5f21c639583aa2,0x18a89a77864aa3,0x15a358a4169aa4,
    0x199c98c84a5aa5,0x7d1d366b286aa6,0x446ad118421aa7,0x59e1c558395aa8,0x799d2d686b2aa9,0x1a91aec5d46aaa,
    0x1ea399c7951aab,0x15289976478aac,0x42aaca12184aad,0x15e39aa5179aae,0x1f20b9fd7e6aaf,0x23a2ea92369ac0,
    0x23e80bb23e9ac1,0x335daac3258ac2,0x3365cac3296ac3,0x33a20ab2349ac4,0x33e64b923c9ac5,0x2798b7c763bac6,
    0x5ca40ec9f45ac7,0x33e16a92359ac8,0x5ca0ff4bc54ac9,0x1719579674caca,0x33a4eab23c5acb,0x23e3aab2379acc,
    0x23a78b923f9acd,0x33dd8a92379ace,0x23a5ebc32b7acf,0x1d1d2669286ae0,0x646ad15c421ae1,0x35a35aa5169ae2,
    0x599c9acc4a5ae3,0x2f21d67c583ae4,0x58a89a3f864ae5,0x598f574c496ae6,0x7ca35acf941ae7,0x4a91bcc8d46ae8,
    0x6ea39bce951ae9,0x19e1d51b395aea,0x399d3d6e6b2aeb,0x35e398a4179aec,0x6f20bbba7e6aed,0x35289932478aee,
    0x52aaca53184aef,0x178bc9c25b8b00,0x159629c4871b01,0x1756c8c5a16b02,0x175529c3698b03,0x27552bc5698b04,
    0x2756cacfa16b05,0x35962bcc871b06,0x278bcbc75b8b07,0x278c29c25e8b08,0x271668d5f81b09,0x17166a9af81b0a,
    0x178c2bc75e8b0b,0x27156a753f8b0c,0x27170a7f5d6b0d,0x17170a3a5d6b0e,0x17156a363f8b0f,0x1ca04547814b20,
    0x551e8f214a8b21,0x552367a158ab22,0x72a9aa731c4b23,0x62a9aa321c4b24,0x752375a458ab25,0x751e9f254a8b26,
    0x7ca0554f814b27,0x58a24548f14b28,0x78a1cd48b54b29,0x38a1dd43b54b2a,0x18a25547f14b2b,0x62a9ca321c4b2c,
    0x62a98a321c4b2d,0x72a98a731c4b2e,0x72a9ca731c4b2f,0x23222a121e8b40,0x2326ca121e8b41,0x33264a731e8b42,
    0x7d1d1e2b2c4b43,0x1d1d0e292c4b44,0x23264a321e8b45,0x3326ca531e8b46,0x33222a531e8b47,0x33224a121f8b48,
    0x4d5db74f685b49,0x2d5da749685b4a,0x23224a531f8b4b,0x33216a321f8b4c,0x33266a321f8b4d,0x23266a731f8b4e,
    0x23216a731f8b4f,0x62aa6a321c4b60,0x6f265e1c56eb61,0x3d255e234e8b62,0x72aa4a731c4b63,0x62aa4a321c4b64,
    0x5d254e274e8b65,0x1f264e5956eb66,0x72aa6a731c4b67,0x62aaaa321c4b68,0x65e3b5a459eb69,0x45e3a7a159eb6a,
    0x72aaaa731c4b6b,0x62aa8a321c4b6c,0x7520af214e8b6d,0x5520bf254e8b6e,0x72aa8a731c4b6f,0x27194cf178cb80,
    0x23a4e9d1395b81,0x3ca0e747c14b82,0x23e169f13c9b83,0x23dd89f13e9b84,0x33a5e8c12c7b85,0x33a788f1369b86,
    0x33e3a9d13e9b87,0x1798acc168bb88,0x3ca415c6f15b89,0x23e648f1359b8a,0x23a209d13d9b8b,0x235da9c12d8b8c,
    0x2365c9c12f6b8d,0x33e808d1379b8e,0x33a2e9f13f9b8f,0x199d2568692ba0,0x29e1cd783c5ba1,0x3a91a7c5d26ba2,
    0x3ea398c7941ba3,0x62aaca321c4ba4,0x552899564f8ba5,0x65e39ba51e9ba6,0x5f20b8dd786ba7,0x3ca359c6951ba8,
    0x798f4f484f6ba9,0x1f21ce195b3baa,0x38a89a57824bab,0x799c99c84f5bac,0x75a359a41f9bad,0x3d1d3e6b2e6bae,
    0x546ad138431baf,0x23e3ab923e9bc0,0x23a78ab2369bc1,0x23a5eac32c7bc2,0x33dd8bb23e9bc3,0x33e16bb23c9bc4,
    0x5ca0f74bc14bc5,0x33a4eb92395bc6,0x17195eb678cbc7,0x33a20b923d9bc8,0x33e64ab2359bc9,0x5ca407c9f15bca,
    0x2798bec768bbcb,0x23a2ebb23f9bcc,0x23e80a92379bcd,0x3365cbc32f6bce,0x335dabc32d8bcf,0x2f20ba9a786be0,
    0x45e399a41e9be1,0x752899124f8be2,0x72aaca731c4be3,0x4ea39ace941be4,0x6a91b5c8d26be5,0x69e1dd3b3c5be6,
    0x599d356e692be7,0x78a89a1f824be8,0x6f21de5c5b3be9,0x398f5f4c4f6bea,0x5ca35bcf951beb,0x746ad17c431bec,
    0x5d1d2e692e6bed,0x55a35ba51f9bee,0x399c9bcc4f5bef]

theorem row9_18 : row9 packed9 18 1032 matches9_18 = true := by decide +kernel

def matches9_19 : List ℕ :=
  [0x1ac5113c421001,0x2cc710ad421002,0x2ac711ae431003,0x18881119142004,0x1cc9935b352005,0x1aca535c452006,
    0x1cca537b472007,0x188c5111842008,0x188c5113842009,0x1c8c513786200a,0x1c8c513586200b,0x188c511984200c,
    0x188c511b84200d,0x188c511d84200e,0x1c8c513d86200f,0x1cc510b8412020,0x2ac51198432021,0x1cc7119c413022,
    0x6e8f8cc9146023,0x1cd3b0fe135024,0x2ad3b1d8165025,0x1cd450b9235026,0x6e8febcd162027,0x3e557135831028,
    0x3e557134831029,0x2c55711682102a,0x2c55711782102b,0x3e55713d83102c,0x3e55713c83102d,0x2c55711e82102e,
    0x2c55711f82102f,0x1c8810a8124040,0x1ad3b17f153041,0x2cca52e8425042,0x2ad4513b253043,0x188811a8164044,
    0x1cd3b15f163045,0x2cd4511b263046,0x2aca53e8475047,0x1c9691331c4048,0x1c9691371c4049,0x1c96913f1c404a,
    0x1896911e18404b,0x1c9691321c404c,0x1c9691361c404d,0x1896911b18404e,0x1896911f18404f,0x1ac992e8325060,
    0x2cd3b1eb156061,0x2aca52fe427062,0x4a8fe7cc126063,0x1ad3b0e8136064,0x2cc993e8375065,0x1cca53db457066,
    0x6e8feecc146067,0x2c571318621068,0x2c571319621069,0x3e57133c63106a,0x2c57131b62106b,0x2c57131e62106c,
    0x2c57131f62106d,0x3e57133a63106e,0x3e57133b63106f,0x188c50b1826080,0x2e5570a4812081,0x388c50b7826082,
    0x2c5570b6813083,0x1c9690a2148084,0x3c5712bf613085,0x3c9690aa148086,0x2c5712bc613087,0x1c8c5191846088,
    0x2c5571a4832089,0x3c5571a683208a,0x3c8c519784608b,0x189691a21c808c,0x3e57139f62308d,0x2e57139c62308e,
    0x389691aa1c808f,0x188c50b38260a0,0x3c5570b48130a1,0x388c50b58260a2,0x3e5570a78120a3,0x189690b714c0a4,
    0x2e5712a96120a5,0x3c9690ae1480a6,0x2c5712bd6130a7,0x2e5571948230a8,0x388c51a38640a9,0x1c8c51958460aa,
    0x2c5571a78320ab,0x3c5713a96320ac,0x389691a61c80ad,0x189691ae1c80ae,0x3e57139d6230af,0x1c8c50a98240c0,
    0x3c5570bd8130c1,0x388c50bf8260c2,0x3e5570ae8120c3,0x189690b214c0c4,0x2e5712ae6120c5,0x3c9690ab1480c6,
    0x2c5712ba6130c7,0x1c96919218c0c8,0x2c5713ae6320c9,0x3c5713ac6320ca,0x389691ab1c80cb,0x188c51a98640cc,
    0x3e55719d8230cd,0x3c5571ae8320ce,0x3c8c519f8460cf,0x1c8c50ab8240e0,0x2e5570ad8120e1,0x388c50bd8260e2,
    0x3e5570af8120e3,0x1c9690a71480e4,0x2e5712af6120e5,0x3c9690af1480e6,0x2c5712bb6130e7,0x2e5713986230e8,
    0x389691a71c80e9,0x189691af1c80ea,0x3e57139b6230eb,0x3c5571ad8320ec,0x3c8c519b8460ed,0x1c8c519d8460ee,
    0x2c5571af8320ef,0x188c88c8421100,0x1acccaec721101,0x2ccd38ac721102,0x2acd39af731103,0x3e983a5d741104,
    0x28d8195c461105,0x2cd8d95c361106,0x2ad8d97b371107,0x18996a12841108,0x18996a13841109,0x1c996a3785110a,
    0x1c996a3685110b,0x18996a1a84110c,0x18996a1b84110d,0x18996a1e84110e,0x1c996a3e85110f,0x1ad9a57b513120,
    0x2cd9ad59523121,0x2ad9c73d413122,0x6e8fa9c9362123,0x2c5b715f521124,0x3e5b717c531125,0x358e5ee9736126,
    0x3e5c131f521127,0x3e5d5135931128,0x3e5d5134931129,0x2c5d511692112a,0x2c5d511792112b,0x3e5d513c93112c,
    0x3e5d513d93112d,0x2c5d511f92112e,0x2c5d511e92112f,0x1f1b466e341140,0x2e5ed358521141,0x5f1c06fb241142,
    0x275c275c745143,0x171b4e6b351144,0x2c5ed37b531145,0x2d5c2f7d715146,0x571c0fde251147,0x2864d118421148,
    0x2864d119421149,0x2864d11a42114a,0x2a64d13e43114b,0x2864d11c42114c,0x2864d11d42114d,0x2a64d13b43114e,
    0x2a64d13a43114f,0x2e5ff31a721160,0x45cdff5e756161,0x351c3d9e362162,0x3bdbd9ff625163,0x3bcdf77d736164,
    0x3c5ff339731165,0x7d1c34ba342166,0x45dbd8d8675167,0x3c65733e731168,0x3c65733f731169,0x2e65731a72116a,
    0x3c65733c73116b,0x3c65733973116c,0x3c65733873116d,0x2e65731d72116e,0x2e65731c72116f,0x28629114821180,
    0x28639154821181,0x38629115821182,0x38639155821183,0x28671114821184,0x2867d154821185,0x38671115821186,
    0x3867d155821187,0x2a629134831188,0x2a639174831189,0x3a63917583118a,0x3a62913583118b,0x2a67113483118c,
    0x2a67d17483118d,0x3a67d17583118e,0x3a67113583118f,0x286291168211a0,0x286391568211a1,0x386291178211a2,
    0x386391578211a3,0x286711168211a4,0x2867d1568211a5,0x386711178211a6,0x3867d1578211a7,0x3a6391768311a8,
    0x3a6291368311a9,0x2a6291378311aa,0x2a6391778311ab,0x3a67d1768311ac,0x3a6711368311ad,0x2a6711378311ae,
    0x2a67d1778311af,0x2862911c8211c0,0x2863915c8211c1,0x3862911d8211c2,0x3863915d8211c3,0x2867111c8211c4,
    0x2867d15c8211c5,0x3867111d8211c6,0x3867d15d8211c7,0x2a67113c8311c8,0x2a67d17c8311c9,0x3a67d17d8311ca,
    0x3a67113d8311cb,0x2a62913c8311cc,0x2a63917c8311cd,0x3a63917d8311ce,0x3a62913d8311cf,0x2862911e8211e0,
    0x2863915e8211e1,0x3862911f8211e2,0x3863915f8211e3,0x2867111e8211e4,0x2867d15e8211e5,0x3867111f8211e6,
    0x3867d15f8211e7,0x3a67d17e8311e8,0x3a67113e8311e9,0x2a67113f8311ea,0x2a67d17f8311eb,0x3a63917e8311ec,
    0x3a62913e8311ed,0x2a62913f8311ee,0x2a63917f8311ef,0x1c8c854c412200,0x1cd9a8fe531201,0x1acd351b712202,
    0x1cd9cab9431203,0x171b4a5d314204,0x2c5ff2ad712205,0x171c0b79214206,0x7d1c3dad326207,0x2a6290a4812208,
    0x2a6290a6812209,0x2a6290a581220a,0x2a6290a781220b,0x2a6290ac81220c,0x2a6290ae81220d,0x2a6290ad81220e,
    0x2a6290af81220f,0x1cccc75b712220,0x2ad9ace8532221,0x1ccd359d713222,0x4a8fa5ca326223,0x2c5ed2ed512224,
    0x4bcdfee9765225,0x7d5c2aeb754226,0x45dbd5f9652227,0x2a6390e4812228,0x2a6390e6812229,0x2a6390e581222a,
    0x2a6390e781222b,0x2a6390ec81222c,0x2a6390ee81222d,0x2a6390ed81222e,0x2a6390ef81222f,0x3a98366a714240,
    0x2e5b70ea512241,0x1ad8d4ef316242,0x598e5f5e763243,0x1f1b4e5f315244,0x35cdfaf8763245,0x775c2ef9751246,
    0x351c393c324247,0x2a6710a4812248,0x2a6710a6812249,0x2a6710a581224a,0x2a6710a781224b,0x2a6710ac81224c,
    0x2a6710ae81224d,0x2a6710ad81224e,0x2a6710af81224f,0x2ed814e8416260,0x3c5b70fe513261,0x1cd8d4fd317262,
    0x2c5c12aa512263,0x2e5ed2f9513264,0x3e5ff2bb713265,0x1f1c0fea215266,0x3bdbd56a657267,0x2a67d0e4812268,
    0x2a67d0e6812269,0x2a67d0e581226a,0x2a67d0e781226b,0x2a67d0ec81226c,0x2a67d0ee81226d,0x2a67d0ed81226e,
    0x2a67d0ef81226f,0x18996632815280,0x2e5d50a4912281,0x38996637815282,0x2c5d50b6913283,0x2864d0bc413284,
    0x2c6572a8712285,0x3864d0bf413286,0x3c6572aa712287,0x286290b4813288,0x386390f6813289,0x286390f581328a,
    0x386290b781328b,0x286710bc81328c,0x3867d0fe81328d,0x2867d0fd81328e,0x386710bf81328f,0x189966338152a0,
    0x3c5d50b49132a1,0x389966368152a2,0x3e5d50a79122a3,0x2a64d0a94122a4,0x3e6572bf7132a5,0x3864d0be4132a6,
    0x3c6572ab7122a7,0x286390f48132a8,0x386290b68132a9,0x286290b58132aa,0x386390f78132ab,0x2867d0fc8132ac,
    0x386710be8132ad,0x286710bd8132ae,0x3867d0ff8132af,0x1c99662a8142c0,0x3c5d50bc9132c1,0x3899663f8152c2,
    0x3e5d50af9122c3,0x2a64d0ac4122c4,0x3e6572b97132c5,0x3864d0bb4132c6,0x3c6572ad7122c7,0x286710b48132c8,
    0x3867d0f68132c9,0x2867d0f58132ca,0x386710b78132cb,0x286290bc8132cc,0x386390fe8132cd,0x286390fd8132ce,
    0x386290bf8132cf,0x1c99662b8142e0,0x2e5d50ac9122e1,0x3899663e8152e2,0x3e5d50ae9122e3,0x2864d0b94132e4,
    0x3e6572b87132e5,0x3864d0ba4132e6,0x3c6572ac7122e7,0x2867d0f48132e8,0x386710b68132e9,0x286710b58132ea,
    0x3867d0f78132eb,0x286390fc8132ec,0x386290be8132ed,0x286290bd8132ee,0x386390ff8132ef,0x188c8d4c432300,
    0x1ad9a9de521301,0x1ad9cb99421302,0x1ccd3d3b732303,0x1f1b4a7d354304,0x2e5ff3ad732305,0x751c34ad346306,
    0x1f1c0b59254307,0x286291a4832308,0x286291a6832309,0x286291a783230a,0x286291a583230b,0x286291ac83230c,
    0x286291ae83230d,0x286291af83230e,0x286291ad83230f,0x1cd9a5e9512320,0x2acccf7b732321,0x2acd3cbf723322,
    0x6e8facca346323,0x35cdf7e9735324,0x3e5ed3ed532325,0x275c2beb714326,0x3bdbdcd9672327,0x386391e6832328,
    0x386391e4832329,0x386391e583232a,0x386391e783232b,0x386391ee83232c,0x386391ec83232d,0x386391ed83232e,
    0x386391ef83232f,0x171b467b345340,0x3bcdfbdd753341,0x3d1c391a364342,0x7d5c27dd741343,0x3e983e6a754344,
    0x2c5b71ea532345,0x558e577e753346,0x1cd8ddef376347,0x286711ac832348,0x286711ae832349,0x286711af83234a,
    0x286711ad83234b,0x286711a483234c,0x286711a683234d,0x286711a783234e,0x286711a583234f,0x2c5ff399723360,
    0x3c5ed3db523361,0x571c06ee245362,0x45dbdd68627363,0x2e5b71dc523364,0x18d81de8476365,0x2ad8dddb367366,
    0x3e5c13aa532367,0x3867d1ee832368,0x3867d1ec832369,0x3867d1ed83236a,0x3867d1ef83236b,0x3867d1e683236c,
    0x3867d1e483236d,0x3867d1e583236e,0x3867d1e783236f,0x2a629194823380,0x3a6391d6823381,0x3a629197823382,
    0x2a6391d5823383,0x2a67119c823384,0x3a67d1de823385,0x3a67119f823386,0x2a67d1dd823387,0x1c996e12845388,
    0x2c5d51a4932389,0x3c5d51a693238a,0x3c996e1784538b,0x2a64d19c42338c,0x2e6573a873238d,0x3e6573aa73238e,
    0x3a64d19f42338f,0x2a6291968233a0,0x3a6391d48233a1,0x3a6291958233a2,0x2a6391d78233a3,0x2a67119e8233a4,
    0x3a67d1dc8233a5,0x3a67119d8233a6,0x2a67d1df8233a7,0x2e5d51949233a8,0x38996e238543a9,0x1c996e168453aa,
    0x2c5d51a79323ab,0x2c65739f7233ac,0x3a64d19d4233ad,0x2a64d19e4233ae,0x2e6573ab7323af,0x2a62919c8233c0,
    0x3a6391de8233c1,0x3a62919f8233c2,0x2a6391dd8233c3,0x2a6711948233c4,0x3a67d1d68233c5,0x3a6711978233c6,
    0x2a67d1d58233c7,0x2864d1ac4323c8,0x3c6573997233c9,0x2c65739a7233ca,0x3a64d19b4233cb,0x18996e2a8543cc,
    0x3e5d519c9233cd,0x3c5d51af9323ce,0x3c996e1f8453cf,0x2a62919e8233e0,0x3a6391dc8233e1,0x3a62919d8233e2,
    0x2a6391df8233e3,0x2a6711968233e4,0x3a67d1d48233e5,0x3a6711958233e6,0x2a67d1d78233e7,0x3e6573ae7323e8,
    0x3a64d1994233e9,0x2a64d19a4233ea,0x2e6573ac7323eb,0x3c5d51ac9323ec,0x3c996e1b8453ed,0x1c996e1e8453ee,
    0x2c5d51ae9323ef,0x188fc8c1842800,0x1e9f09c2a51801,0x4e9f0cc8a45802,0x4a9f05c8a15803,0x2868d114821804,
    0x1aa94a51784805,0x1aa9aa51b84806,0x1ea9aa71bc4807,0x18910ac1e42808,0x189fcac2d41809,0x15668ab3d1880a,
    0x1f668b93d9880b,0x2c68f114c2180c,0x4ae89ecfd1580d,0x4ea25d4fd5480e,0x4aa2554fd1480f,0x1e9f0542a14820,
    0x3a9f0d42a54821,0x6e9f09c8a51822,0x7c8fc549824823,0x6ea9aa7abc4824,0x4aa9aa5ab84825,0x4aa94a56784826,
    0x6868d11c821827,0x1aa25542d14828,0x3ea25d42d54829,0x1ae89ec2d1582a,0x4c68f118c2182b,0x6f668b9ed9882c,
    0x35668abed1882d,0x589fcacfd4182e,0x58910acfe4282f,0x2868d0b4813840,0x6aa9a67ab4c841,0x3ea9a661b48842,
    0x6ea94666748843,0x2a68d194823844,0x6ea9ae5ab8c845,0x6aa94e667c8846,0x3aa9ae61bc8847,0x2a6992a4812848,
    0x59a4feeedc9849,0x6be657e3d9c84a,0x446af11842184b,0x286993a483284c,0x55a4f7eed5984d,0x466af13843184e,
    0x65e65ee3d5c84f,0x1aa9467174c860,0x4ea9a66ab48861,0x3aa9a671b4c862,0x7a68d0ac812863,0x6aa9ae6abc8864,
    0x3ea94e5178c865,0x1ea9ae51b8c866,0x6868d1ac832867,0x45e65eeed5c868,0x766af13c431869,0x75a4f7e3d5986a,
    0x686993ac83286b,0x646af11c42186c,0x3be657eed9c86d,0x19a4fee3dc986e,0x7a6992ac81286f,0x189107c1e26880,
    0x1ea258c2d41881,0x4f668733d81882,0x2ce89f42d51883,0x28699314821884,0x4be65f5edc5885,0x15e65bd3dc9886,
    0x19a4fbd3d95887,0x1c910ec1e46888,0x1aa259c2d51889,0x2ae89742d4188a,0x45668f13d9188b,0x2a69933483188c,
    0x45e6577ed9588d,0x15a4faf3dc588e,0x1be65af3d5988f,0x189fc7c2d158a0,0x3aa25cc2d458a1,0x456687a3d898a2,
    0x5e68f0a8c128a3,0x55a4ff5ed9c8a4,0x746af0bc4138a5,0x566af0a84128a6,0x7a69939c8238a7,0x1ea255c2d158a8,
    0x3c9fcec2d458a9,0x1f668ea3d198aa,0x4c68f1a8c328ab,0x666af19c4238ac,0x39a4f77ed5c8ad,0x446af1a84328ae,
    0x686992bc8138af,0x2c68f0b4c138c0,0x656687aed898c1,0x6aa25ccfd458c2,0x7c9fc74fd148c3,0x2a6993948238c4,
    0x666af0ac4128c5,0x546af0b84138c6,0x75a4ff53d9c8c7,0x286992b48138c8,0x646af1ac4328c9,0x79a4f773d5c8ca,
    0x566af1984238cb,0x2e68f194c238cc,0x6f668eaed198cd,0x789fcf4fd548ce,0x6ea255cfd158cf,0x4ae89bcfd548e0,
    0x3f66873ed818e1,0x6ea258cfd418e2,0x7c91074fe248e3,0x59a4fbded958e4,0x35e65bdedc98e5,0x1be65f53dc58e6,
    0x6869931c8218e7,0x4be65afed598e8,0x35a4fafedc58e9,0x65e65773d958ea,0x7a69933c8318eb,0x65668f1ed918ec,
    0x7ce89acfd148ed,0x4aa259cfd518ee,0x58910f4fe648ef,0x1c8fccc7846900,0x1e9f09c3a51901,0x6a9f0d4ca54902,
    0x6e9f054ca14903,0x2868d115821904,0x1aa94a55784905,0x1aa9aa55b84906,0x1ea9aa75bc4907,0x189fcac3d41908,
    0x18910ac3e42909,0x1f668b9bd9890a,0x15668abbd1890b,0x4ae89ecad1590c,0x2c68f115c2190d,0x4aa2554bd1490e,
    0x4ea25d4bd5490f,0x1e9f0546a14920,0x3a9f0d46a54921,0x6e9f09c9a51922,0x588fc8cb842923,0x6ea9aa7ebc4924,
    0x4aa9aa5eb84925,0x4aa94a52784926,0x6868d11d821927,0x3ea25d46d54928,0x1aa25546d14929,0x4c68f119c2192a,
    0x1ae89ec7d1592b,0x35668ab6d1892c,0x6f668b96d9892d,0x58910acde4292e,0x589fcaced4192f,0x2868d0b7813940,
    0x6aa9a676b4c941,0x3ea9a669b48942,0x4aa9467a74c943,0x2a68d197823944,0x6ea9ae56b8c945,0x4ea94e5a78c946,
    0x3aa9ae69bc8947,0x59a4fee7dc9948,0x2a6992a6812949,0x446af11942194a,0x6be657efd9c94b,0x55a4f7e7d5994c,
    0x286993a683294d,0x65e65eefd5c94e,0x466af13943194f,0x1aa9467d74c960,0x4ea9a662b48961,0x3aa9a67db4c962,
    0x6868d0bf813963,0x6aa9ae62bc8964,0x3ea94e5d78c965,0x1ea9ae5db8c966,0x7a68d19f823967,0x766af13d431968,
    0x45e65ee2d5c969,0x686993ae83296a,0x75a4f7ead5996b,0x3be657e2d9c96c,0x646af11d42196d,0x7a6992ae81296e,
    0x19a4feeadc996f,0x1f668732d81980,0x2ae89bc6d54981,0x389107c7e26982,0x3ea258c3d41983,0x65e65bdadc9984,
    0x79a4fbd6d95985,0x38699315821986,0x3be65f5bdc5987,0x15668f12d91988,0x2ce89ac6d14989,0x3aa259c3d5198a,
    0x3c910ec7e4698b,0x6be65afad5998c,0x75a4faf6dc598d,0x35e6577bd9598e,0x3a69933583198f,0x156687aad899a0,
    0x5c68f0bbc139a1,0x389fc7c7d159a2,0x1aa25cc7d459a3,0x466af0aa4129a4,0x6a69939f8239a5,0x35a4ff52d9c9a6,
    0x646af0bf4139a7,0x4e68f19bc239a8,0x4f668eaad199a9,0x1c9fcec7d459aa,0x3ea255c7d159ab,0x786992bf8139ac,
    0x546af1aa4329ad,0x59a4f772d5c9ae,0x766af19f4239af,0x4aa25ccad459c0,0x789fc7cad159c1,0x3c68f0b7c139c2,
    0x356687a7d899c3,0x446af0bb4139c4,0x15a4ff5fd9c9c5,0x3a6993978239c6,0x766af0ae4129c7,0x466af19b4239c8,
    0x19a4f77fd5c9c9,0x746af1ae4329ca,0x386992b78139cb,0x4ea255cad159cc,0x7c9fcecad459cd,0x3f668ea7d199ce,
    0x3e68f197c239cf,0x4ea258ced419e0,0x789107c9e269e1,0x7ae89bcbd549e2,0x6f66873fd819e3,0x6be65f56dc59e4,
    0x7869931d8219e5,0x39a4fbdbd959e6,0x45e65bd7dc99e7,0x6a69933d8319e8,0x15e65776d959e9,0x55a4fafbdc59ea,
    0x3be65af7d599eb,0x5c910ec9e469ec,0x6aa259ced519ed,0x4ce89acbd149ee,0x35668f1fd919ef,0x1c8fc9c7862a00,
    0x1a9f08c6a41a01,0x6a9f0d4da54a02,0x4a9f05c9a15a03,0x2a68d137831a04,0x1ea94a7d7c4a05,0x1aa9aa59b84a06,
    0x1ea9aa7dbc4a07,0x15668ab2d18a08,0x1f668b9ad98a09,0x1c910bc7e62a0a,0x1c9fcbc7d51a0b,0x4ea25d4ad54a0c,
    0x4aa2554ed14a0d,0x2e68f137c31a0e,0x4ce897cbd45a0f,0x1e9f0543a14a20,0x3a9f0d47a54a21,0x6e9f09cda51a22,
    0x7c8fcccd846a23,0x6ea9aa76bc4a24,0x4aa9aa52b84a25,0x4aa94a5e784a26,0x6868d11e821a27,0x1ae89ec3d15a28,
    0x4c68f11ac21a29,0x1aa25543d14a2a,0x3ea25d47d54a2b,0x589fcacbd41a2c,0x58910acbe42a2d,0x6f668b97d98a2e,
    0x35668abfd18a2f,0x2868d0b5813a40,0x6aa9a67eb4ca41,0x3ea9a665b48a42,0x6ea94662748a43,0x2a68d196823a44,
    0x6ea9ae52b8ca45,0x4ea94e5e78ca46,0x3aa9ae6dbc8a47,0x6be657ead9ca48,0x446af11a421a49,0x2a6992a5812a4a,
    0x59a4fee2dc9a4b,0x466af13b431a4c,0x65e65ee6d5ca4d,0x286993a7832a4e,0x55a4f7ebd59a4f,0x1aa9467574ca60,
    0x4ea9a66eb48a61,0x3aa9a675b4ca62,0x7a68d0ad812a63,0x6aa9ae66bc8a64,0x3ea94e5978ca65,0x1ea9ae59b8ca66,
    0x7a68d19e823a67,0x75a4f7e6d59a68,0x686993af832a69,0x45e65eebd5ca6a,0x766af13f431a6b,0x19a4feefdc9a6c,
    0x7a6992ad812a6d,0x646af11e421a6e,0x3be657e7d9ca6f,0x189fc7c3d15a80,0x3aa25cc6d45a81,0x456687abd89a82,
    0x5e68f0a9c12a83,0x55a4ff57d9ca84,0x746af0bd413a85,0x566af0a9412a86,0x7a69939e823a87,0x1f668ea2d19a88,
    0x5e68f19ac23a89,0x1ea255c3d15a8a,0x3c9fcec6d45a8b,0x446af1ab432a8c,0x686992bd813a8d,0x666af19e423a8e,
    0x39a4f77bd5ca8f,0x189107c3e26aa0,0x1ea258c6d41aa1,0x4f66873bd81aa2,0x2ce89f47d51aa3,0x28699316821aa4,
    0x4be65f52dc5aa5,0x15e65bdfdc9aa6,0x19a4fbdad95aa7,0x1ce89ac3d14aa8,0x45668f1ad91aa9,0x1c910ec5e46aaa,
    0x1aa259c7d51aab,0x15a4faffdc5aac,0x1be65af6d59aad,0x2a699337831aae,0x45e65777d95aaf,0x4ae89bcad54ac0,
    0x3f668736d81ac1,0x6ea258cbd41ac2,0x7c91074de24ac3,0x59a4fbd7d95ac4,0x35e65bd2dc9ac5,0x1be65f5fdc5ac6,
    0x6869931e821ac7,0x65e6577ad95ac8,0x7a69933f831ac9,0x4be65afbd59aca,0x35a4faf2dc5acb,0x4aa259cad51acc,
    0x7c910ecbe46acd,0x65668f17d91ace,0x7ce89aced14acf,0x2c68f0b5c13ae0,0x656687a6d89ae1,0x6aa25ccbd45ae2,
    0x7c9fc74ed14ae3,0x2a699396823ae4,0x666af0ad412ae5,0x546af0b9413ae6,0x75a4ff5ad9cae7,0x79a4f776d5cae8,
    0x566af19a423ae9,0x286992b5813aea,0x646af1af432aeb,0x5c9fcecbd45aec,0x6ea255ced15aed,0x2e68f196c23aee,
    0x6f668eafd19aef,0x188fcd43864b00,0x1a9f08c7a41b01,0x6a9f0d49a54b02,0x6e9f054da14b03,0x2a68d136831b04,
    0x1ea94a797c4b05,0x1aa9aa5db84b06,0x1ea9aa79bc4b07,0x1f668b92d98b08,0x15668abad18b09,0x1c9fcbc6d51b0a,
    0x1c910bc5e62b0b,0x4aa2554ad14b0c,0x4ea25d4ed54b0d,0x4ce897ced45b0e,0x2e68f136c31b0f,0x1e9f0547a14b20,
    0x3e9f0cc3a45b21,0x4a9f08cda41b22,0x7c8fc9cd862b23,0x6ea9aa72bc4b24,0x4aa9aa56b84b25,0x6ea94a7e7c4b26,
    0x7a68d13e831b27,0x5e68f13ac31b28,0x2ce897c3d45b29,0x3ea25d43d54b2a,0x1aa25547d14b2b,0x7c910bcbe62b2c,
    0x7c9fcbcbd51b2d,0x35668ab7d18b2e,0x6f668b9fd98b2f,0x2868d0b6813b40,0x6aa9a672b4cb41,0x3ea9a66db48b42,
    0x4aa9467e74cb43,0x2868d1a5832b44,0x6ea9ae5eb8cb45,0x4ea94e5278cb46,0x3aa9ae65bc8b47,0x446af11b421b48,
    0x6be657e6d9cb49,0x59a4feebdc9b4a,0x2a6992a7812b4b,0x65e65eead5cb4c,0x466af13a431b4d,0x55a4f7e2d59b4e,
    0x286993a5832b4f,0x1aa9467974cb60,0x4ea9a666b48b61,0x3aa9a679b4cb62,0x6868d0be813b63,0x6aa9ae6ebc8b64,
    0x3aa94e657c8b65,0x1ea9ae55b8cb66,0x7a68d19d823b67,0x686993ad832b68,0x75a4f7efd59b69,0x766af13e431b6a,
    0x45e65ee7d5cb6b,0x7a6992af812b6c,0x19a4fee6dc9b6d,0x3be657ebd9cb6e,0x646af11f421b6f,0x156687a2d89b80,
    0x5c68f0bac13b81,0x389fc7c6d15b82,0x1aa25cc3d45b83,0x466af0ab412b84,0x6a69939d823b85,0x35a4ff5bd9cb86,
    0x646af0be413b87,0x189fcf43d54b88,0x3ea255c6d15b89,0x4e68f199c23b8a,0x4f668eabd19b8b,0x59a4f777d5cb8c,
    0x766af19d423b8d,0x786992be813b8e,0x546af1a9432b8f,0x1f66873ad81ba0,0x2ae89bc3d54ba1,0x389107c5e26ba2,
    0x3ea258c7d41ba3,0x65e65bd6dc9ba4,0x79a4fbdfd95ba5,0x38699317821ba6,0x3be65f57dc5ba7,0x3aa259c6d51ba8,
    0x38910f43e64ba9,0x15668f1bd91baa,0x2ce89ac7d14bab,0x35e65772d95bac,0x3a699336831bad,0x6be65affd59bae,
    0x75a4fafadc5baf,0x4ea258cad41bc0,0x789107cbe26bc1,0x7ae89bced54bc2,0x6f668737d81bc3,0x6be65f5adc5bc4,
    0x7869931f821bc5,0x39a4fbd2d95bc6,0x45e65bdbdc9bc7,0x55a4faf7dc5bc8,0x3be65af2d59bc9,0x6a69933e831bca,
    0x15e6577fd95bcb,0x4ae8974ad41bcc,0x35668f16d91bcd,0x5c910ecde46bce,0x6aa259cbd51bcf,0x4aa25cced45be0,
    0x789fc7cbd15be1,0x3c68f0b6c13be2,0x356687afd89be3,0x446af0ba413be4,0x15a4ff56d9cbe5,0x3a699395823be6,
    0x766af0af412be7,0x746af1ad432be8,0x386992b6813be9,0x466af199423bea,0x19a4f77ad5cbeb,0x3f668ea6d19bec,
    0x3c68f1a5c32bed,0x4ea255cbd15bee,0x7c9fceced45bef]

theorem row9_19 : row9 packed9 18 1059 matches9_19 = true := by decide +kernel

end Audit43.Binary.Eight.Links
end

-- LinksRows9_5
/-! Explicit witnesses for all nonzero extensions of a pair of equations. -/
noncomputable section
namespace Audit43.Binary.Eight.Links

set_option maxRecDepth 20000
set_option maxHeartbeats 5000000

def matches9_20 : List ℕ :=
  [0x18853118421001,0x1ac73119412002,0x1cc7313b432003,0x1a883119142004,0x18c9b33f372005,0x18ca735c452006,
    0x1eca737e472007,0x1a8bf111842008,0x1e8bf133862009,0x1a8c311584200a,0x1a8c511784200b,0x1a8bf15984200c,
    0x1e8bf17b86200d,0x1a8c315d84200e,0x1a8c515f84200f,0x1a8552ac412020,0x3e8553ae432021,0x1ac75199413022,
    0x3e92d119432023,0x1a93f0a9124024,0x3e93f1ad164025,0x1ad490b9235026,0x2c54f15b721027,0x27106542148028,
    0x3e551134831029,0x2c55311682102a,0x3e55313783102b,0x2710754314802c,0x3e55117c83102d,0x2c55315e82102e,
    0x3e55317f83102f,0x188872a9124040,0x18d3d37c153041,0x2ccb12ea425042,0x2ed4733b253043,0x1c8873ad164044,
    0x1ed3d35f163045,0x28d47318263046,0x2acb13ef475047,0x1a965312184048,0x1e9653771c4049,0x1a96731a18404a,
    0x1e96937b1c404b,0x1a96535318404c,0x1e9653361c404d,0x1a96735b18404e,0x1e96933a1c404f,0x1ac9d2eb325060,
    0x2cd3f3ee156061,0x2ccb30be427062,0x2cd4f339753063,0x1ad3f2e8136064,0x2cc9d3ee375065,0x1acb3199457066,
    0x1ad4f31a763067,0x27112742158068,0x2c56b319621069,0x2c56d31a62106a,0x3e56d37d63106b,0x2711374315806c,
    0x2c56b35f62106d,0x2c56d35c62106e,0x3e56d33b63106f,0x1a8bb0b1826080,0x2ad571a4856081,0x28cc10a4825082,
    0x38959113842083,0x18d610e215a084,0x2ad713e86fa085,0x2cd650fc15f086,0x38973155684087,0x1ecc11a1875088,
    0x1c959131862089,0x1cd570a283608a,0x3e8bb19784608b,0x1ad651d31af08c,0x1c9731716c408d,0x1cd712e265a08e,
    0x2ed611e81fa08f,0x1e8bd0b38260a0,0x3a9591918460a1,0x2ccc50a68250a2,0x1e9511978460a3,0x1ed632f615f0a4,
    0x2a5730a96120a5,0x2cd692ed15a0a6,0x1e96b39b68c0a7,0x1a9510b18260a8,0x2acc51a38750a9,0x1a8bd1958460aa,
    0x3e9590b78260ab,0x1a96b2b764c0ac,0x2ad693e71fa0ad,0x18d633d91af0ae,0x285731ab6320af,0x1a8bb2f98260c0,
    0x2ad573ac8560c1,0x28cc12ac8250c2,0x3895915b8420c3,0x18d612e315a0c4,0x2ad711ee6fa0c5,0x2cd652bd15f0c6,
    0x389731136840c7,0x1ad653921af0c8,0x1c9731376c40c9,0x1cd710e465a0ca,0x2ed613e91fa0cb,0x1ecc13a98750cc,
    0x1c9591798620cd,0x1cd572aa8360ce,0x3e8bb3df8460cf,0x1e8bd2fb8260e0,0x3a9593d98460e1,0x2ccc52ae8250e2,
    0x1e9513df8460e3,0x1ed630b715f0e4,0x2a5732af6120e5,0x2cd690ec15a0e6,0x1e96b1dd68c0e7,0x1a96b0f164c0e8,
    0x2ad691e61fa0e9,0x18d631981af0ea,0x285733ad6320eb,0x1a9512f98260ec,0x2acc53ab8750ed,0x1a8bd3dd8460ee,
    0x3e9592ff8260ef,0x1ccce9e5b31100,0x1cccebeeb31101,0x2ccd98aa721102,0x2ccd9aad721103,0x3c985a39651104,
    0x3c985a7f651105,0x38591318421106,0x3859135c421107,0x1a992a12941108,0x1e992a33951109,0x1a994a1694110a,
    0x1a996a1794110b,0x1e992a7a95110c,0x1a992a5b94110d,0x1a996a5e94110e,0x1a994a5f94110f,0x3e5a117c531120,
    0x3e5a1139531121,0x3e5a731a521122,0x3e5a735f521123,0x3e5bb13d531124,0x3e5bb178531125,0x2c5c537a531126,
    0x2c5c533f531127,0x6e9089ca362128,0x3e5cd134931129,0x2c5cf11692112a,0x3e5cf13793112b,0x3e5cd17d93112c,
    0x6e908bc936212d,0x3e5cf17e93112e,0x2c5cf15f92112f,0x285ef118421140,0x285ef15c421141,0x385f5318421142,
    0x385f535c421143,0x2a5ef139431144,0x2a5ef17d431145,0x3a5f537d431146,0x3a5f5339431147,0x2e64b318521148,
    0x2c64d37d531149,0x4ea2a74961414a,0x4aa2bf4b65414b,0x2c64d33853114c,0x2e64b35d52114d,0x4aa2af4d65414e,
    0x4ea2b74f61414f,0x2e60131a721160,0x2e60135d721161,0x38605318621162,0x3860535e621163,0x3c60137c731164,
    0x3c60133b731165,0x2a605339631166,0x2a60537f631167,0x2e653318721168,0x3c65337e731169,0x6a915bcd36216a,
    0x4ea078cd34116b,0x3c65333973116c,0x2e65335f72116d,0x4ea07ace34116e,0x6a9159ce36216f,0x2862b114821180,
    0x2863b154821181,0x3862d115821182,0x3863d155821183,0x28673114821184,0x2867f154821185,0x38675115821186,
    0x38681155821187,0x2a62d134831188,0x2a63d174831189,0x3a63b17583118a,0x3a62b13583118b,0x2a67513483118c,
    0x2a68117483118d,0x3a67f17583118e,0x3a67313583118f,0x2862f1168211a0,0x2863f1568211a1,0x386311178211a2,
    0x386411578211a3,0x286771168211a4,0x286831568211a5,0x386791178211a6,0x386851578211a7,0x3a6411768311a8,
    0x3a6311368311a9,0x2a62f1378311aa,0x2a63f1778311ab,0x3a6851768311ac,0x3a6791368311ad,0x2a6771378311ae,
    0x2a6831778311af,0x2863b11c8211c0,0x2862b15c8211c1,0x3863d11d8211c2,0x3862d15d8211c3,0x2867f11c8211c4,
    0x2867315c8211c5,0x3868111d8211c6,0x3867515d8211c7,0x2a68113c8311c8,0x2a67517c8311c9,0x3a67317d8311ca,
    0x3a67f13d8311cb,0x2a63d13c8311cc,0x2a62d17c8311cd,0x3a62b17d8311ce,0x3a63b13d8311cf,0x2863f11e8211e0,
    0x2862f15e8211e1,0x3864111f8211e2,0x3863115f8211e3,0x2868311e8211e4,0x2867715e8211e5,0x3868511f8211e6,
    0x3867915f8211e7,0x3a67917e8311e8,0x3a68513e8311e9,0x2a68313f8311ea,0x2a67717f8311eb,0x3a63117e8311ec,
    0x3a64113e8311ed,0x2a63f13f8311ee,0x2a62f17f8311ef,0x18cd4554c12200,0x1a99e8c5a21201,0x18cd5518c12202,
    0x1a99eacfa21203,0x151cca14218204,0x2c6072ab712205,0x151cca56218206,0x2c6070ac712207,0x2c6110a4912208,
    0x2c6270a6912209,0x2e6130a591220a,0x2e6290a791220b,0x2e6132ac91220c,0x2e6292ae91220d,0x2c6112ad91220e,
    0x2c6272af91220f,0x1acda7d4d13220,0x3e9a6cc7a23221,0x1acdb599d13222,0x3e9a7ecda23223,0x2c5f72e9512224,
    0x2e6092ea712225,0x2c5f70ec512226,0x2e6090ed712227,0x4a90a8c8542228,0x2c6330e6912229,0x2e61b0e591222a,
    0x2e6370e791222b,0x2e61b2ec91222c,0x2e6372ee91222d,0x4a90aacd54222e,0x2c6332ef91222f,0x2c5930e8512240,
    0x2c5c70ea512241,0x2c5932ed512242,0x2c5c72ef512243,0x2c5f92b9513244,0x3a60f0f9613245,0x2c5f90fc513246,
    0x3a60f2bf613247,0x270f38c2548248,0x4a9e78c9641249,0x271cfa1632824a,0x2e66f0e791224b,0x271cfa5532824c,
    0x2e66f2ee91224d,0x270f3ac754824e,0x4a9e7acf64124f,0x285970e8412260,0x2c5cb0aa512261,0x285972ec412262,
    0x2c5cb2af512263,0x2c5fd2f9513264,0x3e60d2ba713265,0x2c5fd0bc513266,0x3e60d0fd713267,0x58a28748314268,
    0x78a31f4a754269,0x2e6690a591226a,0x2e67d0a791226b,0x2e6692ac91226c,0x2e67d2ae91226d,0x58a2974b31426e,
    0x78a30f4d75426f,0x18988622814280,0x285d90a4812281,0x2cd926b5d17282,0x2c5dd0b6913283,0x2864f0a8412284,
    0x2865b0a8612285,0x2e6510fd513286,0x3a6632ff613287,0x2c6150b4913288,0x3c63f0f6913289,0x2e6250f591328a,
    0x3e62b0b791328b,0x2e66d2fc91328c,0x3e6752be91328d,0x271c75c764c28e,0x3c6852ff91328f,0x1e98a6339152a0,
    0x2a5dd0a58122a1,0x28d966b4c172a2,0x2e5d70b79132a3,0x2a6510a94122a4,0x2c65d0fc7132a5,0x271d7cc364c2a6,
    0x3c6612ab7122a7,0x2c61f0f49132a8,0x3c6310b69132a9,0x179d0cc362b2aa,0x3e63d0f79132ab,0x2e6672bc9132ac,
    0x3e67f2fe9132ad,0x2c66b2fd9132ae,0x3c6772bf9132af,0x2cd934f8d172c0,0x2c5dd2ff9132c1,0x1898962a8142c2,
    0x285d92ac8122c3,0x2e6512b85132c4,0x3a6630b96132c5,0x2864f2ac4122c6,0x2865b2ae6122c7,0x271c67c164c2c8,
    0x3c6850b69132c9,0x2e66d0b59132ca,0x3e6750f79132cb,0x2e6252bc9132cc,0x3e62b2fe9132cd,0x2c6152fd9132ce,
    0x3c63f2bf9132cf,0x28d974f8c172e0,0x2e5d72fe9132e1,0x1e98b67a9152e2,0x2a5dd2ad8122e3,0x271d6ec564c2e4,
    0x3c6610ac7122e5,0x2a6512ad4122e6,0x2c65d2bb7132e7,0x2c66b0b49132e8,0x3c6770f69132e9,0x2e6670f59132ea,
    0x3e67f0b79132eb,0x179d1ec562b2ec,0x3e63d2be9132ed,0x2c61f2bd9132ee,0x3c6312ff9132ef,0x1ecd4d76c32300,
    0x1e99e9c4a31301,0x1e99ebcea31302,0x1ecd5d3ac32303,0x1d1cca3c298304,0x2e6073a9732305,0x2e6071ae732306,
    0x1d1cca7e298307,0x2e6271a4932308,0x2e6111a6932309,0x2c6131a793230a,0x2c6291a593230b,0x2c6293ac93230c,
    0x2c6133ae93230d,0x2e6113af93230e,0x2e6273ad93230f,0x1a9a65c4a13320,0x2ccdaef7d23321,0x2ccdbcbad23322,
    0x1a9a77cea13323,0x3c6093e8732324,0x3e5f73eb532325,0x3e5f71ee532326,0x3c6091ef732327,0x6e90a9ca562328,
    0x3e6331e4932329,0x3c6371e593232a,0x3c61b1e793232b,0x3c61b3ee93232c,0x3c6373ec93232d,0x3e6333ed93232e,
    0x6e90abcf56232f,0x2e5f939a523340,0x3860f1da623341,0x3860f39c623342,0x2e5f91df523343,0x2e5931ea532344,
    0x2e5c71e8532345,0x2e5c73ed532346,0x2e5933ef532347,0x2c66f3ec932348,0x2f1cfa7d3a8349,0x2f0f3bcf5c834a,
    0x4e9e7bce65134b,0x4e9e79c865134c,0x2f0f39ca5c834d,0x2f1cfa3e3a834e,0x2c66f1e593234f,0x2c60d399723360,
    0x3e5fd3da523361,0x3e5fd19f523362,0x2c60d1de723363,0x3e5cb1a8532364,0x3a5971ea432365,0x3a5973ee432366,
    0x3e5cb3ad532367,0x3c6693ae932368,0x3c67d3ac932369,0x5ca3074971436a,0x7ca29f4f35436b,0x7ca28f4c35436c,
    0x5ca3174e71436d,0x3c67d1a593236e,0x3c6691a793236f,0x2c62b194923380,0x3c6251d6923381,0x3e615197923382,
    0x2e63f1d5923383,0x2e6853dc923384,0x6f1c7ccb68c385,0x3c66d3df923386,0x2c67539d923387,0x1ad92f92d67388,
    0x3e5dd195923389,0x3a5d91a683238a,0x3c988e2685438b,0x3c6511de52338c,0x286633dc62338d,0x3a65b1aa63238e,
    0x3a64f1aa43238f,0x1b9d05c869b3a0,0x3c63d1d49233a1,0x3e6311959233a2,0x2e61f1d79233a3,0x2e66b3de9233a4,
    0x3e67739c9233a5,0x3c67f3dd9233a6,0x2c66739f9233a7,0x2c5d71949233a8,0x2ed96f93c673a9,0x1a98ae169453aa,
    0x285dd1a78323ab,0x3e6613a97323ac,0x2f1d75cf68c3ad,0x286511ab4323ae,0x2e65d1df7233af,0x2e63f39c9233c0,
    0x3e6153de9233c1,0x3c62539f9233c2,0x2c62b3dd9233c3,0x2c6751d49233c4,0x3c66d1969233c5,0x6f1c6ecd68c3c6,
    0x2e6851959233c7,0x3a64f3ae4323c8,0x3a65b3ac6323c9,0x2866319a6233ca,0x3c65139b5233cb,0x3c989e2e8543cc,
    0x3a5d93ae8323cd,0x3e5dd3dc9233ce,0x1ad93ddfd673cf,0x2e61f39e9233e0,0x3e6313dc9233e1,0x3c63d39d9233e2,
    0x1b9d17ce69b3e3,0x2c6671d69233e4,0x3c67f1949233e5,0x3e6771d59233e6,0x2e66b1979233e7,0x2e65d3987233e8,
    0x286513af4323e9,0x2f1d67c968c3ea,0x3e6611ae7323eb,0x285dd3af8323ec,0x1a98be5f9453ed,0x2ed97ddfc673ee,
    0x2c5d73dd9233ef,0x150e2541428800,0x189ee8c2841801,0x155ce8c2418802,0x1f6529c2876803,0x4a9df548a14804,
    0x4ea01d48a54805,0x27237ca562a806,0x1ca9aa31ac4807,0x1a90cac1942808,0x1e9f8bc2a51809,0x1761cab361880a,
    0x1d668b93e9880b,0x1aa8ca1138480c,0x1aa92a1178480d,0x1aa98a11b8480e,0x1ea9ca31bc480f,0x1a9de542a14820,
    0x3ea00d42a54821,0x17236ea362a822,0x7ca9aa7bac4823,0x350e3545428824,0x589eeaca841825,0x355ceac6418826,
    0x6f652bca876827,0x4a90c8c8942828,0x6e9f89c8a51829,0x2761c8f561882a,0x7d6689dde9882b,0x4aa8ca5238482c,
    0x4aa92a5678482d,0x4aa98a5ab8482e,0x6ea9ca7abc482f,0x151ba621248840,0x5c6a1399d23841,0x55264621486842,
    0x446b1118421843,0x2720163456e844,0x446b3118421845,0x7526d62548e846,0x3caa4e21ac8847,0x17609712369848,
    0x446b5118421849,0x3c6ad2e4e1284a,0x446b711842184b,0x2e69b3e4c3284c,0x5c6a91e9d3284d,0x27dd8e9657e84e,
    0x6be81cd3c7e84f,0x1720067156e860,0x646b315c421861,0x5526c62148e862,0x5caa5e2bac8863,0x351bb623248864,
    0x3c6a11d4d23865,0x75265625486866,0x646b115c421867,0x27608751369868,0x646b515c421869,0x5c6ad0eae1286a,
    0x646b715c42186b,0x5e69b1e8c3286c,0x3c6a93e4d3286d,0x17dd9cd357e86e,0x3be80e9fc7e86f,0x150ec721648880,
    0x18a3b8c2c41881,0x27a20ce564d882,0x18e8bbc2d54883,0x27a05664578884,0x2a6a9314921885,0x155db8c2458886,
    0x1ba798b3e69887,0x1a918ec1946888,0x1ea3f9c2c51889,0x3aa8966194288a,0x4f64ad4287388b,0x2a69b33483188c,
    0x286ab33493188d,0x17e3baf367988e,0x1f65d9c28f688f,0x1a9e87c2a158a0,0x38a3fcc2e458a1,0x5526862148b8a2,
    0x2ba4ed5de9c8a3,0x351c54a23488a4,0x446b91184218a5,0x752676254878a6,0x446bb1184218a7,0x1aa335c2a158a8,
    0x3aa0cec2b458a9,0x179d2cd352b8aa,0x3c6af1d4c238ab,0x5e6953a8c328ac,0x446bd1184218ad,0x446bf1184218ae,
    0x4eaa9e2abc88af,0x151c46a13488c0,0x646b915c4218c1,0x552666214878c2,0x646bb15c4218c3,0x4a9e95c8a158c4,
    0x78a3eecce458c5,0x7526962548b8c6,0x7ba4fd13e9c8c7,0x4aa327c8a158c8,0x6aa0dcc9b458c9,0x279d3e9652b8ca,
    0x5c6af398c238cb,0x2e6951a4c328cc,0x646bd15c4218cd,0x646bf15c4218ce,0x3eaa8e21bc88cf,0x17a046615788e0,
    0x7a6a935d9218e1,0x355dbac64588e2,0x4ba79afde698e3,0x350ed7276488e4,0x58a3bacec418e5,0x17a21ee364d8e6,
    0x58e8b9cfd548e7,0x4a919cc89468e8,0x6ea3fbcec518e9,0x6aa886689428ea,0x3f64bd4a8738eb,0x7a69b37c8318ec,
    0x686ab37d9318ed,0x27e3b8b56798ee,0x6f65dbca8f68ef,0x1d0e2d494a8900,0x1c9ee9c3851901,0x156528c4816902,
    0x1f5ce9ca498903,0x4e9dfd4ca54904,0x4aa0154ca14905,0x18a9aa15a84906,0x2f2375af68a907,0x1a9f8ac3a41908,
    0x1e90cbc3962909,0x1d61cb9b69890a,0x17668abbe1890b,0x1ea92a357c490c,0x1ea8ca353c490d,0x1ea98a35bc490e,
    0x1aa9ca15b8490f,0x1aa00546a14920,0x3e9ded46a54921,0x5f2367a968a922,0x58a9aa5fa84923,0x7c9eebcb851924,
    0x7d0e3d4d4a8925,0x6f5cebce498926,0x35652acc816927,0x6e90c9ca962928,0x4a9f88c9a41929,0x276688f5e1892a,
    0x7d61c9dd69892b,0x6ea8ca763c492c,0x6ea92a727c492d,0x4aa9ca5eb8492e,0x6ea98a7ebc492f,0x2f201e1a58e940,
    0x466b3139431941,0x38aa4629a48942,0x7d26de2b46e943,0x1d1bae292c8944,0x5e6a12bad13945,0x466b1139431946,
    0x5d264e274e6947,0x5e6a90ebd12948,0x2c69b2e6c12949,0x29dd87b859e94a,0x65e815fdc9e94b,0x466b513943194c,
    0x1d609f3b3f994d,0x3e6ad3e6e3294e,0x466b713943194f,0x2e6a10f7d13960,0x7d1bbe2b2c8961,0x3d265e234e6962,
    0x766b117d431963,0x766b317d431964,0x5f200e5f58e965,0x1d26ce2f46e966,0x78aa5623a48967,0x4c69b0eac12968,
    0x2e6a92e6d12969,0x45e807b1c9e96a,0x69dd95fd59e96b,0x7d608f783f996c,0x766b517d43196d,0x766b717d43196e,
    0x4e6ad1e8e3296f,0x1564a541843980,0x1ea89e63962981,0x3e9187c7926982,0x3aa3f8c3c41983,0x4565d8c4896984,
    0x69e3bbda6e9985,0x3869b315821986,0x3a6ab315921987,0x4ba205e869d988,0x2ee8bac6d14989,0x3ca3b9c3c5198a,
    0x5d0ecf296c898b,0x4f5db9ca4d898c,0x77a7999aef998d,0x386a933593198e,0x4ba05e6c5f898f,0x1b9d25f859b9a0,
    0x3e6af0f7c139a1,0x3ea0c7c7b159a2,0x1ea33cc7a459a3,0x466bf1394319a4,0x4aaa9622b489a5,0x466bd1394319a6,
    0x5c6952aac129a7,0x27a4e571e5c9a8,0x5d268e2a43b9a9,0x1e9e8ec7a459aa,0x3ca3f5c7e159ab,0x466bb1394319ac,
    0x7d267e224f79ad,0x3d1c5daa3c89ae,0x466b91394319af,0x1aaa8629b489c0,0x766bf17d4319c1,0x3c6950a6c129c2,
    0x766bd17d4319c3,0x4e6af2bbc139c4,0x4b9d37bd59b9c5,0x6ea32ecda459c6,0x4ea0d5ccb159c7,0x3d269e2e43b9c8,
    0x17a4f53fe5c9c9,0x5ca3e7c9e159ca,0x6e9e9ccda459cb,0x1d266e264f79cc,0x766bb17d4319cd,0x766b917d4319ce,
    0x5d1c4fa93c89cf,0x29e3b99c6e99e0,0x6565dacc8969e1,0x6a6ab35c9219e2,0x7869b35d8219e3,0x6ea88e6a9629e4,
    0x3564b5498439e5,0x6aa3facfc419e6,0x4e9195ce9269e7,0x5ee8b8cbd149e8,0x1ba217ee69d9e9,0x3d0edf2f6c89ea,
    0x5ca3bbcfc519eb,0x47a79bd4ef99ec,0x3f5dbbce4d89ed,0x1ba04e695f89ee,0x786a937c9319ef,0x158f0cc243aa00,
    0x189f48c6841a01,0x175ce8c3618a02,0x1d5ce9cb698a03,0x2f21b62c58aa04,0x18a94a19684a05,0x271e9726728a06,
    0x2f1e9f2e7a8a07,0x17612a92718a08,0x1d612bba798a09,0x1a90eac5d42a0a,0x1e9fcbc7f51a0b,0x18a98a59a84a0c,
    0x1ca98a7dac4a0d,0x1aa8ea19384a0e,0x1aa96a19784a0f,0x171e8721728a20,0x5f1e8f297a8a21,0x5f21a62958aa22,
    0x58a94a5f684a23,0x275ceac5618a24,0x7d5cebcd698a25,0x358f1ec643aa26,0x589f4ace841a27,0x4a90e8c8d42a28,
    0x6e9fc9c8f51a29,0x276128d5718a2a,0x7d6129fd798a2b,0x4aa8ea5a384a2c,0x4aa96a5e784a2d,0x58a98a13a84a2e,
    0x7ca98a37ac4a2f,0x1f1d067938ca40,0x446c1118421a41,0x5f26c679586a42,0x67257e6b5f9a43,0x171d0e5534ca44,
    0x466c1139431a45,0x6f257662569a46,0x5726ce5f5e6a47,0x271c8751748a48,0x446c3118421a49,0x19e3959b39ea4a,
    0x446c5118421a4b,0x466c3139431a4c,0x2f1c8f797c8a4d,0x17e39cb537ea4e,0x466c5139431a4f,0x1f256667569a60,
    0x6726de1a5e6a61,0x271d1e1634ca62,0x766c117d431a63,0x2f26d63c586a64,0x57256e6e5f9a65,0x6f1d163a38ca66,
    0x646c115c421a67,0x59e387d839ea68,0x646c515c421a69,0x171c9716748a6a,0x646c315c421a6b,0x27e38ef637ea6c,
    0x766c517d431a6d,0x766c317d431a6e,0x5f1c9f3e7c8a6f,0x159b25c1439a80,0x3ca39cc6b45a81,0x5f21263958ba82,
    0x3a6af0e5812a83,0x2f26766c587a84,0x446c7118421a85,0x6f1d567a38fa86,0x446c9118421a87,0x17212e1253ba88,
    0x286af1e7832a89,0x18a395c3b15a8a,0x799b2cc84a9a8b,0x271d5e5537fa8c,0x566c9139431a8d,0x566c7139431a8e,
    0x67267e6b5f7a8f,0x1b8f47c859faa0,0x1ca3d8c6d41aa1,0x5f268639583aa2,0x2b9fad6d79caa3,0x2f22566c58faa4,
    0x2a6a5316921aa5,0x17a2f8d5769aa6,0x1bdd9bbd6e9aa7,0x279fa56175caa8,0x57268e1a5b3aa9,0x178f4ec756faaa,
    0x18a3d9c7d51aab,0x15dd9a94679aac,0x1ba2f9fc7f9aad,0x27225e6357faae,0x286a5337931aaf,0x27a2fa92769ac0,
    0x4bdd99fb6e9ac1,0x5f22466958fac2,0x7a6a535f921ac3,0x2f26967c583ac4,0x7b9fbd6a79cac5,0x4b8f55cd59fac6,
    0x7ca3dacbd41ac7,0x278f5cc256fac8,0x58a3dbcad51ac9,0x179fb56675caca,0x67269e5f5b3acb,0x17224e6657facc,
    0x686a537e931acd,0x35dd98d2679ace,0x4ba2fbbb7f9acf,0x1f1d463938fae0,0x646c915c421ae1,0x5f266669587ae2,
    0x646c715c421ae3,0x2f21367c58bae4,0x6a6af2ed812ae5,0x359b37c5439ae6,0x5ca38ecdb45ae7,0x58a387c8b15ae8,
    0x399b3ecc4a9ae9,0x27213e5753baea,0x686af3ef832aeb,0x666c717d431aec,0x57266e6e5f7aed,0x171d4e1637faee,
    0x666c917d431aef,0x1a9048c7942b00,0x1e9f49c6a51b01,0x176528c5a16b02,0x1d6529c3a76b03,0x2c68d157c21b04,
    0x7527b5acd8ab05,0x6aa05d49a54b06,0x6ea0554da14b07,0x4aa20548f14b08,0x4ea20d4cf54b09,0x1a9faac7e41b0a,
    0x1e910bc5f62b0b,0x1ca9ca79ac4b0c,0x18a9ca5da84b0d,0x18a96a5d684b0e,0x2c691117c21b0f,0x1ea04547a14b20,
    0x3aa04d43a54b21,0x5527a7a1d8ab22,0x4c68d11bc21b23,0x7d652bc9a76b24,0x27652acfa16b25,0x6e9f4bcca51b26,
    0x4a904ace942b27,0x6e9109caf62b28,0x4a9fa8c9e41b29,0x3ea21d43f54b2a,0x1aa21547f14b2b,0x4c69115bc21b2c,
    0x58a96a1b684b2d,0x58a9ca17a84b2e,0x7ca9ca33ac4b2f,0x2a6930a7812b40,0x6eaa5e1eb8cb41,0x3eaa666db48b42,
    0x446cb118421b43,0x286931a5832b44,0x6aaa5632b4cb45,0x466cb139431b46,0x3aaa6e65bc8b47,0x4c6a50ead12b48,
    0x4d65d74da69b49,0x55a78731d96b4a,0x2e69d2e7c12b4b,0x4765df44af9b4c,0x4e6a51e8d32b4d,0x59a78f17df6b4e,
    0x2c69d3e5c32b4f,0x6aaa7e6ebc8b60,0x766cb17d431b61,0x3aaa4679b4cb62,0x686933ad832b63,0x646cb15c421b64,
    0x4eaa7666b48b65,0x1eaa4e55b8cb66,0x7a6932af812b67,0x5e69d0ebc12b68,0x75a7977cd96b69,0x2d65c747a69b6a,
    0x2c6a52e7d12b6b,0x4c69d1e9c32b6c,0x19a79f5adf6b6d,0x3e6a53e5d32b6e,0x7765cf4eaf9b6f,0x1724a5f1f46b80,
    0x4e699199c23b81,0x3aa0e7c6e15b82,0x1aa3dcc3f45b83,0x446cd118421b84,0x4e6972abc12b85,0x446cf118421b86,
    0x7caa9667a48b87,0x1ea0eec3e45b88,0x3ea3d5c6f15b89,0x5c6990bac13b8a,0x5f24acd7f26b8b,0x566cf139431b8c,
    0x58aa9e6fac8b8d,0x5c6973a9c32b8e,0x566cd139431b8f,0x1be545e6d72ba0,0x3ca8ba73a64ba1,0x3c91c747e24ba2,
    0x3ea418c7d41ba3,0x67e81bb4fe9ba4,0x7ba5f8c9ac7ba5,0x3869d317821ba6,0x3a6a7317921ba7,0x3aa419c6d51ba8,
    0x3891cf43e64ba9,0x15e54ce4d52baa,0x38a8ba57a24bab,0x386a7336931bac,0x3a69d336831bad,0x69e81a9df79bae,
    0x77a5f9ceab7baf,0x6a6a735e921bc0,0x7869d35f821bc1,0x2ba5fac3ac7bc2,0x57e819fbfe9bc3,0x4ea41acad41bc4,
    0x5c91d749e24bc5,0x5ca8ba39a64bc6,0x4be557ebd72bc7,0x78a8ba1da24bc8,0x35e55ee9d52bc9,0x7891df4de64bca,
    0x6aa41bcbd51bcb,0x47a5fbc4ab7bcc,0x29e818d2f79bcd,0x6a69d37e831bce,0x786a737f931bcf,0x1caa866da48be0,
    0x646cf15c421be1,0x3e6970a7c12be2,0x646cd15c421be3,0x4aa3ceccf45be4,0x6aa0f5c8e15be5,0x3e6993d5c23be6,
    0x2724b7bef46be7,0x2f24be98f26be8,0x3c6992f6c13be9,0x4ea3c7c9f15bea,0x6ea0fccde45beb,0x666cd17d431bec,
    0x3c6971a5c32bed,0x18aa8e65ac8bee,0x666cf17d431bef]

theorem row9_20 : row9 packed9 18 1064 matches9_20 = true := by decide +kernel

def matches9_21 : List ℕ :=
  [0x188dd118421001,0x150dd314812002,0x198dd339e23003,0x1acfd119142004,0x1ccfd95c746005,0x1acfcb3d326006,
    0x1acfd17b742007,0x174fd311924008,0x174fd375f24009,0x178fcb57c6400a,0x178fda37c4200b,0x1b8fd91982400c,
    0x1b8fd33bc4600d,0x1b8fca7bc6200e,0x1b8fca5fa6200f,0x1cce90aa251010,0x1cce93ab651011,0x1ada9358721012,
    0x1ada9339421013,0x1cdeb118251014,0x775eab56f45015,0x1cdeb179651016,0x7d5eb93cb15017,0x7d4e98aa815018,
    0x4b9a9a78f12019,0x7d4e99ae91501a,0x4b9a9a5be1201b,0x478e88c2a5401c,0x479a8a37f3201d,0x479a8a74d3201e,
    0x774e8ae6d4501f,0x178e90e2a15020,0x175a9157812021,0x178e93e7e15022,0x175a9135b12023,0x4d4e88ca841024,
    0x4d4e8bcbd41025,0x7b9a8b59d31026,0x7b9a8b38f31027,0x179eb312815028,0x175eb137b14029,0x7adeb95f65402a,
    0x4d5eaa79f4102b,0x7ace98a825402c,0x4cda9a3d42302d,0x4cda9a7f72302e,0x7ace9aad65402f,0x1d4e90ea854030,
    0x1b9a9179d23031,0x1b9a9158f23032,0x1d4e91ebd54033,0x474e98c2851034,0x474e99c6d51035,0x779a9977f21036,
    0x779a9954d21037,0x7cce88ea214038,0x4ada8a79413039,0x7cce8aeb61403a,0x4ada8a3871303b,0x7cdeab1821403c,
    0x1b9eb17f94503d,0x1d5eb339f5403e,0x7cdeab5961403f,0x188f6628142040,0x189cb0a8241041,0x2ee30d4e452042,
    0x28e31f4a472043,0x1cd1d39e172044,0x18e0d1df361045,0x1567d1ed218046,0x1f67d3af298047,0x2769862481b048,
    0x7add8f2b765049,0x7ce3b77a73604a,0x1eabf0e92c404b,0x2d69866c8ab04c,0x7cdd9d6c73504d,0x1aabf0ab28404e,
    0x7ae3b53d75604f,0x188f762c342050,0x189cb2ac341051,0x2ee31d4b652052,0x28e30f4d672053,0x18e0d399261054,
    0x1cd1d1d9372055,0x1f67d1a6a98056,0x1567d3eca18057,0x7ce3a739136058,0x1eabf2e56c4059,0x2769962531b05a,
    0x7add9f2d26505b,0x7ae3a57815605c,0x1aabf2a368405d,0x7cdd8d6f23505e,0x2d6996663ab05f,0x1ad1d0b8452060,
    0x1ee0d2fa471061,0x1567d0e4318062,0x1f67d2aeb98063,0x2ee30549152064,0x28e3174f372065,0x1c8f6e6d762066,
    0x1c9cb1ee751067,0x7ae3bd1e256068,0x1aabf1a7a84069,0x7cdd956a43506a,0x2d698e6d2ab06b,0x7add872816506c,
    0x27698e2e91b06d,0x1eabf1e1ec406e,0x7ce3bf5f43606f,0x1cd1d0fc472070,0x18e0d2be461071,0x1567d2e5b18072,
    0x1f67d0a7398073,0x28e30748172074,0x2ee3154c352075,0x189cb3a9741076,0x188f7e2a742077,0x7cdd8569135078,
    0x2d699e679ab079,0x7ae3ad5b45607a,0x1aabf3afe8407b,0x7ce3af1c23607c,0x1eabf3edac407d,0x27699e2f21b07e,
    0x7add972e46507f,0x150f6661824080,0x27e31f44e25081,0x151cb0e2814082,0x27230d44a27083,0x2ae986684b1084,
    0x77a3b537a63085,0x775d9d67b56086,0x15ebf0a294c087,0x1791d191e27088,0x1aa7d3a2d81089,0x1720d3d3f1608a,
    0x1be7d1e2f8908b,0x2ba98628cba08c,0x156bf0e2b4808d,0x779d8f27c5308e,0x7763b777d6508f,0x1791d2f6b27090,
    0x1aa7d0a3481091,0x1720d0b5816092,0x1be7d2ebe89093,0x7763af12e65094,0x779d9724a53095,0x156bf3ea748096,
    0x2ba99e22dba097,0x27e30741925098,0x150f7e65e24099,0x27231543f2709a,0x151cb3e6d1409b,0x775d856185609c,
    0x15ebf3ae14c09d,0x2ae99e69eb109e,0x77a3ad54f6309f,0x150f7663c240a0,0x27e30f46b250a1,0x151cb2e3c140a2,
    0x27231d46d270a3,0x77a3a5719630a4,0x2ae996635b10a5,0x15ebf2a654c0a6,0x775d8d62d560a7,0x1720d1929160a8,
    0x1be7d3ea6890a9,0x1791d3d39270aa,0x1aa7d1aac810ab,0x7763a7318650ac,0x779d9f22f530ad,0x156bf2e63480ae,
    0x2ba996236ba0af,0x1751d2b6d250b0,0x1aa7d2ab5810b1,0x17e0d0f5d170b2,0x1be7d0e37890b3,0x779d87219530b4,
    0x7763bf54b650b5,0x2ba98e297ba0b6,0x156bf1eef480b7,0x272305418270b8,0x159cb1a6b150b9,0x27e31743c250ba,
    0x158f6e25b260bb,0x77a3bd12c630bc,0x2ae98e62fb10bd,0x15ebf1aad4c0be,0x775d9564e560bf,0x198f66689460c0,
    0x29e30d4ae750c1,0x2f231f4ea570c2,0x199cb0e8a450c3,0x2ce9862c4a10c4,0x7ba3b77da530c5,0x1bebf0eb98c0c6,
    0x7d5d8f2cb360c7,0x27a98664c1a0c8,0x1f6bf0a9bc80c9,0x7d63b53ad350ca,0x7b9d9d6bc630cb,0x1d51d19ef750cc,
    0x1ea7d1efd910cd,0x15e7d3adf190ce,0x19e0d3dfc670cf,0x1d51d0bc8750d0,0x1ea7d0e74910d1,0x15e7d2a5e190d2,
    0x19e0d2fea670d3,0x7d63bd1ce350d4,0x7b9d956ea630d5,0x27a98e6fd1a0d6,0x1f6bf1ad7c80d7,0x7d5d87298360d8,
    0x1bebf1ef18c0d9,0x7ba3bf5bf530da,0x2ce98e27ea10db,0x29e305489750dc,0x198f6e6ad460dd,0x199cb1e9e450de,
    0x2f23174cf570df,0x1b91d0f8c570e0,0x1ea7d2ee5910e1,0x15e7d0a47190e2,0x1f20d2bae760e3,0x7b9d85689630e4,
    0x7d63ad5fb350e5,0x1f6bf3a1fc80e6,0x27a99e6e71a0e7,0x7ba3af1ec530e8,0x2ce99e2dfa10e9,0x7d5d972ae360ea,
    0x1bebf3e7d8c0eb,0x2f2307498570ec,0x1d1cb3ae9540ed,0x1d0f7e2da640ee,0x29e3154fc750ef,0x198f766cf460f0,
    0x29e31d4db750f1,0x2f230f4bd570f2,0x199cb2ecf450f3,0x7ba3a7389530f4,0x2ce996265a10f5,0x7d5d9f2fd360f6,
    0x1bebf2e358c0f7,0x7d63a5798350f8,0x7b9d8d6df630f9,0x27a9966561a0fa,0x1f6bf2a53c80fb,0x19e0d199b670fc,
    0x15e7d1ac6190fd,0x1ea7d3e6c910fe,0x1d51d3d9a750ff,0x188f6568126400,0x28e3162a425401,0x189ca8e8215402,
    0x2ee31f2e427403,0x1cd1ca9e125404,0x1f67caef281405,0x18e0cbbf317406,0x1567cbcd289407,0x276985648ba408,
    0x1eabe8c9248409,0x7add9e6b75340a,0x7ce3ae5a76540b,0x2d69854c8b140c,0x7ae3af7d76340d,0x7cdd974c75640e,
    0x1aabe8eb24c40f,0x1add8668153410,0x2ce3b63f465411,0x47699d6e9ba412,0x4eabebc1e48413,0x1ae3b71e263414,
    0x1d699d4d2b1415,0x6aabebe7a4c416,0x2cdd8f4a456417,0x6ee30729127418,0x789cabed615419,0x58e30e2f32541a,
    0x788f7d6e52641b,0x4cd1c9fb62541c,0x3f67c9eeb8141d,0x68e0c8d851741e,0x6567c8c438941f,0x18e30628125420,
    0x388f756a726421,0x1ee30f2c327422,0x389caae9715423,0x2cd1c8dc425424,0x4f67c8e7381425,0x28e0c9fe417426,
    0x4567c9c5b89427,0x4ce3be1c265428,0x4add8e6e453429,0x3eabeacda4842a,0x7769956f2ba42b,0x4cdd874915642c,
    0x3aabeaefe4c42d,0x7d6995479b142e,0x4ae3bf3b46342f,0x1ce3a679165430,0x2add966d253431,0x6eabe9c5648432,
    0x17698d653ba433,0x2ae3a758163434,0x4d698d463b1435,0x4aabe9e364c436,0x1cdd9f4f256437,0x588f6d6c326438,
    0x68e31e2d625439,0x589ca9ec31543a,0x5ee3172b62743b,0x58e0ca9921743c,0x3567cacca8943d,0x7cd1cbb932543e,
    0x6f67cbe6a8143f,0x1c8f6729146440,0x2ee3166e475441,0x28e30d6a457442,0x1c9cb8aa245443,0x1ad1da9f175444,
    0x1567daad291445,0x1f67d9cf219446,0x1ee0d9fc367447,0x276987448a1448,0x7ce3bd3a753449,0x1eabf8a928c44a,
    0x7add954b73644b,0x2d69872c81a44c,0x1aabf8cb2c844d,0x7ae3be5d73544e,0x7cdd8e2c76344f,0x1cdd8629163450,
    0x2ae3b67b435451,0x4aabf9cfec8452,0x4d698f2791a453,0x1ce3b51c253454,0x17698f4f2a1455,0x2add9d4e436456,
    0x6eabf9ada8c457,0x7cd1d8bc457458,0x3567dba5b91459,0x6f67d8c731945a,0x58e0dbde47645b,0x68e3056815745c,
    0x589cb9c975445d,0x588f6f4a76445e,0x5ee31e6c37545f,0x1ae3a638135460,0x2cdd962f263461,0x1d699f2631a462,
    0x6aabfbc36c8463,0x2ce3a559153464,0x47699f453a1465,0x1add8d4d236466,0x4eabfba568c467,0x5ee0da9b267468,
    0x3f67dac6a19469,0x6567d9aca9146a,0x7ad1d9fa37546b,0x5c8f7f2f34646c,0x6ee30e6b67546d,0x58e3156d65746e,
    0x5c9cbbaf34546f,0x1ee30669175470,0x3c8f772d746471,0x3c9cbaae745472,0x18e31d6f357473,0x2ad1d8d8475474,
    0x4567d8a4391475,0x4f67dbceb19476,0x2ee0dbba467477,0x4add8548136478,0x3eabfaa1e8c479,0x4ce3ad7f45347a,
    0x7769974e9a147b,0x4ae3ae1e23547c,0x4cdd9e2a46347d,0x7d69972d21a47e,0x3aabfac7ac847f,0x18a42622184480,
    0x75a4356dbc8481,0x78a43e26d84482,0x59a42f2e748483,0x28e906a84a5484,0x58e91dadba5485,0x446d1118421486,
    0x746d1179721487,0x272905c48af488,0x42ed0b14c32489,0x72ed0b57e3248a,0x57e917eb6fa48b,0x29e907a8c5a48c,
    0x44ed1918c1248d,0x69e90ea795a48e,0x64ed193bd1248f,0x1ea606771d4490,0x3ea6163a5d4491,0x4aa60e1b894492,
    0x4ea61e138d4493,0x2ae9e6b94e5494,0x446d3118421495,0x64ed3918c12496,0x52ed2b57e32497,0x6f66075764d498,
    0x1f660f7e24d499,0x6be61f5fa4949a,0x3be61772e4949b,0x45e605717d949c,0x15661d3c29d49d,0x35661518b9d49e,
    0x45660d75f9d49f,0x18e826a81a44a0,0x28e834a25a44a1,0x446d51184214a2,0x546d515a5214a3,0x17e837ef3ea4a4,
    0x42ed4b57e324a5,0x52ed4b76d324a6,0x27e83eebdea4a7,0x7ceb25ec47d4a8,0x2ceb3ee1e7d4a9,0x1bab2faf1da4aa,
    0x776b35cefa74ab,0x5f282ec3c4e4ac,0x76ad5a5db134ad,0x6f2835cd64e4ae,0x66ad5a3e9134af,0x1ee826e91e44b0,
    0x2ee834e75e44b1,0x566d535f5314b2,0x466d531c4314b3,0x69e827a894a4b4,0x74ed5918c124b5,0x29e82ea6d4a4b6,
    0x54ed593bd124b7,0x272825c18ae4b8,0x72ad4a56b234b9,0x52ad4a148234ba,0x672837cb6ae4bb,0x2d6b25cc8d74bc,
    0x4d6b2cc65d74bd,0x7d6b37c1fd74be,0x17ab3dee17a4bf,0x1ce446b31b44c0,0x2ae594b95f44c1,0x446d71184214c2,
    0x44ed6a18c314c3,0x28e926b84e54c4,0x446d91184214c5,0x4ce75d9daf44c6,0x4ae74f97ab44c7,0x27e927d4ce54c8,
    0x42ed9a14c214c9,0x47674e9a7f44ca,0x47a7559adb44cb,0x29e925d8cb54cc,0x44ed8a18c314cd,0x4ba75797df44ce,
    0x4d675e9d7b44cf,0x4ba59e928b44d0,0x4d64579c6f44d1,0x74ed6a5bd314d2,0x546d715a5214d3,0x18e934f61e54d4,
    0x546d915a5214d5,0x7ce74fd2ef44d6,0x7ae75ddceb44d7,0x27a747d19b44d8,0x17675cd53f44d9,0x72ed9a56d214da,
    0x57e9359a9e54db,0x2ba745d89f44dc,0x1d674cd63b44dd,0x59e937939b54de,0x74ed8a5bd314df,0x1ae746b81b44e0,
    0x2ce754b65f44e1,0x766d933e7314e2,0x5ee92fd2fb54e3,0x17a595fe3f44e4,0x27644efe9b44e5,0x64ed6a3af314e6,
    0x52ed7a37e214e7,0x69e92cf67b54e8,0x64ed8a3af314e9,0x1ba75ebc2f44ea,0x2d6757b2cb44eb,0x776747b18f44ec,
    0x77a75cb56b44ed,0x17e92eff2e54ee,0x52ed9a37e214ef,0x1ce746f91f44f0,0x2ae754f35b44f1,0x58e93dddfe54f2,
    0x746d91797214f3,0x4ae58fddef44f4,0x4ce45dd7eb44f5,0x54ed6a79e314f6,0x746d71797214f7,0x7d6745f98b44f8,
    0x7ba74cf36f44f9,0x54ed8a79e314fa,0x19e93ebd2b54fb,0x67e93cb17e54fc,0x62ed9a75f214fd,0x276755fecf44fe,
    0x17a74efe2b44ff,0x150f6541846800,0x27231f24a75801,0x27e31624e57802,0x151ca8c2845803,0x2ae9854841a804,
    0x15ebe8e29c8805,0x77a3af77a35806,0x775d9747b63807,0x1791cb91e75808,0x1be7cbc2f91809,0x1aa7cae2d1980a,
    0x1720cab3f6780b,0x2ba98568ca180c,0x7763ae57d5380d,0x156be8c2b8c80e,0x779d9e67c3680f,0x1763a671853810,
    0x1ba98d636a1811,0x279d9662f36812,0x656be9c638c813,0x57e0ca92b76814,0x6aa7cbeac19815,0x3be7caca691816,
    0x7751cbb3a57817,0x27a3a751935818,0x175d9f42d63819,0x4ae98d4351a81a,0x45ebe9e65c881b,0x558f6d63f6481c,
    0x57231726d7581d,0x67e31e26b5781e,0x559ca9e3f5481f,0x179d8661936820,0x456bebcef8c821,0x2763b634b53822,
    0x4ba99d697a1823,0x4751c9f6d57824,0x6be7c8c3791825,0x3aa7c9eb519826,0x67e0c8d5d76827,0x17a3b712c35828,
    0x275d8f44e63829,0x1ae99d42f1a82a,0x65ebebeadc882b,0x6723072187582c,0x758f7d65b6482d,0x759cabe6b5482e,
    0x57e30e23c5782f,0x17e30621957830,0x359caae7e54831,0x358f7567d64832,0x17230f23f75833,0x475d8741863834,
    0x47a3bf34f35835,0x35ebeaee1c8836,0x7ae99549e1a837,0x2751c8d4857838,0x4be7c9cbe91839,0x4aa7c8e341983a,
    0x27e0c9f4a7683b,0x4763be12e5383c,0x7ba99562da183d,0x479d8e64a3683e,0x356beaca78c83f,0x17a446f134b840,
    0x42ad7314812841,0x276594f594f842,0x446d6b18413843,0x28e925f845b844,0x4ae75e97a4f845,0x446d8b18413846,
    0x4ce7579da4b847,0x272926f485e848,0x47a74f9ad4f849,0x42ad931481284a,0x47675d9a74b84b,0x29e927b8c5e84c,
    0x4d67559d74f84d,0x44ed9918c1284e,0x4ba74e97d4b84f,0x176746f184b850,0x62ad9376b12851,0x27a754f564f852,
    0x67293d9a35e853,0x6f293cb765b854,0x1d674ef2c4f855,0x66ad9a7fa13856,0x2ba755fc24b857,0x77658f9a24f858,
    0x546d6b7b613859,0x77a45d9ac4b85a,0x62ad7376b1285b,0x7ae745f814f85c,0x18e93e93a5b85d,0x7ce74cf654b85e,
    0x546d8b7b61385f,0x4d658e9824b860,0x76ad7a5db13861,0x4ba45596c4f862,0x64ed7959e12863,0x2ce745d914b864,
    0x646d8b59713865,0x1ae74cd354f866,0x68e937bdf5b867,0x172934b165e868,0x77a75dde24f869,0x52ad9355a1286a,
    0x77674fdec4b86b,0x2d6747d984f86c,0x5f29359935b86d,0x1ba75cd364b86e,0x76ad9a5db1386f,0x17a746b194f870,
    0x67e92f9a95b871,0x276754b534b872,0x62ed9136d13873,0x7ba747b894b874,0x54ed993bd12875,0x7d675cb634f876,
    0x19e92e9395e877,0x77a59d9a84b878,0x62ed7136d13879,0x77644f9a64f87a,0x54ed793bd1287b,0x58e92cd615b87c,
    0x2ae757bce4f87d,0x746d8b3a51387e,0x1ce75eb2e4b87f,0x158f6741942880,0x159cb8c2a41881,0x27231664a52882,
    0x27e30d64e72883,0x2ae987284ab884,0x775d8e27b35885,0x15ebf8c2984886,0x77a3be57a56887,0x1751d991f72888,
    0x17e0daf3c61889,0x1be7daa2f1888a,0x1aa7d9c2d9888b,0x2ba98748c1b88c,0x779d9547c6588d,0x7763bd37d3688e,
    0x156bf8a2bc488f,0x17230661852890,0x17e31d63c72891,0x358f7745b42892,0x359cbac6b41893,0x47a3ae12c56894,
    0x35ebfacad84895,0x475d9e24e35896,0x7ae99722fab897,0x2751dbd6d72898,0x27e0d8b5d61899,0x4be7d8a371889a,
    0x4aa7dbcb59889b,0x479d854196589c,0x7ba9974971b89d,0x356bfaaefc489e,0x4763ad74b3689f,0x175d86218358a0,
    0x4ae98f29eab8a1,0x27a3b674f568a2,0x45ebf9ce1848a3,0x67e305619728a4,0x57231e63f528a5,0x559cb9c7e418a6,
    0x558f6f47d428a7,0x1763b512e368a8,0x656bf9aa7c48a9,0x1ba98f42d1b8aa,0x279d9d44a658ab,0x7751d8b48728ac,
    0x57e0dbd4a618ad,0x3be7dbabe188ae,0x6aa7d8c34988af,0x17a3a6319568b0,0x65ebfbc65848b1,0x275d9622d358b2,
    0x1ae99f235ab8b3,0x758f7f43f428b4,0x759cbbc3f418b5,0x67230e66d528b6,0x57e31566b728b7,0x2763a5518368b8,
    0x456bfba63c48b9,0x4ba99f4361b8ba,0x179d8d42f658bb,0x67e0d992b618bc,0x4751daf3a728bd,0x3aa7dacac988be,
    0x6be7d9aa6188bf,0x152426612488c0,0x55a42e2974c8c1,0x7ca4372bd8c8c2,0x79a43d46bc48c3,0x2ee907ac4af8c4,
    0x766d195e7238c5,0x466d191c4238c6,0x5ee915a6baf8c7,0x272906e485a8c8,0x42ad13148128c9,0x67291dee75a8ca,
    0x62ad1376b128cb,0x29e905c8cf58cc,0x59e91ecd6f58cd,0x74ed0a79e318ce,0x44ed0a18c318cf,0x172826e184a8d0,
    0x42ad53148128d1,0x57283deb64a8d2,0x62ad5376b128d3,0x77ab27a4cd78d4,0x1d6b3de1fad8d5,0x27ab2eae1d78d6,
    0x7aeb37cfe7a8d7,0x1ee835a3fae8d8,0x666d597f5238d9,0x466d595e7238da,0x5ee83ca75ae8db,0x59e83ecc3e48dc,
    0x69e837c6de48dd,0x74ed4a5bd318de,0x64ed4a79e318df,0x15e6063174d8e0,0x65e61e5ce4d8e1,0x35e61675a4d8e2,
    0x65660e5c2498e3,0x4f6605776948e4,0x6f660d5af948e5,0x1f661d13b948e6,0x3f66153e2948e7,0x2769e6f495e8e8,
    0x44ed2a79e318e9,0x42ad33148128ea,0x566d395e7238eb,0x6aa607561d98ec,0x3aa6171b8d98ed,0x1ea60f1389d8ee,
    0x4aa61f3f5d98ef,0x67e83daf34e8f0,0x62ed5136d138f1,0x57e82fabd4e8f2,0x72ed5177e138f3,0x58e82eccfea8f4,
    0x646d5a397328f5,0x446d5a7a5328f6,0x18e83cc25ea8f7,0x6f2825e98a48f8,0x2f283eed6a48f9,0x76ad4b1c8218fa,
    0x56ad4b7db218fb,0x4ceb26ac4a78fc,0x476b37e92da8fd,0x7ceb3dab9a78fe,0x176b2ce35da8ff,0x198f6548962c00,
    0x199ca8c8a51c01,0x29e31f2ae52c02,0x2f23162ea72c03,0x2ce9856c41bc04,0x7d5d9e6cb65c05,0x7ba3ae5da36c06,
    0x1bebe8cb9c4c07,0x27a98544cabc08,0x7b9d974bc35c09,0x1f6be8e9b84c0a,0x7d63af7ad56c0b,0x1d51cb9ef52c0c,
    0x19e0cabfc71c0d,0x1ea7cbcfd18c0e,0x15e7caedf98c0f,0x1f230629872c10,0x19e30f2fc52c11,0x399caacdb51c12,
    0x398f754eb62c13,0x4ba3be1ec36c14,0x3bebeac7dc4c15,0x7ce9956df1bc16,0x4d5d8e6ae65c17,0x4b9d8748935c18,
    0x77a9954e7abc19,0x4d63bf3fb56c1a,0x3f6beae1f84c1b,0x2d51c9dbd52c1c,0x29e0c8f8d71c1d,0x4ea7c9ce518c1e,
    0x45e7c8e4798c1f,0x1ba3a678936c20,0x6bebe9c35c4c21,0x1ce98d6651bc22,0x2d5d966fd65c23,0x798f6d4cf62c24,
    0x799ca9ccf51c25,0x59e3172db52c26,0x6f231e2bd72c27,0x69e0cb99b71c28,0x4d51cab9a52c29,0x65e7cbec698c2a,
    0x3ea7cac6c18c2b,0x2d63a759856c2c,0x4f6be9e5384c2d,0x1b9d9f4df35c2e,0x47a98d456abc2f,0x1d5d8669865c30,
    0x4ce99d67e1bc31,0x4bebebcf1c4c32,0x2ba3b63bf36c33,0x69e30728952c34,0x5f230e2cf72c35,0x598f7d4ad62c36,
    0x599cabc9e51c37,0x7d51c8fc852c38,0x59e0c9dea71c39,0x6ea7c8c7418c3a,0x35e7c9e5e98c3b,0x1d63b71ce56c3c,
    0x6f6bebed784c3d,0x2b9d8f4ea35c3e,0x17a99d4fdabc3f,0x18a4256214cc40,0x7d243e2b6c8c41,0x79a42e66b8cc42,
    0x78a43566d4cc43,0x28e905e845fc44,0x746d0b59713c45,0x58e917edb5fc46,0x446d0b18413c47,0x27e907c4ca5c48,
    0x57e90ecb6a5c49,0x42ed1a14c21c4a,0x72ed1a37e21c4b,0x29e906e8cafc4c,0x74ed1339e23c4d,0x44ed1318c23c4e,
    0x59e90fed6afc4f,0x6f283da3ceac50,0x76ad517e932c51,0x56ad515fa32c52,0x2f2834a72eac53,0x2ceb27cc4dac54,
    0x176b2faef7dc55,0x7ceb35c1edac56,0x2bab3eef1a7c57,0x57e82ecf3a4c58,0x17e83cc57a4c59,0x62ed5a37e21c5a,
    0x42ed5a75f21c5b,0x68e825e814ec5c,0x646d4b3a513c5d,0x58e82ce254ec5e,0x746d4b18413c5f,0x69e82fec3aec60,
    0x54ed535af23c61,0x74ed5339e23c62,0x29e834e27aec63,0x5ee83ec3f4ac64,0x666d4a7e712c65,0x1ee82cc754ac66,
    0x466d4a3f512c67,0x7d6b27ac87ac68,0x4d6b35ab27ac69,0x1d6b3ca657ac6a,0x2d6b2ea1f7ac6b,0x672827a18e4c6c,
    0x57283ca52e4c6d,0x62ad5975a31c6e,0x72ad5914831c6f,0x1f6606376d9c70,0x4f660e13bd9c71,0x4be61e1b39dc72,
    0x3f66167afd9c73,0x456607316d4c74,0x65661f55fd4c75,0x3566177c2d4c76,0x15660f18bd4c77,0x6ea60557149c78,
    0x3ea61513849c79,0x4ea60d7a549c7a,0x1ea61d3ec49c7b,0x4ba9efdc3ebc7c,0x42ed3a37e21c7d,0x646d2b18413c7e,
    0x74ed3339e23c7f,0x17a445d13bfc80,0x42ed6b14c32c81,0x42ad6a14823c82,0x27658cd59fbc83,0x2ee927bc4ebc84,
    0x4ce74e9dabfc85,0x4ae75597afbc86,0x466d991c423c87,0x272925d48ebc88,0x4767579a7bfc89,0x47a75e9adfbc8a,
    0x42ad8a14823c8b,0x29e926f8cebc8c,0x4ba75d97dbfc8d,0x4d674f9d7fbc8e,0x44ed9318c23c8f,0x1d6746b98fbc90,
    0x74ed9339e23c91,0x59e92fdd2ebc92,0x2ba754b36bfc93,0x57e92cd17bec94,0x17675ebecbfc95,0x27a757be2fbc96,
    0x72ed8b35f32c97,0x7ce747b91bfc98,0x18e92efdfbec99,0x546d9a39732c9a,0x7ae75cb35fbc9b,0x4ba59ddd3fbc9c,
    0x74ed7339e23c9d,0x546d7a39732c9e,0x4d644fd79bfc9f,0x1ba746f89bfca0,0x5f293dd2dbeca1,0x76ad917e932ca2,
    0x2d6754f63fbca3,0x77a745f19fbca4,0x52ed8b76d32ca5,0x17e93e9a9beca6,0x77674cf53bfca7,0x5ee93cd71ebca8,
    0x2ce755f2ebfca9,0x1ae74efcefbcaa,0x766d997f523cab,0x17a5979a8bfcac,0x766d797f523cad,0x52ed6b76d32cae,
    0x27645e9a6fbcaf,0x77a59ebe3bfcb0,0x666d795e723cb1,0x62ed6b57e32cb2,0x776457be9fbcb3,0x2ae747d81fbcb4,
    0x666d995e723cb5,0x6ee935f2febcb6,0x1ce75cd65bfcb7,0x276745d18bfcb8,0x67e937bf2becb9,0x62ed8b57e32cba,
    0x17a74cd56fbcbb,0x19e934b67ebcbc,0x7ba74fdc2bfcbd,0x7d675dd2cfbcbe,0x54ed935af23cbf,0x198f6728924cc0,
    0x2f230d6ea25cc1,0x199cb8a8a14cc2,0x29e3166ae27cc3,0x2ce9874c4bacc4,0x1bebf8ab948cc5,0x7d5d954cb53cc6,
    0x7ba3bd3da65cc7,0x27a98724cb1cc8,0x7d63be5ad63cc9,0x7b9d8e2bc56cca,0x1f6bf8c9b4cccb,0x1d51da9ef27ccc,
    0x15e7d9cdf81ccd,0x19e0d9ffc16cce,0x1ea7daafd89ccf,0x1d63a639863cd0,0x17a99f256b1cd1,0x6f6bfbc534ccd2,
    0x2b9d962df56cd3,0x6f20d99b917cd4,0x6ea7d9a6c89cd5,0x4b91dafa925cd6,0x35e7dacc681cd7,0x7d0f7f4fc26cd8,
    0x5f23156bd25cd9,0x7d1cbbcfc15cda,0x69e30e6db27cdb,0x2ba3a558965cdc,0x1d5d8d4fd53cdd,0x4bebfba3548cde,
    0x4ce99f465bacdf,0x19e30668927ce0,0x3d1cbacbd15ce1,0x1f231d6cf25ce2,0x3d0f774be26ce3,0x4d5d8549853ce4,
    0x4ba3ad7bf65ce5,0x7ce99747ebace6,0x3bebfaaf148ce7,0x4d63ae1ce63ce8,0x77a9972fdb1ce9,0x3f6bfacd74ccea,
    0x4b9d9e2ea56ceb,0x2b91dbddb25cec,0x45e7dbc5e81ced,0x2f20d8bd817cee,0x4ea7d8a7489cef,0x1b9d8628956cf0,
    0x4f6bf9c1f4ccf1,0x47a98f2e7b1cf2,0x2d63b67fb63cf3,0x4d51dbbbd27cf4,0x65e7d8c4781cf5,0x69e0d8d8d16cf6,
    0x3ea7dbae589cf7,0x6f230569825cf8,0x798f6f2eb24cf9,0x59e31e6fc27cfa,0x799cb9adb14cfb,0x1ba3b51ec65cfc,
    0x2d5d9d4ae53cfd,0x6bebf9a7d48cfe,0x1ce98f4dfbacff]

theorem row9_21 : row9 packed9 292 568 matches9_21 = true := by decide +kernel

def matches9_22 : List ℕ :=
  [0x1acdf15b421001,0x1a8e4a1e412002,0x1f4e533b654003,0x178deb5e135004,0x1d4dfa5d564005,0x15ce5978236006,
    0x1ad0317e742007,0x1891f111842008,0x1591eb7b26a009,0x1d11fa3dac800a,0x1891f11784200b,0x1591eb7326a00c,
    0x1d11fa33ac800d,0x1591eb7526a00e,0x1d11fa3fac800f,0x1a8e52ac341010,0x1f4e4e2b731011,0x189ab118421012,
    0x1e9ad31b431013,0x1cdf3119251014,0x455c14fd531015,0x1aded37a741016,0x4e9ac7bd156017,0x1aa51152941018,
    0x1aa51153941019,0x1aa5115694101a,0x1aa5115794101b,0x1aa5115b94101c,0x1aa5115a94101d,0x1aa5115f94101e,
    0x1aa5115e94101f,0x178df0f9613020,0x1bdad3ac623021,0x15ce5398715022,0x7b9f2b9b453023,0x4d4ded4d641024,
    0x778df538261025,0x155c135c314026,0x28e02bcb612027,0x1566d152418028,0x1566d15a418029,0x1566d15341802a,
    0x1566d15b41802b,0x1566d15641802c,0x1566d15e41802d,0x1566d15741802e,0x1566d15f41802f,0x15ce463f523030,
    0x5f203bd9253031,0x155ad2b8712032,0x1d4df1ed732033,0x2ad0274f251034,0x65ce55af471035,0x6e9add49724036,
    0x2adff8c9532037,0x1f667333c98038,0x1f66733bc98039,0x1f66733ac9803a,0x1f667332c9803b,0x1f66733fc9803c,
    0x1f667337c9803d,0x1f667336c9803e,0x1f66733ec9803f,0x1f4e54ef165040,0x6f4e5d1a316041,0x455acf28463042,
    0x4acde8ca215043,0x1d5031dd164044,0x18e031d9361045,0x2d5ffd4f413046,0x4bdaca9f235047,0x4aa66a17814048,
    0x4aa66a13814049,0x4aa66a1681404a,0x4aa66a1281404b,0x4aa66a1f81404c,0x4aa66a1b81404d,0x4aa66a1e81404e,
    0x4aa66a1a81404f,0x1acdf67a342050,0x655ad8c8546051,0x4b9f2d7e721052,0x1f2030ec476053,0x7acdf99f576054,
    0x178dfe6e726055,0x4e9c195b723056,0x6a8e58b9267057,0x4ea6da5ec54058,0x4ea6da5ac54059,0x4ea6da5bc5405a,
    0x4ea6da5fc5405b,0x4ea6da52c5405c,0x4ea6da56c5405d,0x4ea6da57c5405e,0x4ea6da53c5405f,0x1ad0363c674060,
    0x7d50377c216061,0x2d5ecacd546062,0x7d4dfcaa417063,0x2d502bc9645064,0x1b9f31ae645065,0x1acdefe8763066,
    0x478de5ce354067,0x1baad173bae068,0x276ada1351b069,0x1baad179bae06a,0x276ada1251b06b,0x276ada1d51b06c,
    0x4ceacb36e4506d,0x276ada1c51b06e,0x1baad17cbae06f,0x1d4de6f9256070,0x4d5fee5b241071,0x4bdc1dee612072,
    0x1bdc12f9245073,0x1d5ed3d9254074,0x6bdad5ca162075,0x1e9c13eb651076,0x1a8e5ddd753077,0x18abf3a3e84078,
    0x18abf3a7e84079,0x18abf3abe8407a,0x18abf3afe8407b,0x18abf3ade8407c,0x18abf3a9e8407d,0x18abf3a5e8407e,
    0x18abf3a1e8407f,0x1d11e6e14ac080,0x1aa672a2581081,0x15e510f3d15082,0x1be6d0f3589083,0x476ac6a7a51084,
    0x4566d676941085,0x15abf31164c086,0x45e6663f945087,0x1d11f1a1e64088,0x1ea6d1e2d91089,0x15e67393d1908a,
    0x1f6511e2c5408b,0x1d2bf2b32c808c,0x4be6de6ed1508d,0x4f666e27d5108e,0x2ceade28fa108f,0x1d11e6ed4ac090,
    0x1aa672a3581091,0x15e510f6d15092,0x1be6d0fa589093,0x1cead0e61e4094,0x4566d677941095,0x15abf31d64c096,
    0x45e6663a945097,0x1ea6d1e3d91098,0x1d11f1a5e64099,0x1f6511e6c5409a,0x15e6739ad1909b,0x4be6de6bd1509c,
    0x1d2bf2bb2c809d,0x176ad1d9f4a09e,0x4f666e26d5109f,0x1d11e6eb4ac0a0,0x1aa672aa5810a1,0x15e510f2d150a2,
    0x1be6d0fb5890a3,0x476ac6a2a510a4,0x4566d6729410a5,0x15abf31564c0a6,0x45e6663b9450a7,0x15e67392d190a8,
    0x1f6511e7c540a9,0x1591fe15e4c0aa,0x1ea6d1ebd910ab,0x4f666e22d510ac,0x4baacf9cf140ad,0x1d2bf2bf2c80ae,
    0x4be6de6fd150af,0x1d11e6e74ac0b0,0x1aa672ab5810b1,0x15e510f7d150b2,0x1be6d0f25890b3,0x2baad63d4ba0b4,
    0x4566d6739410b5,0x15abf31964c0b6,0x45e6663e9450b7,0x1f6511e3c540b8,0x15e6739bd190b9,0x1ea6d1ead910ba,
    0x1591fe19e4c0bb,0x176ad1ddf4a0bc,0x4f666e23d510bd,0x4be6de6ad150be,0x1d2bf2b72c80bf,0x1d11e6e54ac0c0,
    0x1aa672a75810c1,0x15e510fed150c2,0x1be6d0f65890c3,0x476ac6ada510c4,0x4566d67f9410c5,0x15abf31764c0c6,
    0x45e666369450c7,0x1d2bf2b12c80c8,0x4be6de63d150c9,0x4f666e2ad510ca,0x176ad1dcf4a0cb,0x1591fe1fe4c0cc,
    0x1ea6d1efd910cd,0x15e6739ed190ce,0x1f6511eec540cf,0x1891f6236840d0,0x1aa672a65810d1,0x15e510fbd150d2,
    0x1be6d0ff5890d3,0x476ac6aca510d4,0x4566d67e9410d5,0x15abf31b64c0d6,0x45e666339450d7,0x4be6de66d150d8,
    0x1d2bf2b92c80d9,0x2ceade26fa10da,0x4f666e2bd510db,0x1ea6d1eed910dc,0x1891efd9ec60dd,0x1f6511eac540de,
    0x15e67397d190df,0x1591f0bfc260e0,0x1aa672af5810e1,0x15e510ffd150e2,0x1be6d0fe5890e3,0x2baad6334ba0e4,
    0x4566d67b9410e5,0x15abf31364c0e6,0x45e666329450e7,0x4f666e2fd510e8,0x176ad1d8f4a0e9,0x1d2bf2bd2c80ea,
    0x4be6de62d150eb,0x15e6739fd190ec,0x1f6511ebc540ed,0x1591fe1be4c0ee,0x1ea6d1e6d910ef,0x1d11e6e34ac0f0,
    0x1aa672ae5810f1,0x15e510fad150f2,0x1be6d0f75890f3,0x476ac6a9a510f4,0x4566d67a9410f5,0x15abf31f64c0f6,
    0x45e666379450f7,0x176ad1d2f4a0f8,0x4f666e2ed510f9,0x4be6de67d150fa,0x1d2bf2b52c80fb,0x1f6511efc540fc,
    0x15e67396d190fd,0x1ea6d1e7d910fe,0x1d11f1ade640ff,0x1a8e456c126400,0x2cdf3628425401,0x189aa8e9215402,
    0x455add9e637403,0x15ce4aed152404,0x4bdc17b9124405,0x155aca7e125406,0x179eca3c156407,0x15e50b53158408,
    0x15e50b5b158409,0x15e50b5615840a,0x15e50b5e15840b,0x15e50b5215840c,0x15e50b5a15840d,0x15e50b5715840e,
    0x15e50b5f15840f,0x478dee99472410,0x2aded4bb574411,0x3bdc18a9736412,0x355c07a8476413,0x155ad7e9371414,
    0x4adff7ec746415,0x655c1a9f762416,0x3f4e47dc427417,0x3d2bf8c3a6e418,0x3d2bf8cda6e419,0x3d2bf8c5a6e41a,
    0x3d2bf8cba6e41b,0x3d2bf8c9a6e41c,0x3d2bf8c7a6e41d,0x3d2bf8cfa6e41e,0x3d2bf8c1a6e41f,0x18e026a9124420,
    0x3a8e57cd534421,0x4d5fe9ef765422,0x278dfba9547423,0x2ad028dc425424,0x4a8e4f7a675425,0x6e9adaff567426,
    0x3bdac668357427,0x35e6797b45c428,0x35e6797745c429,0x35e6797e45c42a,0x35e6797245c42b,0x35e6797f45c42c,
    0x35e6797345c42d,0x35e6797a45c42e,0x35e6797645c42f,0x155ac55e254430,0x389ab629342431,0x655c0e6f625432,
    0x4bdc054e573433,0x6e9ace59672434,0x3bdadf5a416435,0x446db118421436,0x1e9c1f2e346437,0x446dd118421438,
    0x62edcb79135439,0x62edcb7f13543a,0x446dd11b42143b,0x62edcb7d13543c,0x76adda3c56443d,0x76adda3e56443e,
    0x446dd11f42143f,0x1acde72c157440,0x6e9ac9ea315441,0x6f202b3c762442,0x6f4e49fb542443,0x1d4df71a173444,
    0x7d4debbf325445,0x4bdc0a5e457446,0x1cdf39fb367447,0x4be6cb5689c448,0x4be6cb5a89c449,0x4be6cb5f89c44a,
    0x4be6cb5389c44b,0x4be6cb5e89c44c,0x4be6cb5289c44d,0x4be6cb5789c44e,0x4be6cb5b89c44f,0x1e9c067c172450,
    0x155c1d3c253451,0x7d1aad7e641452,0x7d5fe7bf652453,0x57e02f9f346454,0x1bdc0f1f361455,0x759abe1d726456,
    0x789aa73f157457,0x446df118421458,0x446df119421459,0x46adfa3f56445a,0x446df11b42145b,0x446df11c42145c,
    0x42edeb7913545d,0x42edeb7f13545e,0x46adfa3e56445f,0x7acdfeb8634460,0x3e9ad4aa243461,0x4e9c0abc517462,
    0x655c09ca147463,0x2adfe55b153464,0x7adec9db416465,0x1e9c0cc8234466,0x45ce4cd8364467,0x55abe9e34ca468,
    0x55abe9e94ca469,0x55abe9ef4ca46a,0x55abe9e54ca46b,0x55abe9e74ca46c,0x55abe9ed4ca46d,0x55abe9eb4ca46e,
    0x55abe9e14ca46f,0x7b9f3a3e372470,0x4f4e5acc273471,0x5d1aba3e564472,0x4d5ed919637473,0x65ce5f4f647474,
    0x6e9c159b465475,0x3bdaccfc741476,0x6bdad93c574477,0x4f651a5b8d9478,0x4f651a528d9479,0x4f651a568d947a,
    0x4f651a5f8d947b,0x4f651a538d947c,0x4f651a5a8d947d,0x4f651a5e8d947e,0x4f651a578d947f,0x1ea6c6f31c5480,
    0x3aa5167b594481,0x62edf0ba613482,0x7d2be5598a6483,0x1f6674e31c9484,0x58abf5cfce8485,0x62edd0bc613486,
    0x3f6506ff48d487,0x18abecf126c488,0x6566cfebd59489,0x646defda76348a,0x65e51e67c4d48b,0x15abfd4128648c,
    0x446dcfdb76348d,0x6aa67dd6d9548e,0x4aa50fefcd548f,0x1ea6c6f61c5490,0x3aa5167f594491,0x56ade6e8256492,
    0x7d2be55f8a6493,0x1f6674ea1c9494,0x58abf5c7ce8495,0x76adc6eb256496,0x3f6506f248d497,0x6566cfe2d59498,
    0x18abecfd26c499,0x65e51e6ac4d49a,0x52edfe1872649b,0x62edde1c72649c,0x15abfd4728649d,0x4aa50feacd549e,
    0x6aa67dd3d9549f,0x1ea6c6ff1c54a0,0x3aa516725944a1,0x56ade6eb2564a2,0x7d2be5538a64a3,0x1f6674ef1c94a4,
    0x58abf5c1ce84a5,0x76adc6e82564a6,0x3f6506f748d4a7,0x52edfe1c7264a8,0x65e51e63c4d4a9,0x18abecf726c4aa,
    0x6566cfeed594ab,0x6aa67ddfd954ac,0x4aa50fe2cd54ad,0x15abfd492864ae,0x62edde187264af,0x1ea6c6fa1c54b0,
    0x3aa516765944b1,0x746df6293424b2,0x7d2be5558a64b3,0x1f6674e61c94b4,0x58abf5c9ce84b5,0x76adc6ee2564b6,
    0x3f6506fa48d4b7,0x65e51e6ec4d4b8,0x76adf1ae7324b9,0x6566cfe7d594ba,0x18abecfb26c4bb,0x4aa50fe7cd54bc,
    0x6aa67ddad954bd,0x76add1ae7324be,0x15abfd4f2864bf,0x1ea6c6f21c54c0,0x3aa5167e5944c1,0x62edf0bc6134c2,
    0x7d2be5518a64c3,0x1f6674e21c94c4,0x58abf5c3ce84c5,0x62edd0ba6134c6,0x3f6506fb48d4c7,0x15abfd432864c8,
    0x62edde1d7264c9,0x6aa67ddbd954ca,0x4aa50fe3cd54cb,0x18abecf326c4cc,0x6566cfe6d594cd,0x76adf1a87324ce,
    0x65e51e6bc4d4cf,0x1ea6c6f71c54d0,0x3aa5167a5944d1,0x56ade6ea2564d2,0x7d2be5578a64d3,0x1f6674eb1c94d4,
    0x58abf5cbce84d5,0x446dd6293424d6,0x3f6506f648d4d7,0x76add1aa7324d8,0x15abfd452864d9,0x4aa50fe6cd54da,
    0x6aa67dded954db,0x6566cfefd594dc,0x18abecff26c4dd,0x65e51e66c4d4de,0x76adf1aa7324df,0x1ea6c6fe1c54e0,
    0x3aa516775944e1,0x62edf0bd6134e2,0x7d2be55b8a64e3,0x1f6674ee1c94e4,0x58abf5cdce84e5,0x76adc6ea2564e6,
    0x3f6506f348d4e7,0x6aa67dd2d954e8,0x4aa50feecd54e9,0x15abfd4b2864ea,0x62edde1f7264eb,0x646defdb7634ec,
    0x65e51e6fc4d4ed,0x18abecf526c4ee,0x6566cfe3d594ef,0x1ea6c6fb1c54f0,0x3aa516735944f1,0x62edf0be6134f2,
    0x7d2be55d8a64f3,0x1f6674e71c94f4,0x58abf5c5ce84f5,0x62edd0b86134f6,0x3f6506fe48d4f7,0x4aa50febcd54f8,
    0x6aa67dd7d954f9,0x76add1a97324fa,0x15abfd4d2864fb,0x65e51e62c4d4fc,0x52edfe1d7264fd,0x6566cfead594fe,
    0x18abecf926c4ff,0x1891e8e142a800,0x4ea6cd4e548801,0x1aa508c2418802,0x4aa6656714c803,0x1566c8c218c804,
    0x18abea9384a805,0x1f6669f3984806,0x1baac8d3ae5807,0x1891fec1c68808,0x4be6d536158809,0x1ea6cbb391c80a,
    0x1d2bea71c8a80b,0x15e66ae219480c,0x4baadee714b80d,0x1f650bb354880e,0x4f667d1f51c80f,0x45e66cd75c8810,
    0x1f650d42d91811,0x546dc8e9215812,0x35abe7b9cae813,0x65e505cb589814,0x546de8e9215815,0x7d2bef2d6e4816,
    0x3be6c5ca9c4817,0x15e515334d1818,0x4aa677c7958819,0x56adeb9e32581a,0x6aa51ebed5981b,0x3566debb59481c,
    0x75abf4a586481d,0x38abff5d6ce81e,0x546ddecc63481f,0x4566c8ce18c820,0x38abea9984a821,0x4f6669f7984822,
    0x7ceac5f645b823,0x7591e5d96a8824,0x6ea6cd46548825,0x3aa508ca418826,0x6aa6656b14c827,0x476acbc74a5828,
    0x65e66ae6194829,0x1f667d1351c82a,0x4f650bbb54882b,0x3be6d53e15882c,0x3891fec9c6882d,0x5d2bea7bc8a82e,
    0x3ea6cbbf91c82f,0x15e505c2589830,0x446de8ec215831,0x3d2bef296e4832,0x4be6c5ce9c4833,0x35e66cdf5c8834,
    0x4f650d43d91835,0x62edc5dd354836,0x55abe7b7cae837,0x15abf4a1864838,0x6566debf594839,0x62edd56c26183a,
    0x18abff536ce83b,0x6aa677cf95883c,0x65e515324d183d,0x4aa51eb7d5983e,0x52edf56b26183f,0x1aa6656314c840,
    0x4aa508c3418841,0x3ea6cd4a548842,0x5891e8e342a843,0x4baac8ddae5844,0x6f6669fb984845,0x58abea9784a846,
    0x3566c8ca18c847,0x1be6d533158848,0x5891fec7c68849,0x7d2bea79c8a84a,0x6ea6cbb291c84b,0x276acbc84a584c,
    0x35e66aeb19484d,0x3f667d1e51c84e,0x6f650bb754884f,0x15abe7b3cae850,0x42edc5dc354851,0x6f650d4bd91852,
    0x65e66cdb5c8853,0x6be6c5c69c4854,0x1d2bef236e4855,0x62ede5dd354856,0x45e505c3589857,0x1aa677c2958858,
    0x35e5153e4d1859,0x3aa51ebbd5985a,0x66adeb9c32585b,0x55abf4a386485c,0x1566deb259485d,0x42edd56b26185e,
    0x78abff516ce85f,0x2baac8d8ae5860,0x3f6669ff984861,0x78abea9d84a862,0x6566c8c618c863,0x3aa6656f14c864,
    0x6aa508cb418865,0x1ea6cd42548866,0x7891e8e942a867,0x45e66aef194868,0x7baadee814b869,0x3f650bbf54886a,
    0x6f667d1251c86b,0x5591f56f4c286c,0x6be6d53b15886d,0x4ea6cbbe91c86e,0x3d2bea73c8a86f,0x1be6c5c29c4870,
    0x5d2bef276e4871,0x52ede5d9354872,0x35e505ca589873,0x75abe7bdcae874,0x72edc5d8354875,0x3f650d4ad91876,
    0x15e66cd35c8877,0x4566deb6594878,0x35abf4a7864879,0x58abff5f6ce87a,0x646ddecb63487b,0x45e5153f4d187c,
    0x3aa677ca95887d,0x446dfec863487e,0x1aa51eb2d5987f,0x1591fbc1a8e880,0x15abfaf3ae2881,0x45e67f47c8d882,
    0x1aa678b34cd883,0x4566c72e8cd884,0x1be6dba2c4d885,0x15e51ba289c886,0x476adcbdbef887,0x1891f9f1aec888,
    0x4ceacec7bfa889,0x18abf931a2688a,0x1aa519938cd88b,0x4ea6d7168d988c,0x1f667ac24d588d,0x1566d993cd588e,
    0x4aa66f7fcd988f,0x18abe6614a2890,0x1d2bfd91e42891,0x66adfcda417892,0x6f6667d684d893,0x6ea6dcab48d894,
    0x646dc73a157895,0x4f651caf91c896,0x6aa5072718c897,0x15e675a38d1898,0x1be6ce934d1899,0x646df9fa57689a,
    0x646dd9fc57689b,0x3f65171b1c589c,0x5d2bf7ef42c89d,0x35e50e9f9c489e,0x75abee59e2889f,0x4ea6dca648d8a0,
    0x42eddbc85478a1,0x1f651ca391c8a2,0x4aa5072b18c8a3,0x38abe6634a28a4,0x5d2bfd93e428a5,0x42edfbc85478a6,
    0x3f6667db84d8a7,0x1d2bf7e342c8a8,0x6f65171e1c58a9,0x15abee51e288aa,0x45e50e9b9c48ab,0x6be6ce924d18ac,
    0x65e675a28d18ad,0x66add74b1738ae,0x746df9fc5768af,0x1566c7238cd8b0,0x6be6dbafc4d8b1,0x65e51bae89c8b2,
    0x2ceadbdc5bf8b3,0x3891e73f2ae8b4,0x75abfaf1ae28b5,0x35e67f4ac8d8b6,0x3aa678be4cd8b7,0x4f667ac74d58b8,
    0x6ea6d71f8d98b9,0x6aa66f76cd98ba,0x4566d996cd58bb,0x776ad778ef48bc,0x7591eea58e48bd,0x3aa5199e8cd8be,
    0x38abf937a268bf,0x1aa5072318c8c0,0x6f651ca291c8c1,0x546dc7381578c2,0x3ea6dcae48d8c3,0x4f6667df84d8c4,
    0x646de73c1578c5,0x3d2bfd97e428c6,0x78abe6694a28c7,0x1f6517121c58c8,0x7d2bf7e142c8c9,0x65e50e979c48ca,
    0x35abee53e288cb,0x45e675af8d18cc,0x3be6ce9f4d18cd,0x66adf74b1738ce,0x56add74c1738cf,0x276adcbcbef8d0,
    0x45e51ba789c8d1,0x3be6dbabc4d8d2,0x3566c72f8cd8d3,0x6aa678b24cd8d4,0x15e67f42c8d8d5,0x55abfaffae28d6,
    0x7891e7352ae8d7,0x1ea6d7128d98d8,0x3f667aca4d58d9,0x6566d99bcd58da,0x3aa66f7bcd98db,0x3d11f7492e68dc,
    0x476ad777ef48dd,0x78abf935a268de,0x6aa519928cd8df,0x4aa678bf4cd8e0,0x65e67f4fc8d8e1,0x35abfafdae28e2,
    0x7d11fcd382e8e3,0x776adcb3bef8e4,0x35e51bab89c8e5,0x4be6dba6c4d8e6,0x6566c7228cd8e7,0x2ceacec8bfa8e8,
    0x5891f9ffaec8e9,0x4aa5199f8cd8ea,0x58abf933a268eb,0x6f667acf4d58ec,0x3ea6d71b8d98ed,0x1aa66f72cd98ee,
    0x3566d99ecd58ef,0x1f6667d284d8f0,0x56adfcdb4178f1,0x7d2bfd95e428f2,0x58abe66b4a28f3,0x3aa5072f18c8f4,
    0x3f651cae91c8f5,0x446dc73f1578f6,0x1ea6dca348d8f7,0x4be6ce9e4d18f8,0x35e675ae8d18f9,0x62edceaa4728fa,
    0x446df9fd5768fb,0x3d2bf7ed42c8fc,0x4f6517171c58fd,0x55abee5be288fe,0x15e50e939c48ff,0x1d11ed7dc82c00,
    0x4ea6cd4b548c01,0x1aa508c6418c02,0x4aa6656614cc03,0x1566c8c318cc04,0x18abea9b84ac05,0x1f6669fa984c06,
    0x276acd691bec07,0x15e66ae3194c08,0x176acbc64a5c09,0x1f650bb6548c0a,0x4f667d1a51cc0b,0x1d11eb9764ac0c,
    0x4be6d537158c0d,0x1ea6cbba91cc0e,0x1d2bea7dc8ac0f,0x45e66cd25c8c10,0x1f650d4fd91c11,0x56adcd7f641c12,
    0x35abe7b5caec13,0x65e505ce589c14,0x66aded7b641c15,0x7d2bef2b6e4c16,0x3be6c5c39c4c17,0x3566debe594c18,
    0x75abf4ad864c19,0x38abff5b6cec1a,0x56adcb9b325c1b,0x15e515374d1c1c,0x4aa677ce958c1d,0x62edf568261c1e,
    0x6aa51eb3d59c1f,0x4566c8cf18cc20,0x38abea9184ac21,0x4f6669fe984c22,0x776acd671bec23,0x5d11ed7fc82c24,
    0x6ea6cd43548c25,0x3aa508ce418c26,0x6aa6656a14cc27,0x3be6d53f158c28,0x7591f5674c2c29,0x5d2bea77c8ac2a,
    0x3ea6cbb691cc2b,0x1cead518a1ec2c,0x65e66ae7194c2d,0x1f667d1651cc2e,0x4f650bbe548c2f,0x15e505c7589c30,
    0x46aded7a641c31,0x3d2bef2f6e4c32,0x4be6c5c79c4c33,0x35e66cda5c8c34,0x4f650d4ed91c35,0x76adcd7e641c36,
    0x55abe7bbcaec37,0x6aa677c6958c38,0x65e515364d1c39,0x4aa51ebad59c3a,0x52edf569261c3b,0x15abf4a9864c3c,
    0x6566deba594c3d,0x446ddece634c3e,0x18abff556cec3f,0x1aa6656214cc40,0x4aa508c7418c41,0x3ea6cd4f548c42,
    0x7d11ed75c82c43,0x176acd621bec44,0x6f6669f2984c45,0x58abea9f84ac46,0x3566c8cb18cc47,0x4cead517a1ec48,
    0x35e66aea194c49,0x3f667d1b51cc4a,0x6f650bb2548c4b,0x1be6d532158c4c,0x3591f5694c2c4d,0x7d2bea75c8ac4e,
    0x6ea6cbbb91cc4f,0x15abe7bfcaec50,0x66adcd7b641c51,0x6f650d46d91c52,0x65e66cde5c8c53,0x6be6c5cf9c4c54,
    0x1d2bef256e4c55,0x56aded7f641c56,0x45e505c6589c57,0x55abf4ab864c58,0x1566deb7594c59,0x746ddec9634c5a,
    0x78abff576cec5b,0x1aa677cb958c5c,0x35e5153a4d1c5d,0x3aa51eb6d59c5e,0x66adeb9f325c5f,0x476acd6c1bec60,
    0x3f6669f6984c61,0x78abea9584ac62,0x6566c8c718cc63,0x3aa6656e14cc64,0x6aa508cf418c65,0x1ea6cd47548c66,
    0x3d11ed77c82c67,0x3d11eb9964ac68,0x6be6d53a158c69,0x4ea6cbb791cc6a,0x3d2bea7fc8ac6b,0x45e66aee194c6c,
    0x776acbc94a5c6d,0x3f650bba548c6e,0x6f667d1751cc6f,0x1be6c5cb9c4c70,0x5d2bef216e4c71,0x76aded7e641c72,
    0x35e505cf589c73,0x75abe7b1caec74,0x46adcd7a641c75,0x3f650d47d91c76,0x15e66cd65c8c77,0x45e5153b4d1c78,
    0x3aa677c3958c79,0x46adeb9a325c7a,0x1aa51ebfd59c7b,0x4566deb3594c7c,0x35abf4af864c7d,0x58abff596cec7e,
    0x46adcb9c325c7f,0x1aa5072218cc80,0x6f651cab91cc81,0x56addcd9417c82,0x3ea6dcaa48dc83,0x4f6667d784dc84,
    0x52edfbc9547c85,0x3d2bfd99e42c86,0x78abe66d4a2c87,0x45e675a78d1c88,0x3be6ce9b4d1c89,0x72edeeaf472c8a,
    0x56add74d173c8b,0x1f6517131c5c8c,0x7d2bf7e542cc8d,0x65e50e9e9c4c8e,0x35abee5de28c8f,0x1baac74ce5fc90,
    0x45e51baf89cc91,0x3be6dba7c4dc92,0x3566c7278cdc93,0x6aa678b64cdc94,0x15e67f4ec8dc95,0x55abfaf5ae2c96,
    0x3d11fcd582ec97,0x7891f9f9aecc98,0x1ceacec9bfac99,0x78abf93fa26c9a,0x6aa5199a8cdc9b,0x1ea6d71a8d9c9c,
    0x3f667ace4d5c9d,0x6566d997cd5c9e,0x3aa66f77cd9c9f,0x4aa678bb4cdca0,0x65e67f43c8dca1,0x35abfaf7ae2ca2,
    0x5891e7392aeca3,0x7ceadbdd5bfca4,0x35e51ba389cca5,0x4be6dbaac4dca6,0x6566c72a8cdca7,0x6f667acb4d5ca8,
    0x3ea6d7138d9ca9,0x1aa66f7ecd9caa,0x3566d992cd5cab,0x176ad77def4cac,0x7d11f74d2e6cad,0x4aa519978cdcae,
    0x58abf939a26caf,0x1f6667da84dcb0,0x746de73a157cb1,0x7d2bfd9be42cb2,0x58abe66f4a2cb3,0x3aa5072e18ccb4,
    0x3f651ca791ccb5,0x76addcde417cb6,0x1ea6dca748dcb7,0x3d2bf7e942ccb8,0x4f6517161c5cb9,0x55abee55e28cba,
    0x15e50e9a9c4cbb,0x4be6ce9a4d1cbc,0x35e675a68d1cbd,0x76add74e173cbe,0x46adf749173cbf,0x1891e7332aecc0,
    0x15abfaf9ae2cc1,0x45e67f4bc8dcc2,0x1aa678b74cdcc3,0x4566c7268cdcc4,0x1be6dbaec4dcc5,0x15e51baa89ccc6,
    0x1ceadbd65bfcc7,0x4ea6d71e8d9cc8,0x1f667ac64d5cc9,0x1566d99fcd5cca,0x4aa66f73cd9ccb,0x1d11f7432e6ccc,
    0x276ad772ef4ccd,0x18abf93ba26cce,0x1aa5199b8cdccf,0x18abe6654a2cd0,0x1d2bfd9fe42cd1,0x546de73f157cd2,
    0x6f6667de84dcd3,0x6ea6dcaf48dcd4,0x72eddbca547cd5,0x4f651ca691ccd6,0x6aa5072618ccd7,0x3f65171a1c5cd8,
    0x5d2bf7eb42ccd9,0x35e50e969c4cda,0x75abee57e28cdb,0x15e675ab8d1cdc,0x1be6ce974d1cdd,0x52edeeaa472cde,
    0x46add749173cdf,0x4ea6dca248dce0,0x746dc73c157ce1,0x1f651caa91cce2,0x4aa5072a18cce3,0x38abe6674a2ce4,
    0x5d2bfd9de42ce5,0x46adfcd9417ce6,0x3f6667d384dce7,0x6be6ce964d1ce8,0x65e675aa8d1ce9,0x746dd9ff576cea,
    0x56adf74d173ceb,0x1d2bf7e742ccec,0x6f65171f1c5ced,0x15abee5fe28cee,0x45e50e929c4cef,0x1566c72b8cdcf0,
    0x6be6dba3c4dcf1,0x65e51ba689ccf2,0x4baac749e5fcf3,0x7591fbc5a8ecf4,0x75abfafbae2cf5,0x35e67f46c8dcf6,
    0x3aa678ba4cdcf7,0x776ad776ef4cf8,0x5d11f7452e6cf9,0x3aa519968cdcfa,0x38abf93da26cfb,0x4f667ac34d5cfc,
    0x6ea6d7178d9cfd,0x6aa66f7acd9cfe,0x4566d99acd5cff]

theorem row9_22 : row9 packed9 292 579 matches9_22 = true := by decide +kernel

def matches9_23 : List ℕ :=
  [0x188e1118421001,0x18ce6a3c412002,0x1ece7a3b632003,0x174e2a15128004,0x1d4e3a5e9a8005,0x15cf193623a006,
    0x1cd0537b562007,0x17908b1126a008,0x1b91197b8ca009,0x1790cb5726a00a,0x1a91f11784200b,0x1b90d9198ca00c,
    0x1e91f359a6200d,0x17910b7526a00e,0x1b90995f8ca00f,0x1c8eb2ef351010,0x18ceb1ee641011,0x189af118421012,
    0x1c9af35f531013,0x1cdf5118251014,0x1adf535e341015,0x1cdef17b651016,0x1edef13d751017,0x68e41d1f256018,
    0x18a51113841019,0x4a9d754a52401a,0x1aa4f15794101b,0x4e9d674916401c,0x1ea4f31b85101d,0x1ca5135e95101e,
    0x6ee41f5e43601f,0x154f30a2418020,0x18de72aa421021,0x174f31a7518022,0x1ade73ad621023,0x2cd089ca621024,
    0x2cd14bc9721025,0x175cd116318026,0x2ce06acd712027,0x17617112518028,0x1766711a518029,0x1762515351802a,
    0x68ddbf2c26502b,0x1762317651802c,0x1766d17e51802d,0x6e9d0d4a32402e,0x1766513f51802f,0x1f4f32efc98030,
    0x1ede70ed531031,0x1cde73e8731032,0x1d4f31ebd98033,0x2ad15bcd631034,0x2ad099cf731035,0x1d5cd35cb98036,
    0x2ae078c9532037,0x1d665333d98038,0x6a9d0f4f764039,0x1d62337ad9803a,0x1d66d372d9803b,0x1d62531fd9803c,
    0x6eddbd6d73503d,0x1d667356d9803e,0x1d61735ed9803f,0x1a8f2628142040,0x1a9c70a9241041,0x2ce14d4d452042,
    0x2ae2df4b472043,0x1ad19199152044,0x1ee0f3d9371045,0x176291a7218046,0x1d6713ed298047,0x4ace28c8215048,
    0x4a9baa1a412049,0x4a8eca9941604a,0x4a9c4b1a41304b,0x275de8c512a04c,0x4ae00a7d61504d,0x275e8bc612a04e,
    0x6ee04a5b71504f,0x1e8f366f362050,0x1e9c72ee351051,0x2ce2dd4a652052,0x2ae14f4e672053,0x18e0f39c261054,
    0x1cd191df372055,0x1d6291eca98056,0x176713aea18057,0x68e05a18245058,0x2d5e9bcfb8a059,0x2d5dfaccb8a05a,
    0x4ce01a7f34505b,0x4e8ed8da27605c,0x4e9c595c72305d,0x4e9bba5d63205e,0x4cce3ace74505f,0x18d1b0b8452060,
    0x1ae0b0f9561061,0x176390e5318062,0x1d6392afb98063,0x2ae16548152064,0x2ce1774e372065,0x1a8f4e2d542066,
    0x1a9c91af641067,0x27518742519068,0x2d632ace98a069,0x2750cf4751906a,0x58e09bae42306b,0x2d50cd4ac8906c,
    0x5ee08beb71306d,0x276338c532a06e,0x2d51954fc8906f,0x18d1d2fd652070,0x1ce0d0bc571071,0x1767d2e4b18072,
    0x1d67d0a6398073,0x2ce30749172074,0x2ae3154d352075,0x1a9cb3aa741076,0x1a8f7e2b742077,0x17e9b0b1b4c078,
    0x2768de2fa13079,0x17e952f5b4c07a,0x1769b1def4807b,0x19e950f678c07c,0x1d69b19d7c807d,0x2d68de6792307e,
    0x19e9b2b278c07f,0x158ea6b153f080,0x18a730a2481081,0x151d90a2418082,0x1ba850f3689083,0x27204cc5428084,
    0x5525d549482085,0x27a3dcc562d086,0x1aac53d3ca4087,0x17514f9136d088,0x1ea853e2c91089,0x17e3d1d361908a,
    0x1ba613e2d6708b,0x2f29467c87608c,0x18ec92a27a408d,0x69e4ed5c8d308e,0x2ceabe28fa108f,0x1f11d4fc8bd090,
    0x1aa770a3481091,0x1525b0a4816092,0x19e2b2bae89093,0x28ea46294a1094,0x77a655afae3095,0x1f6af2fbdc8096,
    0x27697e5be17097,0x1ca813e3c91098,0x19cf7deeacf099,0x1bdd71daf8909a,0x17a7739ae1909b,0x2f23c7498fd09c,
    0x1eac10f72e409d,0x2ce9de29fa109e,0x2f20f7c9aec09f,0x15cf34b263f0a0,0x18a752aa5810a1,0x159dd0b26190a2,
    0x1ba3f2fbf890a3,0x27241d4652f0a4,0x28e9b6225a10a5,0x27dfcf4672f0a6,0x1eac939d8e40a7,0x17a311927190a8,
    0x1f5dd1ebc980a9,0x1bcece19d8a0aa,0x1ca7f1ebd910ab,0x2ba245c89df0ac,0x69e79ca27d30ad,0x172af1553480ae,
    0x2b9f574eda80af,0x1892162d6840b0,0x1aa792ab5810b1,0x176632f4f160b2,0x19e750b27890b3,0x75a807b19c30b4,
    0x7d6abeb872c0b5,0x1aec51ac9a40b6,0x176a51def490b7,0x19a5d192a670b8,0x17e7f3dbf190b9,0x1ea831ead910ba,
    0x1ad20fdafd60bb,0x6be5fec3fa20bc,0x2cea8e23ea10bd,0x1cec12e87e40be,0x1f2a52e63d90bf,0x1bcf26b89cf0c0,
    0x1ca750e64910c1,0x17a3f0f56190c2,0x199dd2bcf890c3,0x2ee9a66c4b10c4,0x2f241f4eadf0c5,0x29dfcd4c8df0c6,
    0x1aac93dfca40c7,0x279f45415280c8,0x1f2af31abc80c9,0x27a255c362f0ca,0x67e79eeb4e30cb,0x15cece5672a0cc,
    0x18a7f1aec810cd,0x155dd1a64180ce,0x1ba311dde890cf,0x1c9206672c40d0,0x1ea790e74910d1,0x17e752b4e190d2,
    0x1d6630fc9760d3,0x776abcb1bec0d4,0x79a817b7af30d5,0x1cec51ebde40d6,0x1d6a519c6d90d7,0x172a50a1a490d8,
    0x1aec10a53a40d9,0x65e5fcc4d820da,0x2aea8e66fb10db,0x1aa831afc810dc,0x1cd20f9e9b60dd,0x19e7f39c6890de,
    0x15a5d1d9d170df,0x1711c6f256d0e0,0x1ea772ee5910e1,0x17e2b0b57190e2,0x1d25b2ebe760e3,0x7ba645e89d30e4,
    0x2eea56665b10e5,0x156af0f25480e6,0x2d697e139670e7,0x2720e7c162c0e8,0x2ae9de6deb10e9,0x2723d54352d0ea,
    0x1aac12ff6a40eb,0x15dd71946190ec,0x1ba773dc7890ed,0x17cf7da753f0ee,0x18a813a7d810ef,0x198eb4b8acf0f0,
    0x1ca732ef5910f1,0x17a852f4f190f2,0x1d1d92efc980f3,0x5d25c7476a20f4,0x2f204ecbca80f5,0x2ba3deccbfd0f6,
    0x1eac53918e40f7,0x2aeabe6ceb10f8,0x67e4ef1abe30f9,0x27295675e160fa,0x1eec90eb3e40fb,0x19e3d19df890fc,
    0x17a613aea170fd,0x1aa853a6d810fe,0x1d514fd9ebd0ff,0x170e68e214c400,0x28e2b62a425401,0x189b08c8214402,
    0x2ce2bf2f427403,0x154ecac6149404,0x1524ca5c142405,0x15db2b35138406,0x1724cb7f146407,0x4adcc548136408,
    0x17e50a7e15d409,0x179f8a7615c40a,0x1724eb1a14c40b,0x4ae32e1a23540c,0x4cdd7e2b46340d,0x171fcb5614c40e,
    0x17650b1a14d40f,0x189d8628142410,0x2ce3963f465411,0x77a8ff55efd412,0x672bf8a3ae6413,0x1ce2571f263414,
    0x1f299f47293415,0x47abfac9ea6416,0x2add4f4c456417,0x5edfd99f276418,0x3d27dbcfa3b419,0x6727dba4ab341a,
    0x7ad119fb37541b,0x5ecf7f2f35741c,0x6ee28e6f67541d,0x7ce2956c65741e,0x5edcb8ab36741f,0x27a1591254d420,
    0x2ccf356b627421,0x1ae10f2b327422,0x2cdc6bee517423,0x2cd0c9da627424,0x55270acc183425,0x2cdf88fc516426,
    0x5f228aef98b427,0x354f58a245d428,0x35e57979452429,0x279d591632b42a,0x7cde9bdf47642b,0x35dd191423a42c,
    0x4a9b39af64542d,0x4a8f0f2d54642e,0x5ee2fe6d37542f,0x1ce3e679165430,0x389dd62c342431,0x3c6dea5a612432,
    0x18aaef1b375433,0x2ee3c759163434,0x2ceaee5e263435,0x2c6dcb7c613436,0x1edddf4e256437,0x4aaae678452438,
    0x6ee3fd3b753439,0x5eedea1f73643a,0x4e9dd56b72643b,0x68eae55843543c,0x7cedd11b76343d,0x7ae3de5c73543e,
    0x7cddce2e76343f,0x1acf2728157440,0x4ba14b5e89d441,0x2ce10d6d457442,0x1adc7bad267443,0x1ad0d999157444,
    0x1d2718c62b3445,0x172298a523b446,0x1adf9afe376447,0x6e8f0d6a326448,0x68e2fe2c625449,0x6e9b29e831544a,
    0x4bdd0b5f89a44b,0x4ade8b9a21644c,0x4b9d4b5c89b44d,0x6f4f4aee98d44e,0x4be56b7a67244f,0x1c9dc669162450,
    0x2ae3f67b435451,0x2e6dfa1f432452,0x3caaed5a625453,0x18e3d51d253454,0x1aeaee19153455,0x28dddd4f436456,
    0x3e6dd978523457,0x4ce3de1d265458,0x4addce6c453459,0x4aedd35945345a,0x5eeaf71a16545b,0x6a9dc72814645c,
    0x68edfa5d15645d,0x6eaaf67b67245e,0x58e3ff3a46345f,0x1ae38638135460,0x3c9d966f362461,0x1ba8fd1932d462,
    0x2f2beae1c86463,0x2ae24558153464,0x57299d4f1a3465,0x1cdd4d4b236466,0x2babe8cb8c6467,0x4ae28728127468,
    0x68dcaae9417469,0x58e28e2b32546a,0x68cf7d6e42746b,0x4cd109fa62546c,0x2f27cbe698346d,0x68dfc9dc41646e,
    0x7527cbcd18b46f,0x1ee2a669175470,0x5f0e7aabd8c471,0x3c9b1acf654472,0x1ae2bd6e357473,0x4f4ed8ca8d9474,
    0x5d24da1b362475,0x5f24d97c726476,0x6bdb393f9b8477,0x5f1fd91fd8c478,0x4d651952c9d479,0x7add7e6a75347a,
    0x7ce32e5e76547b,0x5f24f953d8c47c,0x7b9f9a7ed9c47d,0x7cdcd74c75647e,0x69e51a77c8d47f,0x151ae541248480,
    0x5d1af74fac8481,0x7ce8fdddfe5482,0x7a6d11ed751483,0x4b9dee9a8bc484,0x2f243ccd86c485,0x176dc5d3549486,
    0x4d6dd59bcd9487,0x4b9cc5d89bc488,0x19ad07246e5489,0x33adc9f316c48a,0x77a8debf5e748b,0x1ba8dcb329748c,
    0x5fadd9f8dac48d,0x279cd59657c48e,0x75ad15693b548f,0x18a5a626184490,0x3ca5b66b5c4491,0x68ed3d95cd2492,
    0x58ea1de8ef5493,0x4ea5fe128d4494,0x58a60e2f984495,0x446e1118421496,0x566e135f531497,0x276c4724a9c498,
    0x1aacccc9268499,0x67e85f34ebc49a,0x3f6857e2eb649b,0x656847a18d649c,0x19e85d3d27c49d,0x7d6c556b65c49e,
    0x3eaccec5ae849f,0x27a2dd1256a4a0,0x28e754a25a44a1,0x23edecc234f4a2,0x446e31184214a3,0x155d751425a4a4,
    0x286d70ac2414a5,0x58e7cfa3ba44a6,0x68e85dadfa44a7,0x355ca7a147a4a8,0x2ceb5e91a794a9,0x19e4cd7627c4aa,
    0x2bac14b56f84ab,0x2ba665d89d64ac,0x446e51184214ad,0x1763dcd537c4ae,0x446e71184214af,0x1ee746e91e44b0,
    0x4ba2df5bfca4b1,0x5dedeecacbf4b2,0x566e335f5314b3,0x4f5d67598fa4b4,0x3a6d72eb3514b5,0x5ee85decbe44b6,
    0x6ee7cfe6fe44b7,0x4d63de9dfbc4b8,0x566e735f5314b9,0x566e535f5314ba,0x47a6759afb64bb,0x47ac06b4e784bc,
    0x67e4cf7febc4bd,0x6f5cb7e8eda4be,0x1aeb5cd53e94bf,0x179e67b13784c0,0x2ce634fc5b44c1,0x33ade8d216a4c2,
    0x446e91184214c3,0x2ee946fc4b54c4,0x286d50aa2414c5,0x275d7cb357a4c6,0x4ced6e1acf14c7,0x279ee57156b4c8,
    0x446eb1184214c9,0x2cebee96ae94ca,0x6727f7cb4ac4cb,0x15dbacd236d4cc,0x76ae174fac84cd,0x35eaf4f276b4ce,
    0x57277ecf4a64cf,0x1ae626f61f44d0,0x7b9e77bdbf84d1,0x5fadfa9fbca4d2,0x566e935f5314d3,0x18e954f61e54d4,
    0x3a6d52ed3514d5,0x7aed6e58de14d6,0x7d5d7ebbfda4d7,0x4beae6f8cdb4d8,0x1f277cc72c64d9,0x52ae05412484da,
    0x6bdbae9aebd4db,0x2f27e7c986c4dc,0x1aebecdb3794dd,0x4b9ef779edb4de,0x566eb35f5314df,0x1ae7c6b81b44e0,
    0x2ce7d4b65f44e1,0x359b0e9456f4e2,0x4ce5bdd2eb44e3,0x7ba225f89da4e4,0x3e6d92ba3714e5,0x27ede8c637f4e6,
    0x59edfacdc8f4e7,0x4ba287389ac4e8,0x446ed1184214e9,0x171ddd1634f4ea,0x39a51593b7e4eb,0x55a505d159e4ec,
    0x5f1ddf5ecbf4ed,0x27a2953756c4ee,0x566ed35f5314ef,0x1ce846f91f44f0,0x2ae854f35b44f1,0x7ae47d97af44f2,
    0x6ee5afacba44f3,0x65e827319da4f4,0x7ce93dadba54f5,0x62ee45d135f4f6,0x54ee5598caf4f7,0x27ac4734edb4f8,
    0x2eeccea1ead4f9,0x476d78d1ed84fa,0x1ba9deed3694fb,0x77a9dca1af94fc,0x1d6d6a9a6584fd,0x4bac553c56b4fe,
    0x18eccce837d4ff,0x150e0541248800,0x2f2a1d3c768801,0x2722b4a524a802,0x1cab8b31c46803,0x155ba8c214a804,
    0x1eab2ab3c4e805,0x2722fca526c806,0x1d6a8ab3d96807,0x17914b91279808,0x18ec0a11a43809,0x18a70a9381c80a,
    0x1f2cca31fb880b,0x17e08bb317b80c,0x2cea551ca1e80d,0x19e7cbb389680e,0x7ba81e67c3680f,0x15272621842810,
    0x1eebee61d93811,0x599af598caf812,0x446ef118421813,0x69eae5c8cba814,0x4aad551683a815,0x62aea541248816,
    0x7ba00efdbcf817,0x1729b4a1a52818,0x1ba7fcd36d2819,0x332d662142c81a,0x67250efefb781b,0x2d6767d987c81c,
    0x7d606e5dac981d,0x69dddddfbce81e,0x446f111842181f,0x155c6621429820,0x79aaeb1b8ca821,0x4d6149dd98e822,
    0x57e9dd6e1b6823,0x4d510d7ac8b824,0x572c08c34a1825,0x2ee508fd51e826,0x3f64f71b3e7827,0x17a1759273e828,
    0x75a84bec19e829,0x18e99d13a1f82a,0x7b9dcaec89e82b,0x7ae6c57815e82c,0x4f4f7eeafcb82d,0x355b2f2546f82e,
    0x3ea7ebbf91c82f,0x15a74631946830,0x74ee9598caf831,0x27a63674b5c832,0x18acaf138ce833,0x65e847b19c2834,
    0x4ae81ee7b4e835,0x5d2d11a5e64836,0x7ae777ccb4a837,0x17ea54b1b56838,0x4ceb8ec59da839,0x23ed86e173a83a,
    0x1d6b5e11b6583b,0x5f279e23d7283c,0x6bec57c3f9183d,0x72ae454124883e,0x7d284fae7fa83f,0x171e66a124a840,
    0x7d2ae9cac8b841,0x278f353726b842,0x7d2ca9c9fb3843,0x4ba32a9a89e844,0x2f25dcad82c845,0x271caab7149846,
    0x4ce9b51da1e847,0x4b8e2cd8a9e848,0x35eb2aee4c3849,0x58a4c8d241c84a,0x5f23fdabcea84b,0x276008f516d84c,
    0x69def72e8ad84d,0x7d5d49db98c84e,0x4aab8b9784e84f,0x152746a185a850,0x74ee3598caf851,0x27275624a52852,
    0x6f29dda6d72853,0x7769dcb1bed854,0x1eaceea3c8e855,0x62aec541248856,0x29ec963258b857,0x18a5d512849858,
    0x7d276e27e62859,0x69e43e1c68d85a,0x54eeb598caf85b,0x7527e7218ce85c,0x1ce97e93a5b85d,0x64ee1598caf85e,
    0x3f6b2e23f7585f,0x1760a671659860,0x29e5abe967c861,0x359d94b263f862,0x45e74aed196863,0x2ae6654815a864,
    0x5ca84bbe91c865,0x1ea56d72549866,0x2d520b9e75a867,0x27e0e7d1739868,0x69e5de2c28d869,0x59a70e13b2686a,
    0x3becc8d9bf586b,0x45d1e5d26a986c,0x77aa554e1ac86d,0x179d7ca364b86e,0x3f6cea33fb986f,0x15e766b195e870,
    0x7d62bf3fbde871,0x27a7d664f56872,0x446f3118421873,0x6bddc7389cb874,0x446f5118421875,0x47ab5ec97a1876,
    0x47a6d5febf2877,0x69e41d9fdae878,0x46af174fac8879,0x332d462142a87a,0x59dcae69d8b87b,0x672c86a4a7287c,
    0x2ce717edf4e87d,0x4dedcf7cad887e,0x1ce7fec2f4a87f,0x170ea73146e880,0x17ebf8b39d1881,0x27a394e564f882,
    0x1aa758b34cd883,0x4b9e8f9a8bf884,0x19a778a26e7885,0x175dd8b354c886,0x5f1dbdedaec887,0x17508f1137f888,
    0x77681ebe4b7889,0x17aaf8d362e88a,0x1ce519c2eba88b,0x2ba9a748c7d88c,0x77a717be4fd88d,0x4d5f8cfc9de88e,
    0x1aabbbb36ea88f,0x15676621843890,0x1ba5bd139c2891,0x35a5b4b4c5b892,0x752b8d662af893,0x476c0624a35894,
    0x6f67efaf6eb895,0x69e77e16c27896,0x39a7f53e26b897,0x2baabeec278898,0x1f6bafa1d53899,0x236d66b153b89a,
    0x78ad07342a989b,0x4ce607a71ae89c,0x4f6c979d53f89d,0x2bad6ac856a89e,0x6ee5dcbd5fb89f,0x15dc66b153e8a0,
    0x76ae374fac88a1,0x2763f4f534b8a2,0x446f71184218a3,0x552505414838a4,0x4d67fe52d638a5,0x59a7cf9b3af8a6,
    0x3f6c14f759f8a7,0x1763151253d8a8,0x52af45412488a9,0x19a4ccc263b8aa,0x5ee77cd75bf8ab,0x27ddbd3537d8ac,
    0x4f6c57919f38ad,0x27adc54367b8ae,0x6bed5196e578af,0x15e786319478b0,0x7b9c7bbdfbe8b1,0x7d5e77e8fbd8b2,
    0x18e9df325fe8b3,0x5f0f7f3fcae8b4,0x6bebbba35d18b5,0x456cda186298b6,0x6f208febcae8b7,0x69e05a98acb8b8,
    0x4f6b9bc53f78b9,0x47a93f25abd8ba,0x456579f9dca8bb,0x77aa98a1ae38bc,0x7b9055fadeb8bd,0x2ee4d9fcbef8be,
    0x476b9a1a73b8bf,0x17de663135d8c0,0x76ae974fac88c1,0x351dd4a243c8c2,0x3ca49f3b5d98c3,0x1ae8dca31af8c4,
    0x74ef1598caf8c5,0x2ba50d5d9c28c6,0x776617be4f28c7,0x275f45d143e8c8,0x656d554a3868c9,0x59e99d939278ca,
    0x46ae774fac88cb,0x15dc4d5327c8cc,0x47a97ecb5a38cd,0x172decd651d8ce,0x54ef5598caf8cf,0x156786a185b8d0,
    0x7d5c6feebfd8d1,0x4d62dddacfb8d2,0x55acb95e2698d3,0x5ee4f9c3eba8d4,0x19ea9f236c78d5,0x57ecdaadae18d6,
    0x3f51f7493f78d7,0x1ce65723eaf8d8,0x3be7fbabe6f8d9,0x752618a489f8da,0x59e2febcaed8db,0x47921bc6b9e8dc,
    0x4f5c956cb9f8dd,0x776bfa5973b8de,0x78a778b24cd8df,0x17a0c66175c8e0,0x7ba2bdeedbf8e1,0x59ce6eac8db8e2,
    0x59ab99af5d18e3,0x355d199467f8e4,0x27ab9a9ad958e5,0x17e3fd6357b8e6,0x6f5c59ccbea8e7,0x2791875273f8e8,
    0x35ecfaae8c38e9,0x276af8c35198ea,0x7ca7dbdf5cd8eb,0x45e4e5c158b8ec,0x4ba078d9cad8ed,0x27e298b576f8ee,
    0x68ea9f335fe8ef,0x15a726b195f8f0,0x396d153e8ad8f1,0x27685674b538f2,0x6f674e26f738f3,0x2ee7e7d91fb8f4,
    0x3beb8f97f358f5,0x62ee65d135f8f6,0x18e79cb25fb8f7,0x1d2817e3fa78f8,0x6f2a9da7c638f9,0x236d46b153d8fa,
    0x54eed598caf8fb,0x45ec0674e278fc,0x6bec97cf35d8fd,0x2f285d6c72d8fe,0x17ec0cd379c8ff,0x17ce6ce236bc00,
    0x15ab89e64c1c01,0x27a2bda724fc02,0x2ba0d62fb9cc03,0x155c49c314ac04,0x29e3ff2aecbc05,0x1f5d09da98fc06,
    0x1bab88db8c5c07,0x17a06a9217dc08,0x6be4f5c7e3bc09,0x19e28abb89fc0a,0x2eea9d37b1ec0b,0x1b9195198cfc0c,
    0x1bece8e9bf3c0d,0x18a7cb9b81dc0e,0x1d6aeacec89c0f,0x1d684679863c10,0x15674e6dc43c11,0x736d073157dc12,
    0x39a734b26afc13,0x5ee79eb3e4bc14,0x74ee7598cafc15,0x58e7f79ca4bc16,0x65eb8fdea65c17,0x35ec87c4e8dc18,
    0x6bec167f957c19,0x57285f24afdc1a,0x29ec0e91b5cc1b,0x752807a18d7c1c,0x172a9deef53c1d,0x72eec5d135fc1e,
    0x396d54ba8edc1f,0x2762dd9274bc20,0x79acab13bf9c21,0x175c6fa762dc22,0x3f6794e73ebc23,0x4551e542487c24,
    0x69ecc8e8bf1c25,0x28e4e9cc41ac26,0x57ea9d6e1b7c27,0x355c872146fc28,0x7b920bca57ec29,0x4d6bea16c8bc2a,
    0x3ca76ab791dc2b,0x7ae6456815fc2c,0x65e7ebec19fc2d,0x17e2fcb573dc2e,0x5d260aea76fc2f,0x1d1dc6e98fcc30,
    0x58a49d3ac49c31,0x42ae8541248c32,0x29de763ae8dc33,0x4d6607b76d2c34,0x77a50f1abe2c35,0x4ce8dee7e5fc36,
    0x52ef05d135fc37,0x7ba97cc7693c38,0x3bdc4f1aebcc39,0x2f2dee9f8cdc3a,0x72ef45d135fc3b,0x1d5f5598adec3c,
    0x4f6d47475e6c3d,0x72ae6541248c3e,0x17e99ddfe57c3f,0x175e67a126dc40,0x5ee9dd36b1ec41,0x279c6bb715ec42,
    0x3be7963be37c43,0x17208fa324ec44,0x6f6cca55fb9c45,0x270f7d3724ec46,0x35ebabea4c1c47,0x279045f265bc48,
    0x4baa8ae69d3c49,0x58e4c9f641fc4a,0x7d6b8a55c8bc4b,0x27e048d517bc4c,0x356b8bce487c4d,0x6f6569f276ac4e,
    0x7ba93d6976dc4f,0x1d63e6f98fbc50,0x666f735f531c51,0x42ae2541248c52,0x3bdc74b9bdec53,0x456c06f4a6fc54,
    0x15a7cfddc5fc55,0x7d25174e7b3c56,0x2767fe1ae53c57,0x356c47d4ac3c58,0x19ddbf3ceadc59,0x1badd749dcbc5a,
    0x35ed51da927c5b,0x2d6307598edc5c,0x46af574fac8c5d,0x28e77e96a4fc5e,0x55a4ceccd8bc5f,0x1ba386a89bfc60,
    0x4ea74ab691dc61,0x29ebeab68c1c62,0x2f0eb53da8ec63,0x271dbda562cc64,0x2d5dcabe98cc65,0x179e8fd674fc66,
    0x55a76aed197c67,0x4ba707b892dc68,0x77a9b54e1adc69,0x275f8ef673ec6a,0x4eababb1c4ac6b,0x2d508d5ac8fc6c,
    0x4d681cb63c7c6d,0x7ae509cd41ac6e,0x2baaea998cec6f,0x19a5a6b67ebc70,0x5d2b8f21d5fc71,0x47a5bf54be2c72,
    0x3f67766eb73c73,0x75a7e7319dbc74,0x27e77e5fb57c75,0x7d6c1668f65c76,0x1567efecd5bc77,0x356c87d4acfc78,
    0x2ae617e2f4ec79,0x77ad78c1fcac7a,0x18e5debce4bc7b,0x77aabca1af8c7c,0x656bafeae63c7d,0x3cad1535b39c7e,
    0x396d74bce8bc7f,0x159ae5d135fc80,0x666ef35f531c81,0x68ebee26ea3c82,0x3d27366fa62c83,0x27a00cf543fc84,
    0x76aeb74fac8c85,0x27eaf5c561ac86,0x1ead475729ac87,0x17606e12359c88,0x4767779a4bcc89,0x27dddd9652ec8a,
    0x666f135f531c8b,0x2f29a6ec872c8c,0x47a7fe9a4f2c8d,0x5f250cfd8c7c8e,0x2b2d766b8ecc8f,0x1f22a6e98eac90,
    0x78ab993fa26c91,0x572a1f35fe8c92,0x3d0e174fac8c93,0x776a98b1bf6c94,0x1f22feedeacc95,0x3f5bbacdbeac96,
    0x6aab38b52aec97,0x4aea47594fec98,0x29e09bbeacbc99,0x57e7dbb4ef6c9a,0x27a81e2ea56c9b,0x2b915bddbe9c9c,
    0x5eec1a5c973c9d,0x672cda3d738c9e,0x5ca718d64dcc9f,0x2761599276eca0,0x69e9df227d6ca1,0x35aaf95526aca2,
    0x3f5c766edb9ca3,0x4564e551497ca4,0x58e51af7bfeca5,0x27510f7573bca6,0x6f2c1acc5b1ca7,0x354f7ca247bca8,
    0x2ce6d772fbeca9,0x1f5b2d68b9fcaa,0x4aa7fbbb5dccab,0x2ba165d89decac,0x59a85baaf7ecad,0x279dd8a367ecae,
    0x5ee99f575efcaf,0x1ba6267679ccb0,0x5cacad5962ecb1,0x52ee85d135fcb2,0x39a7563af26cb3,0x2ce767c91eacb4,
    0x352d11e9a24cb5,0x4be857b6be2cb6,0x1ce81ca65aecb7,0x35ec47c4e81cb8,0x27279e6bf52cb9,0x66ae574fac8cba,
    0x15284fecd5acbb,0x29ea46b9d36cbc,0x2aeb8ccb37acbd,0x776b5e59e35cbe,0x3ded94afd9acbf,0x1b8f27389dbcc0,
    0x152cb9cec83cc1,0x152af9c573bcc2,0x2f1e74ed8eacc3,0x2ae9a7584fecc4,0x1f1cb8bb8d9cc5,0x17a338d567ecc6,
    0x5725deeb4eccc7,0x27dee56157dcc8,0x1d601affcbdcc9,0x175d599654ccca,0x1eab9bd56aeccb,0x178e2e9547eccc,
    0x1beb38a57f3ccd,0x2723fde364acce,0x1ca4da9b8dcccf,0x1f274669872cd0,0x1729ddeef52cd1,0x52ee25d135fcd2,
    0x3d2754e62facd3,0x67ec8634e3bcd4,0x76aed74fac8cd5,0x4d69deb963dcd6,0x6aacece926ecd7,0x7ae97cd71ebcd8,
    0x5d27f56b62ecd9,0x42ee05d135fcda,0x456b2e6ea25cdb,0x5ca5c7571d9cdc,0x15276e6dc42cdd,0x72eea5d135fcde,
    0x27e43e5fb5dcdf,0x1ba7c628936ce0,0x666f335f531ce1,0x1762bd3753ece2,0x3be774b37bece3,0x7ba6c5f89d2ce4,
    0x7bab5cc56b1ce5,0x35ddd53627bce6,0x666f535f531ce7,0x4ae707a81aece8,0x5f2c94eb852ce9,0x23edcd73258cea,
    0x7ae7fcc35eaceb,0x27e41dd634ecec,0x72af0541248ced,0x17dcae2763bcee,0x2b2d566de8acef,0x199d86b89cfcf0,
    0x6be758a37f6cf1,0x67e5bba4abccf2,0x2d60b67bfc9cf3,0x47521bd6dfacf4,0x6aa56f7acd9cf5,0x7ce67746bfacf6,
    0x38a85bba5dccf7,0x4baa4749d6ccf8,0x6bd1f597f39cf9,0x2b9d7eeadfbcfa,0x456cfa3e629cfb,0x19e0f79cea9cfc,
    0x27e5de6bf5dcfd,0x65ecda98ea5cfe,0x15a70e5cd46cff]

theorem row9_23 : row9 packed9 292 584 matches9_23 = true := by decide +kernel

end Audit43.Binary.Eight.Links
end

noncomputable section
namespace Audit43.Binary.Eight.Links
open Module Expansion Costing Twenty Nineteen Eighteen TwentyOne TwentyTwo TwentyThree Square Fixed
open scoped Classical
open Geo RowEnd Coverage Light Finset

-- LinksAll9
/-! All 24 pencils and all 1,023 hyperplanes per pencil. The conclusion is reusable at lower dimensions. -/
section
theorem matches_all9 : ∀ p ∈ pairs24,
    ∃ l, row9 packed9 p.1 p.2 l = true := by
  simp only [pairs24,List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true]
  exact ⟨
    ⟨matches9_0,row9_0⟩,
    ⟨matches9_1,row9_1⟩,
    ⟨matches9_2,row9_2⟩,
    ⟨matches9_3,row9_3⟩,
    ⟨matches9_4,row9_4⟩,
    ⟨matches9_5,row9_5⟩,
    ⟨matches9_6,row9_6⟩,
    ⟨matches9_7,row9_7⟩,
    ⟨matches9_8,row9_8⟩,
    ⟨matches9_9,row9_9⟩,
    ⟨matches9_10,row9_10⟩,
    ⟨matches9_11,row9_11⟩,
    ⟨matches9_12,row9_12⟩,
    ⟨matches9_13,row9_13⟩,
    ⟨matches9_14,row9_14⟩,
    ⟨matches9_15,row9_15⟩,
    ⟨matches9_16,row9_16⟩,
    ⟨matches9_17,row9_17⟩,
    ⟨matches9_18,row9_18⟩,
    ⟨matches9_19,row9_19⟩,
    ⟨matches9_20,row9_20⟩,
    ⟨matches9_21,row9_21⟩,
    ⟨matches9_22,row9_22⟩,
    ⟨matches9_23,row9_23⟩⟩

theorem carry9 {a b m w : ℕ} {A : Submodule F Box} {P : Submodule F Box → Prop}
    (stable : Stable P) (ready : ∀ t ∈ table9, P (zeros 3 t))
    (dim : finrank F A = 9) (cut : A = (eqn a).ker ⊓ (eqn b).ker ⊓ (eqn m).ker)
    (link : linksOK packed9 a b w = true)
    (hit : (orbit a b (w%4096)).testBit m = true) : P A := by
  simp only [linksOK,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at link
  obtain ⟨⟨⟨⟨g,h⟩,u⟩,v⟩,z⟩ := link
  obtain ⟨t,mt,eq⟩ := target9 h
  have p := ready t mt
  rw [← eq] at p
  refine carry stable p g (by omega) ?_
  intro x hx y e
  have k := kill_triple hx (by decide)
  have i : eqn a y = 0 := by rw [e,u]; exact k _
  have j : eqn b y = 0 := by rw [e,v]; exact k _
  have l : eqn (w%4096) y = 0 := by rw [e,z]; exact k _
  rw [cut]
  exact ⟨⟨LinearMap.mem_ker.mpr i,LinearMap.mem_ker.mpr j⟩,
    LinearMap.mem_ker.mpr (orbit_kill i j l hit)⟩

theorem pencils9 {P : Submodule F Box → Prop} (stable : Stable P)
    (ready : ∀ t ∈ table9, P (zeros 3 t)) :
    ∀ s ∈ pencils24, Below P 9 (s.left.ker ⊓ s.right.ker) := by
  intro s ms A sub dim
  obtain ⟨p,mp,u,v,ha,hb,na,nb,ne⟩ := pencil_pair s ms
  rw [u,v] at sub
  obtain ⟨m,hm,cut,off⟩ := extension9 ha hb na nb ne sub dim
  obtain ⟨l,h⟩ := matches_all9 p mp
  rcases row9_bit h hm with r|⟨w,g,k⟩
  · exfalso
    apply off
    intro x hx
    have z : eqn 0 x = 0 := by rw [eqn_zero]; rfl
    exact LinearMap.mem_ker.mpr
      (orbit_kill (LinearMap.mem_ker.mp hx.1) (LinearMap.mem_ker.mp hx.2) z r)
  exact carry9 stable ready dim cut g k

theorem all9 {P : Submodule F Box → Prop} (stable : Stable P)
    (ready : ∀ t ∈ table9, P (zeros 3 t)) :
    ∀ A : Submodule F Box, finrank F A = 9 → P A :=
  every_nine P stable (pencils9 stable ready)
end

-- LinksGrid
/-! Check several packed equations on a whole linear grid and test for a zero column. -/
section
def onGrid (q : Grid) (m : ℕ) : ℕ :=
  mix q.a.u q.b.u q.c.u q.d.u m ^^^
  mix q.a.v q.b.v q.c.v q.d.v (m >>> 4) ^^^
  mix q.a.w q.b.w q.c.w q.d.w (m >>> 8)

theorem onGrid_eval (q : Grid) (m k : ℕ) :
    eqn m (q.read k) = digit k (onGrid q m) := by
  change q.read k (vec m) 0 + q.read k (vec (m >>> 4)) 1 +
    q.read k (vec (m >>> 8)) 2 = _
  simp only [Grid.read,Fin.sum_univ_four,onGrid,mix,digit_xor,select_digit]
  rfl

def unionGrid (q : Grid) : ℕ := q.a.union ||| q.b.union ||| q.c.union ||| q.d.union

theorem unionGrid_zero {q : Grid} {k : ℕ} (h : q.read k = 0) : digit k (unionGrid q) = 0 := by
  have c (i : Fin 4) : digit k (q.col i).union = 0 :=
    (panel_union k _).mpr (by rw [← grid_column,h]; rfl)
  simp only [unionGrid,digit_or]
  exact ⟨⟨⟨c 0,c 1⟩,c 2⟩,c 3⟩

def ChartCheck (q : Grid) (n t d : ℕ) : Bool :=
  ((unionGrid q &&& (2^(2^d) - 1)) == ((2^(2^d)-1) ^^^ 1)) &&
  (List.range n).all (fun i => onGrid q (field t i) == 0)

theorem checked_box {q : Grid} {n t d : ℕ} (h : ChartCheck q n t d = true)
    {k : ℕ} (hk : k < 2^d) :
    q.read k ∈ zeros n t ∧ (q.read k = 0 → k = 0) := by
  obtain ⟨live,m⟩ := Bool.and_eq_true_iff.mp h
  refine ⟨zeros_iff.mpr fun i hi => ?_,fun eq => ?_⟩
  · have z := eq_of_beq ((List.all_eq_true.mp m) i (List.mem_range.mpr hi))
    rw [onGrid_eval,z,digit_zero]
  · by_contra ne
    have one : 1 < (2:ℕ)^k := Nat.one_lt_pow ne (by decide)
    have r := congrArg (fun a : ℕ => a.testBit k) (eq_of_beq live)
    simp only [Nat.testBit_and,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,
      decide_eq_true hk,Nat.testBit_lt_two_pow one,Bool.and_true,Bool.xor_false] at r
    have z := unionGrid_zero eq
    simp [digit,r] at z

/-- A closed check for two parallel lists. A successful check covers every left entry. -/
def gridPairs {X : Type} (test : ℕ → X → Bool) : List ℕ → List X → Bool
  | [], [] => true
  | a::as, x::xs => test a x && gridPairs test as xs
  | _, _ => false

theorem gridPairs_get {X : Type} {test : ℕ → X → Bool} {ts : List ℕ} {xs : List X}
    (h : gridPairs test ts xs = true) {t : ℕ} (ht : t ∈ ts) :
    ∃ x ∈ xs, test t x = true := by
  induction ts generalizing xs with
  | nil => simp at ht
  | cons u us ih =>
    cases xs with
    | nil => simp [gridPairs] at h
    | cons y ys =>
      rw [gridPairs,Bool.and_eq_true] at h
      rcases List.mem_cons.mp ht with rfl|m
      · exact ⟨y,List.mem_cons_self,h.1⟩
      obtain ⟨x,a,b⟩ := ih h.2 m
      exact ⟨x,List.mem_cons_of_mem _ a,b⟩
end

end Audit43.Binary.Eight.Links
end

-- LinksNine
/-! The two block terminals and all the priced charts satisfy their defining equations. -/
noncomputable section
namespace Audit43.Binary.Eight.Links
open Module Expansion Costing Twenty Nineteen Eighteen TwentyOne TwentyTwo TwentyThree Square Fixed
open scoped Classical
open Geo RowEnd Coverage Light Finset
open NinePrice

private theorem first_block {t : ℕ} (small : ∀ i < 3, field t i < 16) :
    ReadyNine (zeros 3 t) := by
  let g : Geo.D Block.Trip := LinearMap.proj 0
  have n : g ≠ 0 := by
    intro h
    have : (1 : F) = 0 := DFunLike.congr_fun h Block.e0
    exact one_ne_zero this
  refine .inl ⟨(Geo.post (X:=V) g).range,?_,?_,g,n,?_⟩
  · intro x m
    have z := (post_iff g x).mp m
    apply zeros_iff.mpr
    intro i hi
    have l : field t i >>> 4 = 0 := by
      rw [Nat.shiftRight_eq_div_pow]
      exact Nat.div_eq_of_lt (small i hi)
    have r : field t i >>> 8 = 0 := by
      rw [Nat.shiftRight_eq_div_pow]
      exact Nat.div_eq_of_lt ((small i hi).trans (by decide))
    have v : vec 0 = 0 := funext fun _ => digit_zero _
    change g (x (vec (field t i))) + x (vec (field t i >>> 4)) 1 +
      x (vec (field t i >>> 8)) 2 = 0
    simp [l,r,v,z]
  · rw [LinearMap.finrank_range_of_inj (post_inj g),finrank_linearMap,vdim]
    have dim := Dual.finrank_ker_add_one_of_ne_zero n
    rw [show finrank F Block.Trip = 3 by simp [Block.Trip]] at dim
    omega
  · exact fun x m => LinearMap.ext ((post_iff g x).mp m)

def matches9 (t : ℕ) (g : Grid) : Bool := ChartCheck (g.expand 1) 3 t 9

theorem chart9_terminal {t : ℕ} {g : Grid} (m : g ∈ grids) (h : matches9 t g = true) :
    ReadyNine (zeros 3 t) := by
  have both (x : Nine) : chart9 g x ∈ zeros 3 t ∧ (chart9 g x = 0 → x = 0) := by
    have j := NinePrice.key_lt x
    have v := grid_value g (w:=1) (by decide) (NinePrice.extend x)
    change (g.expand 1).read (1 * Coverage.key (Coverage.unpack (NinePrice.key x))) =
      chart9 g x at v
    rw [one_mul,Coverage.key_unpack (by omega)] at v
    rw [← v]
    obtain ⟨fit,z⟩ := checked_box h j
    exact ⟨fit,fun e => (NinePrice.unpack_key x).symm.trans
      ((congrArg NinePrice.unpack (z e)).trans NinePrice.unpack_zero)⟩
  exact .inr ⟨chart9 g,(injective_iff_map_eq_zero _).mpr fun x => (both x).2,
    fun x => (both x).1,g,m,fun _ => rfl⟩

set_option maxHeartbeats 2600000 in
set_option maxRecDepth 4096 in
theorem table9_match : gridPairs matches9 (table9.drop 2) grids = true := by
  decide +kernel

theorem terminals9 : ∀ t ∈ table9, ReadyNine (zeros 3 t) := by
  intro t m
  change t ∈ 0x4002001 :: 0x8002001 :: table9.drop 2 at m
  rcases List.mem_cons.mp m with rfl|m
  · apply first_block
    intro i hi
    interval_cases i <;> decide +kernel
  rcases List.mem_cons.mp m with rfl|m
  · apply first_block
    intro i hi
    interval_cases i <;> decide +kernel
  obtain ⟨g,hg,ok⟩ := gridPairs_get table9_match m
  exact chart9_terminal hg ok

end Audit43.Binary.Eight.Links
end

-- LatePriceRestrict
/-! A price supported on an embedded space restricts without changing any costs.
    Linear labels extend off that space, so the same Walsh bound holds. -/
noncomputable section
namespace Audit43.Binary.Eight.LatePrice
open Module Expansion Costing Twenty Nineteen Eighteen TwentyOne TwentyTwo TwentyThree Square Fixed Light Global
open scoped Classical
open Finset Geo RowEnd Coverage

variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Module F X] [Module F Y]
  {r : Y → ℕ} {j : X →ₗ[F] Y}

def names (inj : Function.Injective j) : X ↪ Y := ⟨j,inj⟩

theorem names_mem (inj : Function.Injective j) (A : Finset X) (x : X) :
    j x ∈ A.map (names inj) ↔ x ∈ A := by
  change names inj x ∈ A.map (names inj) ↔ _
  exact mem_map' _

theorem restrict_kind (inj : Function.Injective j) (A : Finset X)
    (good : Kind r (A.map (names inj))) : Kind (r ∘ j) A := by
  obtain ⟨⟨z,c⟩,d,b⟩ := good
  rw [card_map] at d
  refine ⟨⟨fun m => z ?_,?_⟩,d,fun x m => b _ ((names_mem inj A x).mpr m)⟩
  · simpa using (names_mem inj A 0).mpr m
  intro x mx y my n
  apply (names_mem inj A _).mp
  rw [map_add]
  exact c _ ((names_mem inj A _).mpr mx) _ ((names_mem inj A _).mpr my) (inj.ne n)

def pull (B : Bid r) (inj : Function.Injective j) : Bid (r ∘ j) where
  p x := B.p (j x)
  nonneg x := B.nonneg (j x)
  A := B.A.preimage (Finset.map (names inj)) (map_injective _).injOn
  z S := B.z (S.map (names inj))
  subspaces S m := restrict_kind inj S (B.subspaces _ (mem_preimage.mp m))
  good S m := B.good (S.map (names inj)) (mem_preimage.mp m)

structure Supported (B : Bid r) (j : X →ₗ[F] Y) : Prop where
  pts : ∀ y ∉ Set.range j, B.p y = 0
  sets : ∀ S ∈ B.A, ∀ y ∈ S, y ∈ Set.range j

variable {B : Bid r} (h : Supported B j)
include h

theorem Supported.sum_sets (inj : Function.Injective j) (f : Finset Y → ℤ) :
    (∑ A ∈ (pull B inj).A, f (A.map (names inj))) = ∑ S ∈ B.A, f S := by
  refine sum_preimage _ B.A (map_injective (names inj)).injOn f ?_
  intro S m n
  exfalso
  apply n
  refine ⟨S.preimage j inj.injOn,?_⟩
  ext y
  constructor
  · intro a
    obtain ⟨x,t,rfl⟩ := mem_map.mp a
    exact mem_preimage.mp t
  intro a
  obtain ⟨x,rfl⟩ := h.sets S m y a
  exact mem_map.mpr ⟨x,mem_preimage.mpr a,rfl⟩

theorem Supported.at_point (inj : Function.Injective j) (x : X) :
    (pull B inj).total x = B.total (j x) := by
  unfold Bid.total FourSpace.load
  rw [← h.sum_sets inj (fun S => if j x ∈ S then B.z S else 0)]
  congr 1
  apply sum_congr rfl
  intro A _
  simp only [names_mem]
  rfl

theorem Supported.zero (y : Y) (n : y ∉ Set.range j) : B.total y = 0 := by
  unfold Bid.total FourSpace.load
  rw [h.pts _ n,zero_add]
  exact sum_eq_zero fun S m => ite_eq_right (fun a => n (h.sets S m y a))

variable [Fintype X] [Fintype Y]

theorem Supported.total (inj : Function.Injective j) :
    ∑ x, (pull B inj).total x = ∑ y, B.total y :=
  Fintype.sum_of_injective j inj _ _ h.zero (h.at_point inj)

theorem Supported.walsh (inj : Function.Injective j) {L : ℤ}
    (low : ∀ l, L ≤ Eight.walsh B.total l) :
    ∀ l, L ≤ Eight.walsh (pull B inj).total l := by
  obtain ⟨g,e⟩ := j.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr inj)
  intro l
  refine (low (l.comp g)).trans_eq (Eq.symm ?_)
  unfold Eight.walsh
  apply Fintype.sum_of_injective j inj
  · intro y n
    rw [h.zero y n,zero_mul]
  intro x
  have a : g (j x) = x := LinearMap.congr_fun e x
  rw [h.at_point inj,LinearMap.comp_apply,a]

theorem Supported.demand (inj : Function.Injective j) (a : ℕ → ℤ) (d : ℤ) :
    (pull B inj).demand a d = B.demand a d := by
  unfold Bid.demand
  rw [← h.sum_sets inj (fun S => B.z S * due S.card)]
  simp only [card_map]
  have t : (∑ x, (pull B inj).p x * a ((r ∘ j) x)) = ∑ y, B.p y * a (r y) := by
    refine Fintype.sum_of_injective j inj _ _ ?_ ?_
    · intro y n
      rw [h.pts y n,zero_mul]
    exact fun _ => rfl
  rw [t]
  rfl

theorem Supported.excess (inj : Function.Injective j) {t : ℤ} (ht : 0 ≤ t) :
    Global.excess (r ∘ j) (pull B inj).p t = Global.excess r B.p t := by
  unfold Global.excess
  refine Fintype.sum_of_injective j inj _ _ ?_ ?_
  · intro y n
    rw [h.pts y n]
    split <;> omega
  exact fun _ => rfl

theorem Supported.restrict_bid (inj : Function.Injective j) (L t z peak : ℤ)
    (low : ∀ l, Eight.walsh B.total l ≥ L)
    (ht : 0 ≤ t) (hz : 0 ≤ z) (hp : 0 ≤ peak) (lim : ∀ y, 2 ≤ r y → B.p y ≤ peak)
    (gap : 29*((∑ y, B.total y)-L) < 4*B.demand (target 7) (25*t + 2*Global.excess r B.p t))
    (gap' : 28*((∑ y, B.total y)-L) < 4*B.demand (target 8) (40*z + 2*Global.excess r B.p z + peak)) :
    SevenBid (r ∘ j) := by
  refine ⟨pull B inj,L,t,z,peak,h.walsh inj low,ht,hz,hp,fun x => lim (j x),?_,?_⟩
  · rw [h.total inj,h.demand inj,h.excess inj ht]
    exact gap
  rw [h.total inj,h.demand inj,h.excess inj hz]
  exact gap'

end Audit43.Binary.Eight.LatePrice
end

-- OctPriceDefs
/-! Compact storage of the eight-coordinate prices. Decoding only supplies data.
    All masks, weights and claimed bounds are independently tested. -/
noncomputable section
namespace Audit43.Binary.Eight.OctPrice
open Module Expansion Costing Twenty Nineteen Eighteen TwentyOne TwentyTwo TwentyThree Square Fixed Light
open scoped Classical
open Finset Geo RowEnd NinePrice
open Coverage (Grid Panel high low)

structure Entry where
  g : Grid
  mode : ℕ

def short (o : Offer) : Bool :=
  o.layers.all (fun m => decide (m < 2^16384)) &&
    o.pieces.all (fun s => s.xs.all (fun i => decide (i < 256)))

def price (h l : ℕ) (o : Offer) (k : ℕ) (scale : ℤ) : ℤ :=
  (o.layers.map (cost11 h l)).sum - scale * (o.layers.map (loss h l k)).sum +
    (o.pieces.map Piece.cost).sum

def extra (i : ℕ) : Bool := i == 1 || i == 257

def passes (e : Entry) (o : Offer) (B b : ℕ) : Bool :=
  let h := high (e.g.expand 64).row
  let l := low (e.g.expand 64).row
  let D := if e.mode = 2 then price h l o 1 11 else price h l o 11 2
  short o && o.ok h l && o.floor B &&
    (if e.mode = 1 then decide (b ≤ B) && exceptAt o b extra else b == B) &&
    decide (31*(o.total+B) - 29*((B:ℤ)-b) < 4*D) &&
    decide (30*(o.total+B) - 29*((B:ℤ)-b) < 4*price h l o 14 2)

/-- Little-endian bit fields. The first 96 bits store the 12 forms by columns,
    followed by the mode byte, two 12-bit bounds and the list lengths. -/
def read (v i n : ℕ) : ℕ := (v >>> i) &&& (2^n-1)

def panel (v i : ℕ) : Panel := ⟨read v i 8, read v (i+8) 8, read v (i+16) 8⟩

def entry (v : ℕ) : Entry :=
  ⟨⟨panel v 0,panel v 24,panel v 48,panel v 72⟩,read v 96 8⟩

/-- Each ruling starts with the size and weight in two nibbles, then its point bytes. -/
def pieces : ℕ → ℕ → List Piece
  | 0, _ => []
  | n+1, v =>
    let k := read v 0 4
    ⟨read v 4 4,(List.range k).map (fun i => read v (8*(i+1)) 8)⟩ ::
      pieces n (v >>> (8*(k+1)))

def offer (v : ℕ) : Offer :=
  let k := read v 128 4
  let u := v >>> 140
  ⟨(List.range k).map (fun i => expand 9 (read u (256*i) 256)),
    pieces (read v 132 8) (u >>> (256*k))⟩

def verify (v : ℕ) := passes (entry v) (offer v) (read v 104 12) (read v 116 12)

end Audit43.Binary.Eight.OctPrice
end

noncomputable section
namespace Audit43.Binary.Eight.OctPrice
open Module Expansion Costing Twenty Nineteen Eighteen TwentyOne TwentyTwo TwentyThree Square Fixed Light
open scoped Classical
open Finset Geo RowEnd
open Coverage (Grid high low digit digit_nul digit_xor digit_zero)
open NinePrice (Nine bid combined Offer Piece)
open LatePrice (Supported pull)

-- OctPriceIndex
/-! Eight coordinates embedded by padding the last bit with zero. -/
section
abbrev Oct := Fin 8 → F

def unpack (m : ℕ) : Oct := fun i => digit i.val m

theorem unpack_xor (m n : ℕ) : unpack (m ^^^ n) = unpack m + unpack n :=
  funext fun i => digit_xor i.val m n

theorem unpack_zero : unpack 0 = 0 := funext fun i => digit_zero i.val

theorem unpack_inj {m n : ℕ} (hm : m < 256) (hn : n < 256) (h : unpack m = unpack n) :
    m = n := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 8
  · have e : digit i m = digit i n := congrFun h ⟨i,hi⟩
    unfold digit at e
    cases r : m.testBit i <;> cases s : n.testBit i <;> simp_all only [Bool.false_eq_true,
      ite_true,ite_false,zero_ne_one,one_ne_zero]
  have d : 256 ≤ 2^i := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (show 8 ≤ i by omega)
  rw [Nat.testBit_lt_two_pow (hm.trans_le d),Nat.testBit_lt_two_pow (hn.trans_le d)]

def octOrder : Fin 256 ≃ Oct :=
  Equiv.ofBijective (fun t => unpack t.val) ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨fun i j h => Fin.ext (unpack_inj i.isLt j.isLt h),by rw [cardF Oct,finrank_pi]; simp⟩)

def key (t : Oct) := (octOrder.symm t).val

theorem key_lt (t : Oct) : key t < 256 := (octOrder.symm t).isLt

theorem unpack_key (t : Oct) : unpack (key t) = t := octOrder.apply_symm_apply t

theorem key_unpack {m : ℕ} (hm : m < 256) : key (unpack m) = m :=
  unpack_inj (key_lt _) hm (unpack_key _)

theorem key_zero : key 0 = 0 := unpack_inj (key_lt _) (by decide)
  ((unpack_key _).trans unpack_zero.symm)

theorem key_add (s t : Oct) : key (s+t) = key s ^^^ key t :=
  unpack_inj (key_lt _) (Nat.xor_lt_two_pow (key_lt s) (key_lt t) (n:=8))
    (by rw [unpack_key,unpack_xor,unpack_key,unpack_key])

def embed : Oct →ₗ[F] Nine where
  toFun x := NinePrice.unpack (key x)
  map_add' x y := by rw [key_add,NinePrice.unpack_xor]
  map_smul' r x := by
    rcases binary_scalar r with rfl|rfl <;> simp [key_zero,NinePrice.unpack_zero]

theorem key_embed (x : Oct) : NinePrice.key (embed x) = key x :=
  NinePrice.key_unpack ((key_lt x).trans (by decide))

theorem embed_injective : Function.Injective embed := by
  intro x y eq
  have t := congrArg NinePrice.key eq
  rw [key_embed,key_embed] at t
  simpa only [unpack_key] using congrArg unpack t

theorem embed_range (x : Nine) (b : NinePrice.key x < 256) : x ∈ Set.range embed := by
  refine ⟨unpack (NinePrice.key x),?_⟩
  change NinePrice.unpack (key (unpack (NinePrice.key x))) = x
  rw [key_unpack b,NinePrice.unpack_key]

def chart8 (g : Grid) : Oct →ₗ[F] Coverage.Box := (NinePrice.chart9 g).comp embed

theorem chart8_at (g : Grid) (x : Oct) :
    chart8 g x = g.chart (Coverage.unpack (key x)) := by
  change g.chart (Coverage.unpack (NinePrice.key (embed x))) = _
  rw [key_embed]

theorem ranks_eight (g : Grid) :
    (fun x => rho (chart8 g x)) =
      NinePrice.rank (high (g.expand 64).row) (low (g.expand 64).row) ∘ embed := by
  rw [← NinePrice.ranks_eq]
  rfl

set_option exponentiation.threshold 16384 in
theorem supported {h l : ℕ} {o : Offer} (p : o.ok h l = true)
    (small : short o = true) : Supported (bid p) embed := by
  simp only [short,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at small
  constructor
  · intro y n
    have d : 256 ≤ NinePrice.key y := Nat.le_of_not_lt (fun a => n (embed_range _ a))
    have b : 16384 ≤ 64*Eight.NinePrice.key y := by omega
    change combined o.layers y = 0
    apply List.sum_eq_zero
    intro q m
    obtain ⟨t,z,rfl⟩ := List.mem_map.mp m
    have miss := Nat.testBit_lt_two_pow
      ((small.1 t z).trans_le (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) b))
    simp [NinePrice.point,NinePrice.mem_points,miss]
  intro S m y a
  change S ∈ NinePrice.parts o.pieces at m
  obtain ⟨s,t,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp m)
  exact embed_range _ (small.2 _ t _ ((Piece.mem ((Offer.props p).1 s t) y).mp a))

def axis : Submodule F Oct := (LinearMap.proj (0 : Fin 8) : D Oct).ker

theorem axis_dim : finrank F axis = 7 := by
  let t := (LinearMap.proj (0 : Fin 8) : D Oct)
  have onto : Function.Surjective t := fun x => ⟨fun _ => x,rfl⟩
  have d := t.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr onto,finrank_top,finrank_self,finrank_pi,Fintype.card_fin] at d
  change finrank F t.ker = 7
  omega

def axisSet : Finset Oct := univ.filter (fun x => x ∈ axis)

theorem extra_idle (k : ℕ) (h : extra k = true) :
    idle axisSet ((NinePrice.frequency (NinePrice.unpack k)).comp embed) := by
  intro x m
  have z : x 0 = 0 := (mem_filter.mp m).2
  have d : digit 0 (key x) = 0 := by
    change unpack (key x) 0 = 0
    rw [unpack_key,z]
  have t : digit 8 (key x) = 0 := (digit_nul _ _).mp (Nat.testBit_lt_two_pow (key_lt x))
  rw [LinearMap.comp_apply,NinePrice.frequency_eval]
  simp only [extra,Bool.or_eq_true,beq_iff_eq] at h
  rcases h with rfl | rfl <;> apply sum_eq_zero <;> intro i _ <;> fin_cases i <;>
    first | exact mul_eq_zero_of_left (by decide) _
          | exact mul_eq_zero_of_right _ d
          | exact mul_eq_zero_of_right _ t
end

-- OctPriceUse
/-! Carry the packed lower bound through the embedding and distinguish the one-coordinate exception. -/
section
variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Module F X] [Module F Y]
  {r : Y → ℕ} {j : X →ₗ[F] Y} {I : Type} [Fintype I]

theorem pull_cap (B : Bid r) (inj : Function.Injective j) {k : ℕ} {D : ℤ}
    (u : Cap B.p (fun y => r y = 3) k D) :
    Cap (pull B inj).p (fun x => (r ∘ j) x = 3) k D := by
  intro A sub size
  have h (y) (m : y ∈ A.map (LatePrice.names inj)) : r y = 3 := by
    obtain ⟨x,a,rfl⟩ := mem_map.mp m
    exact sub x a
  have w := u _ h (by rwa [card_map])
  rw [sum_map] at w
  exact w

variable {o : Offer} {h l b : ℕ}

theorem strong (p : o.ok h l = true) (small : short o = true)
    (v : NinePrice.exceptAt o b extra = true) (L : D Oct) (n : ¬ idle axisSet L) :
    -(b:ℤ) ≤ walsh (pull (bid p) embed_injective).total L := by
  obtain ⟨g,e⟩ := embed.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr embed_injective)
  obtain ⟨x,hx⟩ := NinePrice.frequency_all (L.comp g)
  let k := NinePrice.key x
  have eq : NinePrice.frequency (NinePrice.unpack k) = L.comp g := by
    rw [hx,show k = NinePrice.key x from rfl,NinePrice.unpack_key]
  have ext (y) : NinePrice.frequency (NinePrice.unpack k) (embed y) = L y := by
    rw [eq,LinearMap.comp_apply,show g (embed y) = y from LinearMap.congr_fun e y]
  have good : extra k ≠ true := by
    intro a
    apply n
    intro y m
    rw [← ext y]
    exact extra_idle k a y m
  refine (NinePrice.except_ok p v k (NinePrice.key_lt x) good).trans_eq (Eq.symm ?_)
  unfold walsh
  apply Fintype.sum_of_injective embed embed_injective
  · intro y ny
    rw [(supported p small).zero y ny,zero_mul]
  intro y
  rw [(supported p small).at_point embed_injective,ext y]

theorem demand (p : o.ok h l = true) (k : ℕ) (scale : ℤ) :
    (bid p).demand laterBase (scale*(o.layers.map (NinePrice.loss h l k)).sum) =
      price h l o k scale := by
  unfold Bid.demand price
  rw [NinePrice.combined_cost _ _ _ (NinePrice.point11 h l),← NinePrice.fees_cost p]
  rfl

theorem contradiction_of_price (p : o.ok h l = true) (small : short o = true)
    {B N k mode : ℕ} {scale : ℤ} (v : o.floor B = true)
    (special : (if mode = 1 then decide (b ≤ B) && NinePrice.exceptAt o b extra else b == B) = true)
    {f : Oct →ₗ[F] (I → F)} {s : Finset I} (size : s.card + 1 ≤ N)
    (fit : ∀ x, onSet s (f x)) (block : mode = 1 → 29 ≤ (active s f axisSet).card)
    (pay : Prices (NinePrice.rank h l ∘ embed) laterBase k scale (Fixed.half f))
    (gap : (N:ℤ)*(o.total+B) - 29*((B:ℤ)-b) < 4*price h l o k scale) : False := by
  have support := supported p small
  have low := support.walsh embed_injective (NinePrice.floor_all p v)
  have cap := pull_cap (bid p) embed_injective (NinePrice.combined_cap h l k o.layers)
  by_cases e : mode = 1
  · rw [ite_eq_left e,Bool.and_eq_true,decide_eq_true_eq] at special
    have lo : -(B:ℤ) ≤ -(b:ℤ) := by omega
    have z := pay.large_block _ cap fit N 29 size axisSet (block e) _ _
      lo low (strong p small special.2)
    rw [support.total embed_injective,← NinePrice.total_eq p,support.demand embed_injective,
      demand p,sub_neg_eq_add,neg_sub_neg] at z
    exact (not_lt_of_ge z) gap
  rw [ite_eq_right e,beq_iff_eq] at special
  have z := pay.basic _ cap s fit N size _ low
  rw [support.total embed_injective,← NinePrice.total_eq p,support.demand embed_injective,
    demand p,sub_neg_eq_add] at z
  rw [special,sub_self,mul_zero,sub_zero] at gap
  exact (not_lt_of_ge z) gap

def Impossible (r : Oct → ℕ) (mode N k : ℕ) (common : Bool) : Prop :=
  ∀ (I : Type) [Fintype I] (f : Oct →ₗ[F] (I → F)) (s : Finset I),
    s.card + 1 ≤ N → (∀ x, onSet s (f x)) →
    (mode = 1 → 29 ≤ (active s f axisSet).card) →
    Prices r laterBase k 2 (Fixed.half f) →
    (common = true → mode = 2 → Prices r laterBase 1 11 (Fixed.half f)) → False

def Ready (e : Entry) : Prop :=
  Impossible (fun x => rho (chart8 e.g x)) e.mode 31 11 true ∧
  Impossible (fun x => rho (chart8 e.g x)) e.mode 30 14 false

theorem direct (e : Entry) (o : Offer) (B b : ℕ) (v : passes e o B b = true) :
    Ready e := by
  simp only [passes,Bool.and_eq_true,decide_eq_true_eq,and_assoc] at v
  obtain ⟨small,p,fl,aux,a,d⟩ := v
  unfold Ready
  rw [ranks_eight]
  constructor
  · intro I inst f s size fit block pay kernel
    by_cases m : e.mode = 2
    · rw [ite_eq_left m] at a
      exact contradiction_of_price p small fl aux size fit block (kernel rfl m) a
    rw [ite_eq_right m] at a
    exact contradiction_of_price p small fl aux size fit block pay a
  intro I inst f s size fit block pay _
  exact contradiction_of_price p small fl aux size fit block pay d
end

-- OctPriceTransport
/-! An inverse equivalence transports an entire bid, including the ruling charges. -/
section
variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Module F X] [Module F Y]
    [Fintype X] [Fintype Y] {r : Y → ℕ} {I : Type} [Fintype I]
    {c : M →ₗ[F] (I → F)} {f : Y →ₗ[F] (I → F)} {s : Finset I}
    {base : ℕ → ℤ} {k N : ℕ} {scale : ℤ}

theorem move_prices (e : X ≃ₗ[F] Y) (pay : Prices r base k scale (Fixed.half f)) :
    Prices (r ∘ e) base k scale (Fixed.half (f.comp e.toLinearMap)) := by
  let j := e.symm.toLinearMap
  have inj : Function.Injective j := e.symm.injective
  have hr : ((r ∘ e) ∘ j) = r := by
    funext y
    exact congrArg r (e.apply_symm_apply y)
  have hp : Prices ((r ∘ e) ∘ j) base k scale (Fixed.half f) := by rw [hr]; exact pay
  intro B D cap
  have sup : Supported B j := by
    have full (x) : x ∈ Set.range j := ⟨e x,e.symm_apply_apply x⟩
    exact ⟨fun x n => (n (full x)).elim, fun _ _ x _ => full x⟩
  have q := hp (pull B inj) D (pull_cap B inj cap)
  rw [sup.demand inj] at q
  refine q.trans_eq ?_
  rw [← Equiv.sum_comp e.toEquiv (fun y => (pull B inj).total y * Fixed.half f y)]
  apply sum_congr rfl
  intro x _
  rw [sup.at_point inj,show j (e.toEquiv x) = x from e.symm_apply_apply x]
  rfl

theorem active_iff (T : Finset X) (g : X →ₗ[F] (I → F)) (i : Option s) :
    i ∈ Light.active s g T ↔ ¬ ∀ x ∈ T, Coverage.label s g i x = 0 :=
  ⟨fun h => (mem_filter.mp h).2,fun n => mem_filter.mpr ⟨mem_univ _,n⟩⟩

variable {j : Oct →ₗ[F] M} {H : Space} [Fintype H]

theorem block_transfer (block : BlockSeven c s H)
    (inj : Function.Injective j) (sub : ∀ x, j x ∈ H) (ht : height (axis.map j) ≤ 2) :
    29 ≤ (active s (c.comp j) axisSet).card := by
  have inc : axis.map j ≤ H := by
    rintro _ ⟨x,_,rfl⟩
    exact sub x
  have d : finrank F (axis.map j) = 7 := by
    rw [← (Submodule.equivMapOfInjective j inj axis).finrank_eq,axis_dim]
  refine (block _ inc d ht).trans (card_le_card ?_)
  intro i m
  rw [active_iff] at m ⊢
  intro kill
  apply m
  intro x t
  rw [inSpace,mem_filter] at t
  obtain ⟨y,a,b⟩ := t.2
  have z := kill y (by rw [axisSet,mem_filter]; exact ⟨mem_univ _,a⟩)
  have eq : x = ⟨j y,sub y⟩ := Subtype.ext b.symm
  rw [eq]
  cases i <;> exact z
end

end Audit43.Binary.Eight.OctPrice
end

noncomputable section
namespace Audit43.Binary.Eight.OctPrice
open Coverage Geo

-- OctPriceData0
section
set_option maxHeartbeats 14000000
set_option maxRecDepth 4096

def words0 : List ℕ := [
  0xeeccaa8866442217f0e0d0c0b0a09080706050403020103f0e0c0a080604021788800823a8a82828a8a88888a8a8a0a0a8a80000a8a82828a8a88888a8a8a0a0a8a8000004100700700800801400400200200100000,
  0xeeccaa8866442217f0e0d0c0b0a09080706050403020104f0e0c0a0806040217f0807013d0805013b0803013908010132a2aaaaa8a8aaaaaa2a2aaaaa8a801002a2aaaaa8a8aaaaaa2a2aaaaa8a8010007100c00c00800801400400200200100100,
  0x7e6c5a4836241217f0e0d0c0b0a09080706050403020104f0e0c0a08060402172aa88aa8a2a8a8a8aa28aa88aaa000002aa88aa8a2a8a8a8aa28aa88aaa0000003100a00a00800001400800200400100200,
  0xfed8b6906e482617e0c0a080604020171a1812100a080217fe906e13e0806013d8904813c0804013b6902613a0802013908010431a100a1318100813121002132aa82aa8a8a8a8a8aa28aa28a0a0a0a02aa82aa8a8a8a8a8aa28aa28a0a0a0a02aa82aa8a9a8a8a9aa28aa28a0a0a0a02aa82aa8a8a8a9a9aa28aa28a1a0a1a00d200e06e01801001400800200400040200,
  0xfed8b6906e482617e0c0a080604020171a1812100a080217fe906e13e0806013d8904813c0804013b6902613a0802013908010131a100a1318100813121002138aa88aa8a2a8a2a8aa88aa880a000a008aa88aa8a2a8a2a8aa88aa880a000a000d100901d01801001400800200400050200,
  0xfedab6926c482417e0c0a080604020170e0c0a0806040217e0806013c0804013a08020132aa88aa8a2a8a8a8aa28aa88aaa000012aa88aa8a2a8a8a8aa28aa88aaa0000006100703501801001400800200400100200,
  0xcfccc3c00f0c03178a8882800a0802174544414005040117f0e0d0c0b0a09080706050403020101fc0804043cfc00f13ccc00c138a800a13888008134540051344400413c3c0031382800213414001136ac06ac06ac000006ac06ac06ac000006ac06ac06ac000006ac06ac06ac000006ac06ac06ac000006ac06ac06ac000006ac06ac06ac000006ac06ac06ac000000e200d00d00800802400401200000100000,
  0x8a8882800a080217f0e0d0c0b0a09080706050403020101fc0a06013cc884413e0a04013c0804013e0c0201360402013ccc00c1388800813444004130c0804134040404040400100404040404040000040404040404001004040404040400000eaea4ce7eaea2323eaeac46feaeaaaaaeaeae64deaea8989eaea6ec5eaea00000c200a00a00800802400401200100100000,
  0x8a8882800a080217f0e0d0c0b0a09080706050403020101fc0a06013e0a04013c0804013e0c02013a0802013604020138880081382800213eae0ca60eae06064eae00ba0eae0a0a0eae06ac0eae0c0c4eae0ab00eae000000a100a00a00800802400001200400100000,
  0xf0e0d0c0b0a09080706050403020103fc0b07013c0a06023e0806013c0905013f0b04013e0a04023d0904013c0804053f0c0301370403013ac882413e0c0202360402023d0c0101350401013888008530c0804130000000400004040000040440000000000000004000040400000404400000000a2a802aca2a86060a2a8c26ca2a8a0a0a2a8a20ca2a8c0c0a2a862cca2a80000e2ec02ace2ec6060e2ecc26ce2eca0a0e2eca20ce2ecc0c0e2ec62cce2ec0000e2ec06ace2ec6060e2ecc66ce2eca0a0e2eca60ce2ecc0c0e2ec66cce2ec0000e2ec06ace2ec6062e2ecc66ce2eca8a2e2eca60ce2ecc8c0e2ec66cce2ec0000e6ed5ffee6ed7876e6edce7ee6edf9f6e6edff5ee6edd8d6e6ed7ecee6ed494612603003000800802400201200400100000,
  0xd8904813c0804013d8c0181390801013484008131810081306caac6060606060c60a6ca0a0a0a0a0a66a0cc0c0c0c0c066aacc000000000006100600600801002400801200400000000,
  0xe0c0a08060402027c0a06013e0806023e0a04013c0804023e0c02013a080202360402013908010430440044040404040440044000000000004400440404040404400440000000000064a0c40424a4840460a4c00020a0800064a0c40424a4840460a4c00020a0800a6eaace0e2eae8e0e6aaeca0a2aba8a0a6eaace0e2eae8e0e6aaeca0a2aba8a009300e00e00801002400801200400010000,
  0xdbd8c3c01b18031792908280121002174948414009080117e0c0a08060402027c0a06013e0806013e0a04013c0804053e0c02013a080201360402013dbc01b13d8c0181392801213908010134940091348400813c3c003138280021341400113060a0c0000000000060a0c0000000000060a0c0000000000060a0c0000000000e6eaece0e0e0e0e0e6eaece0e0e0e0e0e6eaece0e0e0e0e0e6eaece0e0e0e0e0e6eaece0e0e1e1e0e6eaece0e1e0e1e0e6eaece0e1e1e0e0e6eaece0e0e0e0e014301301300801002400801200400040000,
  0xe0c0a08060402017c0a06013d8904813e0a04013e0c0201360402013d8c01813484008131810081342cae860626a6860c24a68e0e2eae8e1e26a48c0c2cac8c062eac840424a484009100800800801002400801200400050000,
  0x9290828012100217e0c0a08060402027c0a06023e0a04023c0804023e0c02023a08020136040202390801023e6caec60e660ec60e60beca0e6a0eca0e66aecc0e6c0ecc0e6abec00e600ec00e6cfec64e660ec61e60beca0e6a5eca0e66fecc4e6c0ecc1e6abec00e605ec0009201801800801002400801200400080000,
  0xe0c0a08060402017c0a06013e0a04013c0804023e0c02013604020139080102326ca2cc062c860c066ca6cc022c820c126ca2cc062c860c066ca6cc022c820c0071008008008010024008012004000a0000,
  0xdbd8c3c01b18031792908280121002174948414009080117c0804033d8c01813908010134840081318100833060a0c0060606060060a0c00a0a0a0a0060a0c00c0c0c0c0060a0c0000000000e6eaece060606060e6eaece0a0a0a0a0e6eaece0c0c0c0c0e6eaece00000000008201001000801002400801000400200000,
  0xe0c0a080604020271c1814100c080417c0a06013e0806023d8904843e0a04013c0804033e0c02013a080202360402013d8c01823908010431c100c13484008231410041340404040424a484040404040020a080040404040424a484040404040020a0800424a4840424a4840424a4840020a0800424a4840424a4840424a4840020a0800e6eaece042cae860e6eaece0820a28a0e6eaece0e26a48c0e6eaece022aa8800e6eaece042cae860e6eaece0830b29a0e6eaece0e26a48c0e6eaece023aa8900e7eaede157defc74e7eaede1931b39b0e7eaede1f67e5dd4e7eaede123ab89000f501f01f00801002400801010400200000,
  0x9290828012100217e0c0a08060402027c0a06023e0a04023c0804023e0c0202360402023908010330000000000000000000000000400040000000000000000000000000004000400a6a0aca00660ac60a6a0aca0c6a06ca0a6a0aca0a6c00cc0a6a0aca06600cc00e6e0ece00660ac61e6e0ece0c6a06ca0e6e0ece0a6c00cc1e6e0ece06600cc0008301201200801002400801080400200000,
  0xe0c0a08060402027c0a06013e0a04013c0804023e0c0201360402013908010530208040042e86060020804008228a0a002080400e248c0c00208040022880000424a4c4042e86060424a4c408229a0a0424a4c40e248c0c0424a4c4022890000e6eaece042e86060e6eaece08229a0a0e6eaece0e248c0c0e6eaece022890000073015015008010024008010a0400200000,
  0x9290828012100217e0c0a080604020271c1814100c080437e0806023c0804013a0802023908212139080105318140c231c140823181008431c1804230c08042392900213464a4c40460a4c00464a4c40a0a0a0a0464a4c40460a4c00464a4c4000000000e6eaece0c60a6ca0e6eaece0a0a0a0a0e6eaece066aacc00e6eaece000000000e6eaece0c60a6ca0e6eaece0a0a0a0a0e6eaece066aacc00e6eaece000000000e6eaece0c60a6ca0e6eaece0aca0a6aae6eaece066aacc00e6eaece0a0a0a0a00e402802800801002000801400400200000,
  0xe0c0a080604020171c1814100c080417e0806023d4904413c0804023a08020239080102318140c131c140813181008231c1804130c080413060a0c0006caac60060a0c0000000000060a0c00a66a0cc0060a0c0040404040e6eaece006caac60e6eaece020212020e6eaece0a66a0cc0e6eaece0c0c0c0c0e6eaece006caac70e6eaece020612060e6eaece0a67a0cc0e6eaece0c0c0c0c00c301f01f00801002020801400400200000,
  0x9290828012100217e0c0a08060402027e0806023c0804023a0802023908212139080102318100833929002130000000000400040000000002060206000000000004000400000000080c080c0a6eaace0064a0c40a6eaace060606060a6eaace0064a0c40a6eaace0c1c0c1c0a6eaace006caac60a6eaace060606060a6eaace0a66a0cc0a6eaace0c1c1c1c009301701700801002040801400400200000,
  0xe0c0a08060402027e0806013dc904c23c0804013a0802013908010331810085300400040460a4c0000400040a0a0a0a000400040460a4c000040004001000100e6eaece0c60a7ca0e6eaece0a0a0a0a0e6eaece076aacc00e6eaece001000100e6eaece0c60a7ca0e6eaece0a0a0a0a0e6eaece076aacc00e6eaece00100010007301901900801002060801400400200000,
  0xe0c0a08060402047e0806033dc984433c0804013a08020330c08043300000000000000000000000000000000000000000040000000000000004000000000000000000000000000000100000000000000004000000000000000400100024a080004ca6c80024a08002160a020024a0800a66a8400024a0800c0c00100264a8c0006ca6ca0264a8c006160a0a0264a8c00a66acc00264a8c00c0c1010066eacce006ca6ca066eacce06160a0a066eacce0a66acc0066eacce0c0c10100e6eaece006ca6ca0e6eaece06160a0a0e6eaece0a66acc00e6eaece0c0c1010006602402400801002100801400400200000,
  0xf0e0d0c0b0a09080706050403020101f000000000000100000000000000001000000000000000010000000000000111000000000000010000000000000000100000000000000001000000000000011106ee6aeaeccee7666e66eeaeacceeabaae66eaeaeeeccccdc6ee6eaeaeecc11107ff6bfbeddfe7776f77efbfaddfebbbaf77ebfbeffdcdddc7ff6fbfaffdc111001400f00f00800802400401200200100100,
  0x8a8882800a080217f0e0d0c0b0a09080706050403020102ff0807013d0805013c0804013b0803013ac882423a080201390801013aca00c1388820a138a82081388800823242004130c0804238a8802130a0802134040404040404040404000004040000040404040404040404040000040400000ca6aeaeae8e262624aeaaaaae0eaabaa6acaeaeae2e8c8c8ea4aaaaaeae00100ca6aeaebe8e266664aeaabaae0eaabab6acaeaebe2e8ccccea4aabaaeae0010011301801800800802400001200400100100,
  0xf0e0d0c0b0a09080706050403020101fac882413aca00c1388800813242004130c080413000000000000000100001000000001000000000000000001000000100000111040e00001404a2223c06010004842abaae04000014a40888960c00010424811104eefaeafe4ef6363ce6ffeeeece7ababee4faeafeee5c9c96ecfeefee6ed11104eefbfbfe4ef7373ce6ffeefece7ababee4fbfbfeee5d9d96ecfeeffe6ed111006401a01a00800802400201200400100100,
  0xf0e0d0c0b0a09080706050403020101fc0b07013c0905013c0804013f0c03013704030136c482413d0c01013504010136c600c1348400813242004130c0804134440004044404040444040004440000144400040444041404440400044400100ee6aaaeaeee262626eeaeaaae6eaaaab4ecaaaeae4e8c9c8ce4aeaaaece00100ee6baeebeee362636eebeeabe6ebaaab4ecbbeebe4e9c9c9ce4beebbece11110ee6baefbeee376776eebfeabe6ebaeab5fdbbefbf5f9dddddf5bfebbfdf115100d401f01f00800002400801200400100100,
  0x10000000000000000000000000000000000010000000000010000000000000001010100000000010100007eebee7be7ebeee3ee7b7eebeee3e7ebee7b7eebddd1d5d97eebee7bd5d9ddd000300300300801002400801200400020100,
  0xe0c0a08060402017c0a06013d8904823e0a04013c0804013e0c0201360402013d8c0182390801013484008231810082340404040404140404040404040404040404040404041404040404040404040404acaea6ae2e3e2e2ca4a6aeaeaeaeaeaea6a4acae8e9e8e86aeaca4ae0e0e0e00b200b00b00801002400801200400040100,
  0xe0c0a08060402017c0a06013e0806013d8904823e0a04013c0804013e0c02013a080201360402013d8c0181390801023484008131810082304400440444044404400440004010400044004404440444044004400040104008ecaaeea666a6e62ce8aeeaaaea3a6abaeea8ecaece0e4e8eeaace8a24292c208fcaafeb676b6f63cf8aefabafa3a7abafea8fcbede1e5e9efaacf8b25292d200d301401400801002400801200400060100,
  0x9290828012100217e0c0a08060402017c0a06013e0a04013c0804023b4902433e0c02013a080201360402013b4a0143390821213928210139080102324200433141004339290021312100213000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000004eaaeeaae422ee22ceaa6eaaecabe6abeeaa4eaaee88e4886eaaceaae601ec004eeaeeebe462ee62ceaa6eaaecabe6abeeea4eebeec8e4c86eaaceaae601ec005feeffeff562ff63dfef7feffdeff7efffee5fefffc8f5c97fefdfeff745fd4411501a01a00801002400801200400080100,
  0xe0c0a08060402017c0a06013e0806013e0a04013c0804013b4902413e0c0201360402013b4a01413908010132420041314100413000000000000000000000000000100000000000000000000000000000001000004c02440406b4263445064c088638a6a244004c0ca41c84964c04450025900508eeaae6b60eb62e3ce7aeeeba8e3aaebae6a8eebeac1e8c9eeeace7b22d920d00c3011011008010024008012004000a0100,
  0xe0c0a08060402017e0806013e0a04013c08040136c482423a08020136c600c1348400813242004130c08042344400000444000004440000044400000444000004440000044400000444000004ecaaaeae4e86366ce4aeaaaece0abaaee6aaaeaeee2c8cc6eeaeaaae6ea00000a201001000801002400801200400100100,
  0xe0c0a080604020171c1814100c080417e0806013d8904823c0804013a0802013d8c01813908010231c100c1348400813181008131410041344404440404040404440444000000000444044404040404044404440000000004ecaee6aeaebeaeace4a6eeaabababaaee6a4ecaeaebeaea6eeace4aaaaaaaaa0c200d00d00801002400801010400200100,
  0xe0c0a080604020171c1814100c080417c0a06013e0806013d8904813e0a04013e0c02013a0802013604020139080101318140c131c100c13484008131c1408131c180413141004130c0804136060626209480848606062624809480862626060084809486262606048084808646066622f6a2e6a646066626e2b6e2b666264600c480d48666264604c084d086ce8ef6bafebafebec686febffbbfebbee6a6de98dc88dc96eeaed69dd99dd9811301801800801002400801020400200100,
  0xe0c0a08060402017c0a06013e0806013dc904c23e0a04013c0804013e0c02013a08020136040201390801023141004234ee8eee2aa62aa62cee06eeaeeaaeeaaeee24ee8aac8aac86eeacee0ee00ee000b100e00e00801002400801080400200100,
  0xe0c0a08060402017c0a06013e0806013dc904c33e0a04013c0804013e0c02013a080201360402013908010231410043346c8664842684268464866c882288228664846c8c248c24866c8464802080208c6e8ee6a62eb62eace68e6eaaaaaaaaaee6ac6e8eac9eac8e6eace68228822880b201a01a008010024008010a0400200100,
  0xe0c0a08060402017c0a06013e0806013dc944823c0804023e0c02013a0802013484008230c0804234e4a44400e4a60604e4a44404e0a20206c6844400c4840406c6844404c0800004ecbefe2aeea6262ce4be7eaeeaaaaaaee6ae5e8aeeac8c86eeaede0eeaa000009201701700801002400801100400200100,
  0x9290828012100217e0c0a080604020171c1814100c080427e0806013d4904433c0804013a0802013d4c014139080104318140c131c100c231c14081318100823444004131c180413141004230c080413400040004000400040004000000000004000400040004000400040000000000044404440eaaaeaaa44404440aaaaaaaa44404440eaaaeaaa4440444000000000ce4a6eeaeaaaeaaaece0e6eaaaaaaaaa6eeace4aeaaaeaaae6eaece000000000ce4a6eeafeaffebeece0e6eaffebffea6eeace4afebffeaee6eaece00040004011401701700801002000801400400200100,
  0xe0c0a080604020171c1814100c080417c0a06013e0806013d4904423e0a04013e0c02013a080201360402013d4c014139080101318140c131c100c131c14081318100823444004131c180413141004130c08041300000000000000000000000000010000000000000000000000000000000000000000000000100000000000000001000000000000000000100000000000000000440044000010000044004400000100004400440000000010440044000000000044c0e460aafaaaea44484e4262636262e46044c0aaeaaafa4e424448888888884ecaee6aaefaaeeae4e8eee262636262ee6a4ecaaeeaaefaeee2e4e8c9c8c9c84ecaee6baefaaeebe4e8eee362636263ee6a4ecbaeeaaefbeee2e4e9d9d9d9d85fcbff6bbefbbeebf5e9ffe367676767ff6b5fcbbeebbefbffe3f5e9d9d9d9d813702002000801002020801400400200100,
  0xe0c0a08060402017e0806013dc904c33c0804013a0802013908010231810083344004400000000004400440040004000440044000000000044004400400040004ecaee6aaeaaaeaaece0e6ea6a6a6a6aee6a4ecaaeaaaeaae6eaece0c0c0c0c007201001000801002040801400400200100,
  0xe0c0a08060402027c0a06013e0806013dc904c33e0a04013c0804013e0c02013a080201360402013908010231810084300000000400040000000000000000000000000004000400000000000000000004e4a4e4a44004400e4e0e4e0a2a2a2a24e4a4e4a44004400e4e0e4e008080808ce4a6eeaeeaaeeaae4e8eee2a2a2a2a26eeace4aeeaaeeaaeee2e4e8080808080b301601600801002060801400400200100,
  0xe0c0a08060402017e0806013dc984423c0804013a0802013444004130c08042346ca66eaaeeaeeaa64e866ea6262aaaaee62ce428cc8cc88ee62ec60c8c8000007100d00d00801002100801400400200100,
  0xe0c0a080604020171c1814100c080417e0806013cc884413a0802013ccc00c131c100c1388800813181008134440041314100413ee6a4ecaaefaaeeaeee2e4e8ccc9ccc86eeace4afeaaeeaae6eaece0000100000b100d00d00001002800801400400200100,
  0xe0c0a080604020171c1814100c080417c0a06013e0806013cc884423e0a04013c0804013e0c02013a080201360402013ccc00c1318140c131c100c13888008131c14081318100813444004131c1804131410041300000000004000400000000000000000000000004000400000000000000100004c486c688cc88cc8c4c0c6c2000022224c486c68cc88cc88c4c0c6c2888988884cc8ee6aaefabeeac4c8eee262626362cc486eeafeaaeebaccc0e6eaaaabaaaa5fdaee6baffabffbf5f8eee373777377df5a6eebffaaffbbfdf0e6ebbfbbbeba13401a01a00011002800801400400200100,
  0xe0c0a08060402017c0a06013e0806013dc885413e0a04013c0804013e0c02013a08020136040201388800813181008134ecaee6aaeeaace8eee2e4e86c696c69ce4a6eeaeeaaeca8e6eaece0a0a1a0a00b100e00e00041002800801400400200100,
  0xe0c0a08060402017c0a06013e0806013dc984433e0a04013c0804013e0c02013a080201360402013444004131410042300000000000000000000000000000000000000004000400000000000000100004440e6c800c822c844406ec862c862c8c4c86640442244224cc86640aa01aa005e6aeeca26c826d8f4e2eee872c962c8deea6e4afeabfeaafceae6e0aa01aa000b301501500081002800801400400200100,
  0xf0e0d0c0b0a09080706050403020101fc0804013f0c03013b080301370403013e0c02013a080201360402013d0c010139080101350401013302010133c300c132820081314100413c3c0031382800213414001136ee0e6e0ee606660aee0eae0eea0aaa0cee0ece0eec0ccc00ee0e0e0ee0000006ee0e6e0ee606660aee0eae0eea0aaa0cee0ece0eec0ccc00ee0e0e0ee0000006ee1e6e1ee616667aee1eae1eea1aaabcee1ece1eec1cccd0ff1f0f1ff01000012301f01f00800002400001200800100400,
  0xf0e0d0c0b0a09080706050403020101fc0b07013c0a06013c0905013f0b04013e0a04013d0904013c0804023a0903013b0803013b0902013a08020133c281423b0a01013908010133c300c1328200813141004130c080423828002134000040000404440000000000000000040000400004044400000000000000000c4404c4044c06660044040404400aaa1644046404460ccc0a4404a4044a00000ceeaeceaeeca66610eeae0eaee0aaaa16eeae6eaee6accc1beeaebeaeeba1110ceebecebeecb66610eebe0ebee0baaa16eebe6ebee6bccc1beebebebeebb1110ceebecebeecb66650eebe0ebee0baaa16eebe6ebee6bccc5beebebebeebb1110deebedebeedb777f4ffbf4fbff4beeeb7eebe7ebee7bdddffeebefebeefb555a14602802800800102400001200800100400,
  0xf0e0d0c0b0a09080706050403020102ff0807013e0806013d0805013f0b04013e0a04013d0904013c0804033b080302370403023a0802023604020233c28142390801023504010233c300c1328200813141004130c0804230ee0e0e0ee0000000aa0a0a0aa0000000cc0c0c0cc00000008808080880000006ee0e6e0ee6066602ee0e2e0ee2022204ee0e4e0ee4044400ee0e0e0ee000000eee0eee0eee066602ee0e2e0ee20aaa04ee0e4e0ee40ccc08ee0e8e0ee800000eee0eee0eee0eeefaee1eae1eea1aaaecee1ece1eec1ccce8ee0e8e0ee80888e13401f01f00800202400001200800100400,
  0x9290828012100217e0c0a08060402027c0a06023e0a04023c0804033e0c0202360402023908010330e400e40400040000a400a40400040000e400e40400040000a400a4040004000cee06ee0e460e4600ae0aae0e4a0e4a06ee0cee0e4c0e4c0aae00ae0e400e400ceea6ee0ee61ee600beabbe0eeb1eeb06eeacee0eec1eec0bbea0be0ee01ee0008301901900801002400001200800080400,
  0xe0c0a08060402017c0a06013e0806013e0a04013c0804013bc902c23e0c02013a0802013604020139080101314100423ecebe6e066cb6660a0ebaae0ee0aeea0e6ebece0cc6bccc0aaeba0e044aa44000b100b00b00801002400001200800090400,
  0xe0c0a08060402027c0a06013e0806013e0a04013c0804023bc902c43e0c02013a08020136040201390801043141004430400040046404640000000000200020004000400464046400000000002000200c6e8c6e066c86640c2e8c2e0a208a280c6e8c6e0e648e6c0c2e8c2e022882200cee8c6e066c86640c2e8cae0aa08aa80c6e8cee0ee48eec0cae8c2e022882200cfeac7e066c96643d3facbf4ba08ba87c7eacfe0ee49eec1cbfad3f4329832140b4019019008010024000012008000a0400,
  0xe0c0a08060402037c0a06013e0806013e0a04013c0804033bc942823e0c02023a080202360402023282008230c0804234042404040424040000a0000000a000040484040404840400000000000000000ceca6460ceca64600e4ae0e04e0aa0a06e6ac4c06e6ac4c0aeea4040eeaa0000ceeae4e0eeca64600eeae0e0ee0aa0a06eeae4e0ee6ac4c0aeeae0e0eeaa0000ceeae6e1eeca66660efbeae0fe0bbabb6eeaece1ee6accccbeeaf0f1eeba00000b402502500801002400001200800100400,
  0xe0c0a08060402027c0a06013e0806013e0a04013c0804043bc942833a0802023282008130c080433444a6e4064604e60040aaa00a4a00aa0444ace40c4c04ec0040a0a0004000a00e4ea6ee06460ee60a4eaeae0e4a0aaa0e4eacee0c4c0eec0a4ea4ae04400aa00ecea6ee06660ee64b4eaeae0eeb0aaa1e6eacee0ccc0eec4afeb4ae04501ba1009301f01f00801002400001200800110400,
  0xe0c0a08060402037c0a06023e0806023e0a04033c0804043bc942843a080203360402023282008330c08044382824c8042428c4082820c8002028c0082824c8042428c4082820c8002028c00c2c24cc04242cc40c2c28cc08282cc80c2c2ccc0c2c2ccc0c2c20cc00202cc00c6ca6ee04642ee60c2caaee08282eea0e6eaccc0e6e2ccc0e2ea0cc02222cc00c6ea6ee06642ee60c2eaaee0a282eea0e6eaece0e6e2ccc0e2ea2ce02222cc00dfeb6ee0675ffe71d3fbafe0bb9befa1f6eaece0eefedcd1ebeb3df1232bdd100a502a02a00801002400001200800120400,
  0x9290828012100217fcd8b4906c482417e0c0a080604020171c1814100c080417fc906c13e0806013d8904813c0804013b4902413a0802013908010231c100c1318100813141004139290021382800213121002130ee00ee0e0e0e0e0ee00ee00000000000ee00ee0e0e0e0e0ee00ee00000000000eeaaee0e0eaeae0ee0aeea0aaafaaafaeea0ee0eaeae0e0eeaaee00000f000011200e00e00801002000001400800200400,
  0xe0c0a08060402017fc906c13c0a06013e0806013d8904813e0a04013c0804013b4902413e0c02013a080201360402013908010131c100c1318100813141004130000000000000000000000000000000400000000000000000000000000000000000a0000000a0000000a000000000004000a0000000a0000000a000000000000ceea6ee0eceae6e0eecaee60666066646eeacee0e6eaece0ee6aeec0ccc0ccc0deeb6ee1edebe6e1eedbee61666b66656eebdee1e6ebede1ee6beed1dddbddd00f401801800801002020001400800200400,
  0x9290828012100217e0c0a08060402017c0a06013e0806013d8904813e0a04013c0804013e0c02013a080201360402013d8c0181390801013484008131810081382800213ceea6ee0e0eaeae0eecaee606a606a606eeacee0eaeae0e0ee6aeec0c0c0c0c00f100f00f00801002040001400800200400,
  0xe0c0a08060402017c0a06013e0806013d8904823e0a04013c0804013e0c02013a080201360402013d8c0181390801023484008131810082300000000000000000000000000000000000000000000000000000000000000040e4aae40444040404e0a4ea0a0a0a0a0ae4a0e40404044404eaa4e00040004040eeaaee0e4eae4e4ee0aeea0a4a1a4a7aeea0ee0e4eae4e4eeaaee000401040c0d301101100801002060001400800200400,
  0xe0c0a08060402017c0a06013e0806013e0a04013c08040136c482413e0c02013a0802013604020136c600c1348400813242004130c080413ceeaaaa0eceaaaa0eecaaaa06660aaa06eea0ee0e6eae0e0ee6aee00ccc000000d100f00f00801002100001400800200400,
  0xe0c0a08060402017e0806013c08040136c482413a08020136c600c1348400813242004130c0804130eea6660e0ea6660ee0a6660aaa06660aeeaccc0eaeaccc0eeaaccc00000ccc009100d00d00801002120001400800200400,
  0x9290828012100217e0c0a080604020271c1814100c080427e0806023d8904823c0804033a0802023d8c01813908010631c100c23484008131810083314100423828002231210022340004000000000000040004000000000400040000000000000400040000000004eea4ee0e0e0e0e0ee4aee40a0a0a0a04eea4ee0e0e0e0e0ee4aee40000000004eea4ee0e0eae0e0ee4aee40aaa0aaa04eea4ee0e0eae0e0ee4aee40000000004eea4ee0e0eaeae0ee4aee40aaa0aaa04eea4ee0eaeae0e0ee4aee40000000004eea4ee0e0eaeee0ee4aee40aaabaaa04eea4ee0eeeae0e0ee4aee4000000000dfeb7fe1fefbfff1efdbef71bbbbbbbb7febdfe1fffbfef1ef7befd1111b11140f602602600801002200001400800200400,
  0xe0c0a080604020271c1814100c080417c0a06013e0806023d8904843e0a04013c0804013e0c02013a080202360402013d8c01813908010331c100c134840081314100413000000000400000000000000000000000000000000000400000000000000000000aaa0a004000000a00aa0a044404440a0aa00a000000400a0aaa000404040400eeaaee0eceae2e0ee0aeea044404440aeea0ee0e2eaece0eeaaee00444044400eeaaee0eceae2e0ee0aeea064626460aeea0ee0e2eaece0eeaaee00c4c8c4c01febbfe0eeebefe0ef1befb0747f7474bfeb1fe0efebeee0efbbef10c4cac4c40f501f01f00801002220001400800200400,
  0xe0c0a08060402017fc906c13c0a06013e0806013e0a04013c0804013e0c02013a0802013604020139080101314100413828002130eeaaee0eceae6e0eecaee6066a066a0aeea0ee0e6eaece0ee6aeec0cc00cc040c100d00d00801002280001400800200400,
  0xe0c0a08060402027fc906c43c0a06013e0806013e0a04013c0804013e0c02013a080201360402013908010431410044340000000000000000000000000000000000040000000000000000000004000404440044040e04ae0ee00eea0aa00aa00044044404ae040e0eea0ee00004000404ee04ee0e0eaeae0ee00eea0aa40aa404ee04ee0eaeae0e0eea0ee0000400040ceea6ee0e0eeeaebee0aeea0aa60aa6c6eeacee0eaeee0ebeeaaee0000c000c60b401d01d008010022a0001400800200400,
  0xe0c0a08060402047c0a06023e0806033fcb44853e0a04023c0804043e0c02023a080203360402023484008430c0804530400400004000000040000404440000000004000040000000000004044400000044a6e60646aa0a0440a6e606460a0a0aeaacec0c4ca4040aeaacec0c4c00000044a6ee0eceaa0a0440aee606660a0a0aeaacee0e6ea4040aeaaeec0ccc000000eea6ee0eceaaaa0ee0aee606660aaa0aeaacee0e6eae0e0aeaaeec0ccc000000eeb6ee0eceaeae0ee0bee606660aaa1aeeacee0e6eae0e0eeaaeec0ccc000005eef6ee0ecebeee1ee5fee60666bfefbfeeacee0e6ebe0e4eefaeec0cccb50500b603803800801002300001400800200400,
  0xe0c0a08060402027c0a06013e0806023fcb44823e0a04013c0804023e0c02013a080202360402013484008230c080423c000a4a0a0aa444000c0a4a0a0a0646064400400000a0000446004000000c0c0c808aee0e0ea444008c8eea0aaa0646066420ee0eaea04004662ee000000c4c0cee8aee0e0eae6e0eec8eea0aaa066646ee20ee0eaeaece0ee62ee000000ccc00b301f01f00801002320001400800200400,
  0xe0c0a080604020371c1814100c080437e0806033c08040336c482413a0802033604020136c600c131c100c33484008131810083324200413141004330c0804136ee00440e6e04040ee60440000004440022200002022000022020000000000006eea4cc0e6eac4c0ee6acc40ccc044402aa20660a2a26060aa226600000000006eeacee0e6eaece0ee6aeec0ccc04440aee20ee0eae2e0e0eea2ee00000000006eeacee0e6eaece0ee6aeec0ccc0ccc4aeea0ee0eaeae0e0eeaaee0000020000feeacee1efeaece1eefaeec1cccfdddcaeebfee3eaebefe3eeabeef3111a55500e502402400001002800001400800200400,
  0xe0c0a080604020171c1814100c080417c0a06013e0806013e0a04013c08040136c482413e0c02013a0802013604020136c600c131c100c1348400813181008132420041314100413ccca6660ccca6660ccca666044404440000a2660000a6260000a66200000aaa0ceeb6ee0ecebe6e0eecbee60444a66660eeaaee0e0eaeae0ee0aeea0aaa1aaa410201501500011002800001400800200400,
  0xe0c0a08060402017c0a06013e0806013e0a04013c08040137c483413e0c02013a0802013604020134840081318100813ceca6ee0e6eaece0cecaee606c606d600eeaace0eaeae0e0ee0aeca0a0a1a0a00b100f00f00041002800001400800200400,
  0xe0c0a08060402027c0a06013e0806023e0a04013c08040237c483433e0c02013a080202360402013484008131810083300000000000000000000000004000000000000000000000000000000080000006c620240c8c2c0c06c624200c4c0c0c022020200e0e04040022202000a000a006e6ace60cccac6c06e6a6ec0c4c0c4c0aeaa0e80e0e8e2e0aeaa8e000a010a006e6acee0eceae6e06e6aeec0c7c0c6c4aeea0ec0e0eaeae0eeaace000a010a000b401e01e00051002800001400800200400,
  0xf0e0d0c0b0a09080706050403020101f3c2814133c300c1328200813141004130c08041300000000000000010000000000000001000000000000000110000100001011108001080100816661400104010041aaa1200102010021ccc1f0000f0000f011108eefe8efee8f66614eefe4efee4faaa12eefe2efee2fccc1feeeefeeeefe11108eefe8efee8f66614eefe4efee4faaa12eefe2efee2fccc1feefefefeeff11109eefe9efee9f777f5eefe5efee5fbbbf3eefe3efee3fdddffeefefefeeff111e06501d01d00800302400201200800100400,
  0xe0c0a08060402017c0a06013e0806013e0a04013c0804023bc902c13e0c02013a080201360402013908010231410041300000000000000000000000000010000000000000000000000000000000100000400a40400600061c400740400b100b0a400040400c000c17400c404000100000ee2aeecea61ea61cee27eeceab1eab0aee20eeceac1eac17ee2ceecea01ea000ee6aeedee61ee61dee67eedeeb1eeb1aee60eedeec1eec17ee6deedee11ee100b401a01a00801002400201200800080400,
  0xe0c0a08060402017c0a06013e0a04013c0804013bc902c13e0c02013604020139080101314100413000000000000000010000000000000000000000000000000000010000010001004020e08260226a81c020608ae83ae280e0204088ca28c0806021c0804330498a4e6aeed664266e9fce6e6edee83ee29aee6a4edcce2cc49e6e6fced4433449809300e00e00801002400201200800090400,
  0xe0c0a08060402017c0a06013e0a04013c0804013bc902c33e0c0201360402013908010231410043382a482ac6204628c82a482aca2c4a24c82a482ace284e20c82a482ac224422ccc2e6eaec662566accee6e6ecaae4aa6ceae6c2ecee85ee0ce6e6ceec224422cc09201c01c008010024002012008000a0400,
  0xe0c0a08060402017c0a06013e0806013e0a04013c0804013bc94282360402013282008130c0804230ec6eae8ce066660cec6e6e8cec6aaa0aee6c0c8eea6ccc06ee6ccc8ee66000009100f00f00801002400201200800100400,
  0xe0c0a08060402037c0a06023e0806033e0a04023c0804053bc942853e0c02033a080201360402033282008430c080453404000000000000000000040000040004040000000000000000000400000400042428a4806026aa84e420a488a826a286a4208488ea2480866428848022248884242aae84642eaa9cec26a688a826a68eae20848eee248096662c8c92222c8c8c2e2aeec6642eeadcee26fedaa82ef6ceae22ceceee2cc0de6e2eced2222ccccc2e6aeec6642eeadcfe76fedab83ef6ceae62ceceee2cc0de6e6eced2222ccccc2e6aeed6642eeadcfe76fedab83ff7ceae62cedeee2cc0df7e7eced2333ccccc6eeaeed6642eeafdfe76fedaf9bff7feee62cefeeeacc0df7efecef2733dcdc0b704004000801002400201200800120400,
  0xe0c0a08060402017c0a06013e0a04013c0804013bc942823282008130c08042368e2aeacee602624aca2e6ecaaa0eee4eae286acccc0ae842ea2ceec8800664407100d00d00801002400201200800130400,
  0xe0c0a08060402017c0a06013e0806013d8904823e0a04013e0c02013a080201360402013d8c0181390801023484008131810082300a0a0a400000000a000a0a460606060a0a000a400000000a0a0a004c0c0c0c00ee2aeeceee0ebe4ee02eeac60606060aee20eecebe0eee4eea2ee0cc0c0c0c40c201001000801002040201400800200400,
  0xe0c0a08060402027c0a06013e0806023e0a04013c08040236c482453e0c02013a08020236c600c3348400833242004330c0804430004000000040000000400000000000000000000000000000000000000000000000440000004040000040040222088802000c00002000c00002000c0000000000444622040442620440422602220aaa0a880c0008a800c0088a000c0ccc000000444666440446664440466642220aaa0aaa0ccc4aaa0ccc4aaa0ccc4ccc0000006646ee46064e6e46604ee642220aaa0aaa2ccccaaa2ccccaaa2ccccccc000001ee67eece1e6e7ecee16ee7cfff0bbb2bee2ceedebe2ecedeeb2eecddddc22200c602202200801002100201400800200400,
  0xe0c0a080604020171c1814100c080417e0806013d8904813a0802013d8c01813908010131c100c134840081314100413cee66eede1e6ebedeec6ee6d666566606ee6ceedebe6e1edee66eecdddd0ddd00a100c00c00801002220201400800200400,
  0xe0c0a08060402037fc906c73c0a06023e0806023e0a04023c0804013e0c02023a08020136040202390801053141004734000000000000000000000004000400000004000000000000000000040004000c0002000e000ea00aa00aaa0440044002000c000ea00e000aaa0aa0044004400cae02ae4e0e0eae4ea00eaa4440044002ae0cae4eae0e0e4eaa0ea0444004400cae22aece0e0eae4ee02eeac660066012ae2caeceae0e0e4eea2ee0ccc00cc00cae22aece0e2eaecee02eead660166012ae2caeceae2e0eceea2ee0dcc00cc00cee63eecf1e6fbedee17eebd67bd67b33ee6ceecfbe6f1edeeb7ee1dcdb8cdb60b602f02f00801002280201400800200400,
  0xe0c0a08060402027c0a06013e0806023fcb44853e0a04013c0804013e0c02013a080202360402013484008230c0804430000000040400000000000000000000000000000000000000000000000000000c000a8804044242000c088a06060a2a06220044482800c0022604404ccc00000c0c0a8a86064a6a4c0c0a8a86660aaa0626204448a800c0462624404ccc00000cac0aaa86064e6e4cac0aaa86660aba06ae20e64aaa0ccc4ea626e04ccc00000cee6aaa9f0f6e6eeeec6aaa96664aba27ee60eedfafaecedee76ee0dcccc00000b502402400801002300201400800200400,
  0xe0c0a080604020171c1814100c080417c0a06013e0806013e0a04013c08040136c482423e0c02013a08020136c600c1318140c131c100c13484008131c14081318100813242004131c1804131410041300000000000000000000000000000000000010000000010000000010000000000000a00000000a00000000a000002220c004788c0c04878c00c4887c0000aaa00004accc0004cacc0004ccac22206660caa67eecaca6e7ecaac6ee7caaa0aaa00ee6aeece0e6eaecee06eeac66606661cee67eecece6e7eceec6ee7caaa1aaa00ee6beece0e6ebecee06eebc66606661dee67eedede6e7edeed6ee7daaa1bbb09ee7bffde9e7fbfdee97ffbd77717779dff7feedfdf7efedffd7eefdbbb9bbb812602a02a00011002800201400800200400,
  0xe0c0a08060402017c0a06013e0806013c08040137c483413e0c02013a080201348400813181008130ee2aceceae2e1ecee02ecac6c686c60cee26eeca7a0acaceec2ee6ca0a0a0a009100f00f00041002800201400800200400,
  0xe0c0a08060402037c0a06013e0806033e0a04013c08040237c483463e0c02013a080203348400833181008730002000000000000000200000000404000000000000000000000000000000200a40206086060424004a20608c2c0c2c060024000040000000062004002000a00aea20e8ce0e2cac0aea28e0cc6c0c6c060224cac040246402062ac4c0a000a00aea60eace0e2eae8aea6ae0cc6c0c6c06e22ceac6c62e6e82e62aecc0a000a00aea60eace0e2eae8aea6ae0cc6c0c6c06ea2ceecece2e6e8ae62eecc0a090a00aee71eedfcf3ebe8eea7ee1ddfd3d6db7ee2ceecede6e7edee72eecc5b591a100a602c02c00051002800201400800200400,
  0xf0a05013c0804013f0c03013a080201350401013302010130001000100010001000100010001000100010001000100010001000100010000eee1eee1eee1eee1eee1eee1eee1eee1eee1eee1eee1eee1eee1eee1eee1eee0062008008008020024010010c0800080400,
  0xf0a05023c0804023f0c0303350401033302010234e62ce6aee686e60cee24eea6ee8eee0eec26eca4ec8cec06e42ee4ace484e4005100c00c008020024010010d0800080400,
  0xa2a0828022200217fca05c23c0804053a08020532420042300000000100000000400001004000010100000000000000004000000040000000ae6ea401aecea404ee6ea104eecea101ae6ea400aecea404ee6ea004eecea000be6ea60bbecea60cee6eab06eeceab1bbe6eac00beceac06ee6ea00ceecea0005301201200802002401001100800080400,
  0xfca05c13c0804033a0802033242004130000000100000000000000000000000000000001000000000000000000000000ca626ec9da606ec1ca222ed8ca202ed0da626ec9ca606ec1ca222ec8ca202ec004200600600802002401001120800080400,
  0xfcb04c43c0804043141004430462446a6a882a802040c040c08020802a626a6a4488048020c0c0c0c000200004e244ea6e882e802e40ee40ee802e802ee26eea448804802ec0eec0ee002e0003201001000802002201001400800080400,
  0xf0a05013c0804013f0c03013a08020135040101330201013a467e4eba6ede661eca7ac2bee2daea18ee7ce6b8c6dcce1c62786abc4ad8420061007007008020024010010e0800090400,
  0xfca05c33c0804033a080202324200433a0e6668aaaec6620ace6ee0aa6eceea0aae6cc2aa0eccc80a6e644aaacec440004100b00b00802002401001100800090400,
  0xfca05c33c0804033a0802013242004336562eeca67e8e6e0eca2a6caee28aee0efe2c4eaed68ccc066228cea64a884c004100e00e00802002401001120800090400,
  0xfcac5023c080403350401013141004230000000020002000000000002000200000000000000000000000000000000000a4e4acea66286620ace4a4eaee28ee208ee486eacc08cc0086e48eea4408440004200c00c00802002401001200800090400,
  0xfcb04c63c0804053141004630462cc62c6080e00264266c8ee28aea10e62c66acc0804008ce2cc6a44880400a4e2eceae6a8aea0264266caee28aea1aee2e6eaeca8a4a08ce2cc6a4488040003201701700802002201001400800090400,
  0xfca85433c08040530c0804330ee6eceaeeac6660cee6e0eaee6caaa0aee6e6eaee0cccc06ee6eaeaeecc000003100f00f00802002401001200800100400,
  0xfca85423c08040430c080423aa466660eaace6e0eec6eae06eecaaa1aae6ccc04aacece0ee664040ceeca0a003100f00f00802002401001210800100400,
  0xfca85453c08040730c080453ce242022aec8c0c0cea4a8a22eccc8c0cea6a8a22ec8c8c0ce262022aeccc0c0ce266462aeece7f0cee6a8a26efceae0eea6efe22eccccc0ee662222eeccc0c003201901900802002401001220800100400,
  0xfca05c43c0804043a0802033242004430ae6eca00aece6a0aac66600aa6c66000ae6e6a00aececa0aa66cc00aacccc000ee6ece00eece6e0ebc66600eb6c66000ee6e6e00eecece0eb66cc00ebcccc0004201b01b00802002081001400800100400,
  0xfca05c23c0804023a0802033242004234ee6e0e00eeceae0ee06aa00eeacaa000ee6eae04eece0e0eea60040ee0c004004100d00d008020020a1001400800100400,
  0xe8a04823c0804023e8c02823a08020134840082328200823cee6e0e16eece1e0eec66160ee6c61606ee6e1e1ceece0e0ee66c0c0eeccc0c006100900900802002141001400800100400,
  0xe8a04813c0804013e8c02813a080203348400813282008130ee6e4e0aeece0e0ee06a0a0eeaca0a0aee6e0e00eece4e0eea60400ee0c040006100c00c00802002161001400800100400,
  0xc0804033a0802023b4a0142324200423cae6ece06aece6e0ea066600ea0c66006ae6e6e0caecece0ea06cc00ea0ccc0004100d00d00802002181001400800100400,
  0xc0804023a0802033b4a01423242004230ee6e0e0aeeceae0ee46aa00ee0caa00aee6eae00eece0e0ee060040ee4c004004100d00d008020021a1001400800100400,
  0xfcb44823c0804033484008230c0804230e06ecea6eeca0a00e066660ee6ca0a0aaa2e6eaceec0000aaa2ccc0eecc000404100c00c00802002201001400800100400,
  0xfcb44843c0804043484008330c080443c0c0a0aaaeac6460c0c0a2a0aeac64606666a2aa0eacc4c066660000ae0cc4c0ccc6a0aaaeac6460ccc6aaa0aeac64606e66aaaa0eacccc06e660000ae0cccc004201901900802002221001400800100400,
  0xc0804023a0802033b4a014332820083300400000004000000000000000000000004000000040000000000000000000000ee6e0e0aeeceae0ee46a2a0ee0ca2a0aee6eae00eece0e0ee060c00ee4c0c0004200d00d00802002461001400800100400,
  0xe8b45c33c08040430c080433cee6e0eaaae8e6e0ee066660ee6caaa06ee6eaea0eecece0eaa2ccc0eecc000003100e00e00802002601001400800100400,
  0xe8b45c43c08040730c0804430a4688a8062440408844a0a0caac0220ae66a222c8acc060a62600004e0cc8400e6688a86e64ca608ec4aaa0eeac6260aee6e262ceace0e0ee660000ce0cc8c003201701700802002621001400800100400,
  0xfcb44833c080405348400833282008530e82e6e0a8ace0e08e024040a8ac6060cec680806ceca0a0cec6a0a0ec6ca0a00e86e6eaacace1e08e066c60acac6160cec6a1a16eece0e0cec6a0a0ee6ca0a004201801800042002801001400800100400,
  0xfcb44833c08040434840083328200853aaa6c0c00e8c6060aaa6c2c08e0cc2c06a66e0e8ce4ce0e06a660a004ecc0200aea6e8e00eace2e0aea6c2c0ae0cc2c06ee6e0e8ce6ce2e0ee660a006ecc020004201801800052002801001400800100400,
  0xfc946843c0804063242004630ae6e4802acce680ce226400ee0866804ee6a0886ecca2e0ce66a800ee4caa000ee6ece8aaece6e0eea26480ee086680cee6e0e86eccaae0ce66a800eeccaa0003201c01c00082002801001400800100400,
  0xfc946843c080406324200473aae66628086ce4a0ee00cc20ce28cc0066e6a22a466c80a08c0600a0cc4400a0aae666aa08ece4e0ee02cc60ee28cc2066e6aaea4e6c80e0eec600a0ee6c00a003201901900092002801001400800100400,
  0xfca85433c08040430c080433e2c26ec86264ee60aa826e886ae4aee0eac24cc84ae4ece0a2824c884264ac6003100e00e00802002401001230800120400,
  0xfcb44853c0804073484008430c080443000000000000000000000000000000000002000000000000000200000000000000000000000000000000000000000000000200000000000040420000000000004042e0e8a0a408004042e0e8a0a00800424240480204000042424048020000004042ece8e6ec8c804042eee8aaa0aca0e2e24cc88aac0c00e6e2cc4822000c004242eceae6ecace04242eee8aaa0eca0e2e66eeaceec0c00e6e2cc4822000c0004501d01d00802002201001400800120400,
  0xe8b45c63c08040730c0804530202000802844000000228e080a04800220020480000c00040420848000000004a460048c2ec4a404042eae88aa0ea00626628ea4244cc406ec24c48020048004ee628e8caec6ec06242eee8aaa0ee20e6e6aeeac2e4ece0eee2cc482200c80003301b01b00802002601001400800120400,
  0xfcb44833c08040634840084328200863202240480000c040e0e24048c0c040c020228008000000002022008800000000e2e26c6ac0c0e2e0e6e24c48c4c0c0c026228c8ac6c02e2022228c8802000c00e2e26ceacae4eee0e6e6cc4ae6c0cec0eee6aceac6ec2e602222ce882a004e0004301b01b00052002801001400800120400,
  0xfc946843c080407324200473204648280244c820c6028c20c400080020428028800400800002c8200200042022464c2a0244cca0ee42cc28ee20cc60a6468e288e4408a02202cc280220cca0aac64eaad2ecece0ee42cce9ee60cc60f6e6aeeaceec2cf02282cc2822a0cca003301b01b00092002801001400800120400,
  0xcc884423c0804023ccc00c2388800823444004230c080423aee6ceea6eec0000eae6eceae6ec0000eea6eecaee6c0000ccc06660aaa0000006100c00c00302002201001800800400400,
  0xcc884423c0804023ccc00c2388800823444004230c080423022244408888000020224440888800002202444088880000222044400000000006666eeaccccaaa06066e6eaccccaaa06606ee6accccaaa06660ccc00000aaa006200c00c00312002201001800800400400,
  0xfc887433c0804033888008131c1408330e066eeaceeca0e0eae6ecea060ce0e00e06ee6aeecce0a06c60c6c00a00a0a004100e00e00342002201001800800400400,
  0xfc887423c0804023888008231c140823aee6ceca6eec0ae0e0e6666aececeae0eea6cecaee6cea00c6c06c60a0a00a0004101001000352002201001800800400400,
  0xfc887453c0804053888008531c1408530000e84a028400000002000000006860000048ea82040000c4c00000000020208686eeea0ee42860e2e6606a8e84e8e08686eeeaee046820c4c04c40828028208686eeea4eec2860e2e6646a8e8ce8e08686eeeaee4c6820e4e04e408280282004301a01a00362002201001800800400400,
  0xccb87433c08040331c180433aee6ceea6eec0ee0e0e6e6eaececeae0ee06ee6aeecceea066c0cc6000a0aa0e03101001000782002201001800800400400,
  0xccb87423c08040231c1804230aa66e428aa88a40aa6444eaa2644060ca22e4c8ca4cc400482064c08a00002003100900900792002201001800800400400,
  0x8c8884800c080417f0e0d0c0b0a09080706050403020101fc0a06013e0a04013e0c020136040201388840c138c8408138c8804130c080413eeee284eeeee842eeeee428eeeeefffeeeeec6a0eeee6ac0eeeeac60eeee11100a100e00e00800804400302200201100000,
  0xf0e0d0c0b0a09080706050403020102fc0b07013d0a07013d0b06013c0a06033f0906013e0806013f0a05013c0905013e0a04023c0804023f0c03013a090301360503013e0c02013a080201360402023d0c01013b0a0101370601013efe00f2388800823212001230040121c004006ac0040509c0040442c0040563000404280004014b00040000042c0121c42c006ac42c0509c42c0442c42c0563042c0428042c014b042c000007efc125c7efc06ac7efc509c7efc446c7efc56307efc42c07efc14f07efc00007efc3a5d7efc07ad7efcd09d7efc6c6d7efc56337efcebc27efc3cf17efc00007efd3e7d7efd17fd7efdd4fd7efd7c7d7efd567f7efdffff7efd3cfd7efd147c7efdfefd7efd7ffd7efdfefd7efd7ffd7efd7eff7efdffff7efd7eff7efdfffe17602402400800804400402200201100000,
  0xff946b23d8904823a5842123e0c0a080604020271f140b231810082305040123306a560c0ca6a60c5a0096cc66cc66cc56a630c06a6ac0c03cccf00000000000306a560c0ca6a60c5a0096cc66cc66cc56a630c06a6ac0c03cccf00000000000306a560c0ca6a60c5a0096cc66cc66cc56a630c06a6ac0c03cccf0000000000007302602602801004400802200201000000,
  0x9490848014100417e0c0a08060402027c0a06023e0806013d8904813e0a04023c0804013e0c02023a080201360402023d8c018239084141394841013484008231810081394900413141004130862c4040c268404482284444c66c4454c2680404862c0400c66c000082280003aeaf68c2eaea68c7aaab6cc6eefe6cd7eaeb2c86aeae2c83eeef2882aaba2883beff7cc3fefb6cd7befb7cc7efff6dd7fefb3cc7aeff3cd3feff3cc3bffb3dc11301501500801004400802200201010000,
  0x9490848014100417e0c0a08060402017c0a06013e0a04013c0804013e0c02013a0802013604020139084141394841013949004131410041330221200002222001200120022002200122230002222000030003000000000007caad6884caae6885e88d6886e88e6885eaaf4886eaac4887c88f4884c88c4887deed7ee4ceee6ef5fccd7cd6ecde6dd5feef5ee6eeec4ef7dccf5cd4ccdc4dc0c301b01b00801004400802200201020000,
  0xe0c0a08060402017c0a06013e0806013e0a04013e0c02013a0802013604020136b600b134840081321200113102a90041c2690041a209004162c9004162690001a2a90001c2c90001020900070eaf6cd7ce7f6cd7ae0f6cd77ecf6cd76e6f4c37bebfdc27cecfcc170e0f5c00a201201200801004400802200201040000,
  0xe0c0a08060402017c0a06013e0a04013e0c0201360402013386ed64c1ce6b64c5a6696cc7efff6dc5ee6b0c47a6ed0c43ceef0441877905405100d00d008010044008022002010b0000,
  0xe0c0a08060402017c0a06013e0806013e0a04013c0804013a080201360402013908010133eea56cc0ee7a6cd5ee096cd6eed66cc5ee636c16eebc6c03eecf6c00ee106c008100d00d008010044008022002010c0000,
  0x9490848014100417c0804013d8c0181394801413484008131810081384800413141004137eaaf6880ca7a60c7eaaf68866cc66cc7eaaf6886a6bc0c07eaaf6880000000008100c00c00801004400802000201200000,
  0xe0c0a08060402017c0a06013e0a04013c0804023e0c0201360402013d8c01813908010134840081300000000002000000000000000008000000000000802000000000000000000000000000014640000000000000000944400000000580200000000000000005000182290003c76100418229000100496dc182290005aaa1040182290001040f0007eaaf6883c7610047eaaf688100496dc7eaaf6885aaa10407eaaf6881040f0007eeef6cc3c76560c7eeef6cc560c96dc7eeef6cc5aab30c07eeef6cc30c0f00009502302300801004400802040201200000,
  0xe0c0a08060402017c0a06013e0a04013c0804013e0c0201360402013908414130822800010225400082280001a8892880822800054221000082280003800b0007eeef6cc30e6d64c7eeef6cc5adc96dd7eeef6cc5e6e30c47eeef6cc3c76f05407201001000801004400802080201200000,
  0xe0c0a08060402017c0a06013e0a04013c0804013e0c020136040201390801013100010000064260c10001000620c0044100010000002c0c0100010000cc00000182290000066a60c182290006a0c22cc1822900022abc0c0182290000cc000007eeef6cc0076a60c7eeef6cc6a0c22ec7eeef6cc22abc8c07eeef6cc8cc00012073017017008010044008020c0201200000,
  0xe0c0a08060402017c0a06013e0a04013c0804023e0c0201360402013484008238480042305040113000000000000000400000000080000440000000000048000000000000044000018229000102a02041822900058002044182290001026c0801822900010440000182a9080106a0604182a90805800244c182a90801426c0c0182a908014c40000582af280106a260c582af2805800664c582af28054b6c0c0582af28014c400007e2af680306aa60c7e2af6805a0066cc7e2af68056b6c0c07e2af6803ccc00007eeef6cdb2efa60d7eeef6cd7ecd66dc7eeef6cd56b6e5dc7eeef6cd3ccc0bfe09602702700801004400802100201200000,
  0xe0c0a08060402017c0804023cbc00b131f140b2388800813181008234140011305040123000000000004004000000000004000400000000000440000000000000000000018229004162630c0182290046862c0c0182290043ccc900018229004000000003c229084162630c03c2290846862c0c03c2290843ccc90003c229084000000007eaaf68c56a630c07eaaf68c6a6ac0c07eaaf68c3cccf0007eaaf68c000000007eaaf68c56b631c67eaaf68c6a6bc8c67eaaf68c3cccf9147eaaf68c0044094208502402400001004800802400201200000,
  0xe0c0a08060402027c0a06013e0806013e0a04013c0804033e0c02013a080201360402013888008131410044300000000002602000000000000400248000000000804800800000000020802080424800004261208042480004060c248042480001c04820804248000028822081424920804261208142492084862c248142492081c04820814249208028822085e2ed608342612085e2ed6084862c2485e2ed6081c0492885e2ed608228822887e2ed688342e12087e2ed6884866c2487e2ed6881e0492887e2ed688228822887eeef6c8f57e52cf7eeef6c84feee34d7eeef6c87f44dafd7eeef6c86faee2880a602402400011004800802400201200000,
  0xe0c0a08060402017c0a06013e0806013e0a04013c0804023e0c02013a0802013604020138880081318100813141004134140011305040113000000000000000000000000000200000000000000001000000000000000000008029000004210000802900000228404080290001800100c08029000040404c80a02b000106210040a02b0000c2284040a02b0001800908c0a02b000040404c83a6af2001062140c3a6af2000ea6840c3a6af2005800b4cc3a6af200448c44cc7eeaf688126a740c7eeaf6883ea6840c7eeaf6887820b4cc7eeaf688448e54cc7eeef6cd1b7efe6c7eeef6cd7ea7cd0f7eeef6cd78a8bddf7eeef6cd6fdff7fe0d602102100021004800802400201200000,
  0xe0c0a08060402027c080402314100423000000001020000000000000080200000000000000009000000000000000000000000000102210040000000008228004000000001800900400000000004400401822900416223084182290046822c084182290043c88900418229004004400445aaaf004d6a230845aaaf0046b2ac0845aaaf0043c88f0245aaaf004004400445aaaf60cd6a230845aaaf60c6b2ac0845aaaf60c3c88f0245aaaf60c004400447eeef6ccd6a230847eeef6cc6b2ac0847eeef6cc3c88f0247eeef6cc244400c403602c02c000b1004800802400201200000,
  0xf6ad5b23f8a05823c7854223c08040233f36092328200823030201231004166814aa18006226084022aa840012841842f000f0000c0cc0c0000000001004166814aa18006226084022aa840012841842f000f0000c0cc0c000000000300c566a96aa3c006aa60cc066aacc0056a69a6af000f0000c0cc0c00000000007301601602802004401002140801000000,
  0xf6c63013f0c03013a4842013a080201352421013504010133020102336300613242004131210021314001400140014004400440044004400500050005000500000000000000000003eaa9eaab6aabc006eaaceaae6aaec007aaadaaaf2aaf8002aaa8aaaa2aaa8000a200f00f00802004401002000801010000,
  0xa4a0848024200417f0a05013c0804023f0c03013a4802413a0802013504010138480041332aed84476ea9c0062ae884426eacc0076ae9c4432ead80026aecc4462ea880008100d00d00802004401002020801010000,
  0xa4a0848024200417c0804023a4802413a0802013000400000040000100040000004000000004000000400001000400000040000022ae9caa66ea9c0172beccaa36facc0066aed8aa22ead80136be88aa72fa880004200d00d00802004401002100801010000,
  0xc0804043a0802043100410401000100000040040000000001004104010001000000400400000000012045c4034aa940042040c4064aac4005604184070aad0000604484020aa80003aaedeeab6aabc006aae8eeae6aaec007eae9aeaf2aaf8002eaecaeaa2aaa80002301801800802004401002140801010000,
  0xa4a0848024200417c0804043a0842413a4802423a080201328200813a4a004138480042324200423001400440050000000000000000000000014004400500000000000000000000072be884436facc0066aacc0066aacc0036becc4472fa880022aa880022aa88007abe9aeeb6fafc007ebaceaaf6baec003ebedeeef2fab8002aba8aaba2baa80009301801800802004001002400801010000,
  0xc0804043b6863013a0802013121002130000000000000000000000000000000000000000000000000000100000001000000000000000000000000000000000000000000000000000000010000000100000005000440014000000000000000000440014000000500000001000000010002a3650cce67214002e221488a62214016e3614cca27250007a225088f22250002abedaeee6fabc003eaa9eaab6aabc016ebe9eeea2faf8007aaadaaaf2aaf80004501901900802004041002400801010000,
  0xc0804023a4802413a080201336300613848004131210021300045044444014001400140014001400440414440040500050005000500050002aaedaeee6eabc003eaa9eaab6aabc006eae9eeea2eaf8007aaadaaaf2aaf80006201301300802004081002400801010000,
  0xc0804033b6863013a0802023302010131210021350140044145044004400440044004400141444445050000000000000000000007abe8aeeb6faec006eaaceaae6aaec003ebeceeef2faa8002aaa8aaba2aaa800052013013008020040c1002400801010000,
  0xc0804063b6b006138480043312100213000000000000000000000000000000000000100000000000000010000000000000000000000000000000000000000000000010000000000000001000000000000010104404004000140010004000040004001444501000004000500000000000001010441440c8001400100044008c0044041444501088005000500000008800003e104614e2e800142a100244a2ac00442e144650f2a800502a500200a2a8002a3ed8ceb6e2ec003e2a9c8ae6a2ec006e2e9ccef2f2a8007a2ad88aa2a2a8002abedaefb6eaec003eab9eeee6eaec006eae9eeef2faa8007aaedaaaa2aba80004702802800802004201002400801010000,
  0xc0804023f0c03013a4802413504010133020101384800413242004131400940014221c001000540010005400502258005000d00010001000100010003e8c96eeb6eb3c0076aedecc76eafc007aaf5aeef2c8f000328d12cc32c93000072010010008020044010020008010a0000,
  0xc0804063f0c03023504010230000440000000000000000000000440000000000000000000000000000000000102056a810003401100016889002fc0018029a8a10107001101052881020300036b856a8768a3c01768a1e88b69afc007a9a9a8b32b8f00132b8d28872b83000f6bc56fc76ca3c01768e1eccf6dafc307e9e9acf32f8f00132bcd2cc7ef8300203401a01a008020044010020408010a0000,
  0xffa45b13c0804043a084241305040113000000000000000100000000000000000000000000000001000000000000000000000000000000010000000000000000000000000000000100000000000000000000040044000401000044000000440044004000000040010000000000000000229c06cc66d82401229ececc22daec00669c42cc22d8600122bc02cc22f8200032bc96ee76da3c017a9edeccb6dafc01769e5aee32f8f0013ebc12ccf2f83000045018018008020044010021008010a0000,
  0xc08040730000442004000400400004000000440000000002c00040000c004000000000000000442004220c0040220c000022cc0000228802c000c0000c00c00000000000328c546436ea1c0072ae1c4432eadc2032ae9846fac8d000be8cd04432c81002328c546436ea1c0072ae1c4432eadc2032ae9846fac8d000be8cd04432c81002328c56feb6ea3c007aae1ecc32eafc2032ae9aeefac8f000be8cd2cc32c83012015025025008020044010021408010a0000,
  0xc08040535040103302100822204204004a10000024604c0006100400e04080000210c4002040000012b84aae34ca2c005a9a028c34e86c00169a86aef0c8e00016b8c68c30c8200092bc5aee34ea3c235a9e12cc74ea7c10569e96eef0c8f00016bcd6cc38c8300002301c01c008020044010022008010a0000,
  0xc0804063dbc01b439080104341400143041004200000c000082040020000c00004204400801000000000000000000000141604a40228f000582440864208f0001424cc84821830001004008402083000541696ee1278f00058265aeed248f0001c34deccd2783000100412cc12483000769e96ee32f8f0007aae5aeef2c8f0003ebcdeccf2f83000328c12cc32c83000769e96ee32f8f0007aae5aeef2c8f0003ebcdeccf2f830003ebc12eebad9b00204502c02c000020048010024008010a0000,
  0xc0804073908010333020101300000000000200000000400000024800000000000000080000000000000000000484142430024800408450047002480004845404b00208000086180430000000268c14a630926800628c50a4f08268002e9c5484b0822800228e988430a22800768c16ae30927800728c52acf08278003e9c568cf0823800328e9a8c30a23800f69c5eee72da7c03f28cd6ecfaea7c227e9e56ccfada7c2132afdadc36eaf81003501f01f000120048010024008010a0000,
  0xc08040139080101330201013414001130504011300000000000000010000000000000000000000000000000000000000000000000000000000000001000000000000000100000000000000010000000000000000000000000000000100000000000000010000000000000001000004000000400000000000000000010000000000000401000000000000040100004400000040001208428830c00401120a068ab4c00c011a08028834f04c0116084e8874c0c800b28e5acc76e83c0136ae96eeb6c83c017abc12cc36f8fc01768cdecc76c8fc00b2be5aee76fa3c013eae96eeb6e83c037abe12ccb6f9fc0176addece76d8fc2005701f01f000220048010024008010a0000,
  0xc080406300000000000004000000000000000400000000000000040000000000000004000000000000000400000000000000040000000000000004000000440000004400c010802002080400080308020208040000000000c23804200000440002084400e698926a32d884002aab1a6ab2c884002eb81248f2f804202288564832c84400f69ed2ee32f8b4007aaf1eeef2c8b4003ebc9accf2f87420328c56cc32c87400015014014001320048010024008010a0000,
  0xa4a0848024200417c0804013a4802413a080201336241213302010133630061384800413121002130604021376bedc4476fadc006d00c7abc7aa6d0076bedc4476fadc000aaa0aaaa000a0000a100b00b00802004011002000801400000,
  0xa4a08480242004373830282018100817c0804013a0842413a4802433a48420133020102328200823a4a00413848004332420041300888800008888002e220488a6220400008888000088880048004088c000400076badc0076badc002e228488a6aa0c0076badc0076badc0048884888c000c0007ebadc88f6badc002e228488a6aa0c007ebadc88f6badc0048884888c000c0007ebadc88f6badc002e228489a6aa0c007ebadc88f6badc0048884888c000c0000b402802800802004021002000801400000,
  0x3830282018100817c0804053b6863013302010231b12092312100223030201230000000000000000000000000400040000000000000000000000000000000000221e880404b00400220a88a084a02400221e880404b0040010a010a0b000b0006e1eceeec4f06400360a9ca096aa3c006e1eceeec4f0640050a050a0f000f0006e1eceeec6fa6c00360a9ca096aa3c006e1eceeec6fa6c0050a050a0f000f0007e1edeeed6fa7c0036ba9cb0b6bbbc117e1edeeed6fa7c0050a150a1f000f00007502b02b00802004041002000801400000,
  0xa4a0848024200417c0804013b6863013a48024133020101384800413242004131210021366bececc66faec017422de8856aafc0066bececc66faec01128812883000300008100e00e008020040a1002000801400000,
  0xc0804033b68630233f2d122330201033121002430302012300000000000000000000000000000000000000000000000002a0080000000000101a1000301090004c0a46a06400c400101a1000301090000aa00aa000000000181a12e0305090004c0a46a066a0cc00181a12e0305090000aa00aa0000000001c1e16eef6f0fc006c0ac6a066aacc001c1e16eef6f0fc000aa00aa0000000007c1ed6eef6fafc006c0ac6a066aacc007c1ed6eef6fafc000aa00aa000000000065024024008020040c1002000801400000,
  0xc0804043b0863623a08020433f36092328200823121002230302012300000000001000000000000000000000000000000010000000000000000000000802008002100000282014a0662800000802008002100000080200800000f000081200800210000028a094a0662818000812008002100000080a10800000f0000a1e8cc442d2000028a09ca066a838000a1e8cc442d20000080a10a00000f0005e1ecec676f2440068a09ca066a83c005e1ecec676f24400080a10a00000f0005e1edec676fad40068a09ca066a83c005e1edec676fad400080a10a00000f0007e3edeeef6faf4006ca29ca06eaa3c207e3edeeef6faf4000a0a70a00200f08007703003000802004141002000801400000,
  0xc0804013a0842413a4802413a4a004138480041376badc0076badc00288442efc66aac0176badc0076badc004e2e8eeea0c0600005100d00d00802004031002020801400000,
  0xc0804053bf873813a080202330281813090801130282804002c2800012065044564214000282804002c280001c84942c1080b00032aad84072ea98011a06506c5642340032aad84072ea98011c84946c10c0b0003ebedc6c76fabc013a06506c566a3c003ebedc6c76fabc015cac9c6c30c0f0003ebedeeef6fabc01ba6e787d7e6a3efa3ebedeeef6fabc01dcacdc7c70c0f29205402502500802004041002020801400000,
  0xc0804023a0842413a4802413a08020138480041366aa880066aa880010261acc5462380066aa880066aa8800540492cc1040b00076ae9acc76eab80130a65acc566a3c0076ae9acc76eab801560c96cc30c0f00005201401400802004081002020801400000,
  0xa4a0848024200417c0804023a4802413a08020133020101387840313050401130000000000000001000000000000000000000000000000010000000000000000000000000000000100000000000000010000000000000001000000000000000022aa884422aa8801702a1044162adc0122aa884422aa88011680dc447080100076aadcee76aadc01782e126e966afc0176aadcee76aadc011e84dec5f0c030007ebedeeef6fafc01786f127e966ffc917ebedeeef6fafc011ec4ded5f0c4303a07501c01c008020040a1002020801400000,
  0xc0804063a080202310000000000010002004026d00020c0010000000000010000404000480c0000014008000022814006004026d822acc001400800002281400062cc22cc0c000005638d0005238d40070060a6da22acc005638d0005238d40006acc22cc0c0100076bade28f6badc0070060a6da22acc8076bade28f6badc0006ace22cc8c0100276bede2cf6badc0070060a6da22acc8076bede2cf6badc0006ace22cc8c01002025025025008020040c1002020801400000,
  0xc0804053a0802013b0a01013090801233222100002021000602c100ca0623400322210000202100002009c6cc0c010007eb25c88f2a21c0060ac100ca46a3c007eb25c88f2a21c0002009c6cc0c0d0007ebedcccf2fa9c0060ac506ca66a3e027ebedcccf2fa9c0006069c6cc0c0f00004301d01d00802004141002020801400000,
  0xc0804053181008138480042309080113050401130000000000000000000000200200000000000000000000000000000000000000302a080090a00c00100c18668222cc00302a080090a00c0014861266c0c000007eae5c48b0b2cc00300c5866a222cc007eae5c48b0b2cc0014861666c0c000007eaedc6cf2fadc00b00c5a66a622cc007eaedc6cf2fadc0056869666c0c0000005401e01e00802004201002020801400000,
  0xc08040631810082384800423878403131b1803230908012305040113000000000000000000000000004000000000000000000000000000000040000030aa900074f0d4006000106a2240080030aa900074f0d4001e04cece0040800032be98a076f0dc00688412ee626a080032be98a076f0dc001e2eceee00c0c0003ebe9ea476f0dc00688412ee666a0c003ebe9ea476f0dc001e2eceee00c0c0003ebe9ea4f6fafc0078c512ee6f6f4f603ebe9ea4f6fafc001e6edeee42c0c8c407502c02c00802004221002020801400000,
  0xc080406318100813848004330000000000000000100000000000000000000000000000000000100000000000000a000a00000000300a104480402000000a000a000000001400944480402000000a000a000a0000300b1044844a2400000a000a000a0000140494448040200052aa584eb2aab800b20b1844c66a2c0052aa584eb2aab8001404b44480c0600076aadc4ef6aafc00b22b1844c66aac0076aadc4ef6aafc001484b444a0c0600076aadceef6fafc00f22bb844c66aac2076aadceef6fafc00b484f444a0c0608003602602600802004231002020801400000,
  0xc08040232d240913282008132d280513242004130908011305040113000000000000000000000000000000010000000000000000000000000000000000000000000000010000000000000001000000000000000100000000000000000000000000000001000000000000100100000000000000010000000000000000300c8004500ac0011008000000009001300c8004500ac0016006c44ca66a0000341c8004509adc01300c9226500af001341c8004509adc016aa6cccca66a00007ebedeeef6fafc01300c9666566af0017ebedeeef6fafc01eaa7cccca66a00087ebedeeef6fafc013becbee75f6af0c37ebedeeef6fafc01faafedddf66ad33a07701d01d00102004801002020801400000,
  0xc080406328200813242004430000000000000000000000000080080000000000000000000000000000000000000000000000000000000000008008000000000000000000000000000000000000000000000000000000000000801800000000000000000000000000000000005080480012a0080012a60e6424c018005080480012a00800480444c404c0080052a24c0036a0180012a60e6634c0380052a24c0036a01800480444c404c108007aaa5c8076a2d80012a60e6634c038007aaa5c8076a2d800480444c404c108007eba5ee276f2fc0012a61e663cc038807eba5ee276f2fc00480444c404c1080003702302300112004801002020801400000,
  0xc080407328200813878304230908012300200000200000004084004002401000002000002000000002020004064200007220d4882080380050ac044226c830007220d488208038000a06044cc6c280007230dcc830a2b80050ac144236c830007230dcc830a2b8000a0604ccc6c280007ebadccc32eafc0050ac564636c830007ebadccc32eafc000a060cccc6ca80007ebedcce72fafc005cef56667ec833317ebedcce72fafc008a070dccceca800204502702700142004801002020801400000,
  0xc0804013bf873813bf9b241338300813242004130908011305040113000000000000000000000000000000010000000000000000000000000000000000000000000000010000000000000001000000000000000100000000000000005aac9c6472e21c01102e120602a228015aac9c6472e21c0140048ccce2e0cc007ebedeeef6fafc019aae96661ae63c057ebedeeef6fafc014b85ccfcf2e3dd3207401401400322004801002020801400000,
  0xc0804063383008232420043300000000000000000000000000080000000000000000000020000000000000002280000040080000208402241008900022800000400800002a0244c040484400228804007288140030841e643048b40022880400728814002a2a44c8404844003a9ad6e2f2da940030841e663048b4003a9ad6e2f2da94002a2a44c8c04844003ebedee6f6fa9c0030843e667068f6283ebedee6f6fa9c002a2e64ccc8484c8803501d01d00332004801002020801400000,
  0xc080405300000000000000000000000800000000000000000000000000041000000000000004100800800000702610480422ac0000041008008000001404d848400060001204104aa29020007026104804a2ac001204104aa29020001404d848400060001606984ae6b2a000722e104806aaac001606984ae6b2a0001484d84860006000168edacef6faf400722e104806aaac00168edacef6faf4001484d8486000600001501f01f00802004231002140801400000,
  0xf0e0d0c0b0a09080706050403020101fc0804013cec00e1388800813424002131450145014504000145014501450010014501450145000041450145014504104b6db3e7b1efbeaabbc7b9edbb4fbabab9ef3b6f3be5baaaf3ef9bcf9bef14104b6db3e7b1efbfeebbc7b9edbb4fbbfeb9ef3b6f3be5bbeef3ef9bcf9bef15544b6db3e7b1efbfeebbc7b9edbb4fbbfeb9ef3b6f3be5bbeef3ef9bcf9bef1554405402402400800804400402200001100100,
  0xe0c0a08060402017c0a06013d8904813e0a04013e0c0201360402013d8c018139084141394841013484008131810081394900413141004131444500004444000144450000444400014445000044440001444500004444000bee6fa2a26eeeaaa96ce5a8aae66eaabbe6efaa2aeee62aa3cecf0a88cccc800bee6fa2b26eeeaab97ce5b8bae67eaabbe6efaa3aeee62ab3decf1a98ccdc8000d301f01f00801004400802200001020100,
  0x9490848014100417e0c0a08060402017c0a06013e0806013c6844213e0a04013c0804013e0c02013a0802013604020139084141394841013c6c00613949004131410041342400213060402139c66d82214aa50aa36cc7288be00fa019c66d82214aa50aa36cc7288be00fa00bc7eda2b14aafaabb6de7a8bbebbfabb9ef6f8a3beaa50ab3efcf2a9be11fa1011201b01b00801004400802200001080100,
  0xe0c0a08060402017c0a06013e0806013e0a04013c0804013e0c02013a080201360402013dec01e13908010134240021300001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000014445000444000001444500004410000144450000440000414445000444100043cee7a2ae4eaaaab96eeda8aae4baaabbe66f8a2aeeaa0afbeccf2a84ee10a043cee7a2af4eefaab96eeda8abe4ffaabbe66f8a2beeef0afbeccf2a85ee55a040b6017017008010044008022000010c0100,
  0x9490848014100417e0c0a08060402017c0a06013e0806013e0a04013c0804013e0c02013a08020136040201394801413908010131e140a13181008131e180623848004130a08022306040213144450001444500014445000000000011444500014445000144450000000000036cc72889cccd888be44fa00aaaaaaab36cc72889cccd888be44fa000000000036ec728a9cced88abe44fa22aaaaaaab36ce72a89cecd8a8be66fa0000000000b6ec7a8a9eceda8abe44faaaaaaaaaab3ecef2a8bcecf8a8beeefa0055445544b6fd7a9b9edfda9bbe55fabbbefffabb3edff2b9bcfdf8b9befffa115577557611502202200801004000802400001200100,
  0x9490848014100417e0c0a08060402017c0a06013e0806013e0a04013c0804013e0c02013a080201360402013908414139480141394841013908010131e140a13181008131e1806139490041384800413141004130a080213060402139c44d8003644720014cc5088000000009c44d8003644720014cc508800000000bcc4da083e4c7a0814ccfa88144450009e4cf880b6c4f280becc508800000000bce6da2a3e6e7a2a14eefaaabeccfa889e6ef8a2b6e6f2a2beee50aaaa88aa88bce6da2b3e6e7a2b14eefaabbefffabb9e6ef8a3b6e6f2a3beee50abebaaafeefdf7df7f7f7f7f7f55ffffffbefffabbdf7ffdf7f7f7f7f7ffff55ffffeeffee15501b01b00801004010802400001200100,
  0xe0c0a08060402017e0806013e0a04013c0804013a0802013604020139e86181390801013181008130a080213144450001444500014445000000000001444500014445000144450000000000016c45a021c6c58281644d20a80a080a11e4652801c6c5828964e520080a080a0b6ecda2a3e6e7a2a1ee4faaaeaaaaaeb9e6ef2a89cecd8a8beee5aa081a085a4b6ecda2a3e6e7a2a1ee4faaaeeefeaeb9e6ef2a8bcecf8a9beee5aa0b5e4f5a40a402302300801004040802400001200100,
  0x8c8884800c080417f0e0d0c0b0a09080706050403020101f88840c138c8408138c8804130c080413eeee22226666aaaa44448888cccc0000eeee22226666aaaa44448888cccc0000eeef7b3fe66faeaf75df9bdfcceffffeeeefb7f36ee7eaebdf75fdb9eecd111006201401400800804400002200201100100,
  0x1000000000000000000000000000000010000000000000000000000000000000100000000000000000000000000000001007edf3a7fd6ffaeaff4ffda9ffc7fefefde7ff6b3fed7eaebfef5bcf97efd010000301301300800804400402200201100100,
  0xf0e0d0c0b0a09080706050403020101fc0a06013e0c020136040201348400813848004130000100000000000000010000000000000001000000000000000100000000000108010001020a0a090001000300000101020302090000100300090801080011050ca16065862aeafda401c0c72480414546e3222dc460b0a7e44988856cc0110deee7e2ffe6eaeaffece9ecf7eeeeefe74eeb2e3dce6ebeafe64f8a9f6cc0110deef7e3ffe6fbeaffecf9edf7eeffeff74efb3f3dce7fbebfe65f9b9f6cd1110deef7f7ffe6ffeeffecfdfdf7eeffeff7eefffffdeefffeffe6ffffffecf5f5e06602602600800004400802200201100100,
  0x9490848014100417e0c0a08060402017c0a06013e0806013d8904813e0a04013c0804013e0c02013a080201360402013d8c01813908414139480141394841013908010134840081318100813949004138480041314100413000000000000000010001000000000000000000000000000100010000000000076eefeeeefe6ee6edf46dfcee6ef6eeefeee76eeee6eefe6fdecfd644dcdc5cc76fffefeffe7fe6fdf57dfdef6ff7efefeff76fefe6fffe7fdfdfd745dddd5dc14301001000801004400802200201020100,
  0x1000000000000000000000000000000010000000000000000000000000000000100000001000000000000000100000001000010811424152494049001340434051484162712829a0a1b2a3c0d9808118131007aebdeefdfeefe6efa6bfecffecf7eeed6e772e3fa6adbeafccdf86971e1f1c000401201200801004400802200201040100,
  0x9490848014100417e0c0a08060402017c0a06013e0806013e0a04013c0804013e0c02013a080201360402013908414139480141394841013908010139490041384800413141004131000100000000000000000000000000010001000000000000000000000000000100010000000000000000000000000001000100000000000000000000000000010001000100010000000000010001000100010001000100000000000100010001023102298aa98aaaa89aa88320132001023102298aa98aaaa89aa883201320054635426dcaedcaefe89fecc7645764454275462dceadceafecdfe8876017600756bdf2fdcaffeaefe8bfecff6ef7eeedfa775e3feebdceafeedfea97e01f600756fdf6fdceffeeefecffecff6ef7eeedfe775e7feefdceefeedfeed7e45f64410702c02c00801004400802200201080100,
  0x1000000000000000000000000000000010000100010000000000010001000000100001000100000000000100010000001000034eb7eeebcefbe6ede6b9ecef6cffeeefee7b4e2fe6bfceabecdfe681ee116c000300c00c008010044008022002010c0100,
  0xe0c0a08060402017c0a06013e0806013e0a04013c0804013e0c02013a080201360402013484008138480041300000000000000000000000000000000000000000000010000000000000001001000100010000000100010001000001010001000100001001000100010000110142412029404aaaa3404180814840010108a3020182201009a0090803208011074ee3626dce6aeaefe649c8cf6cca4b4d4eeb2a2fc66abaafec4b8a876ec011074ef7e2edce7beaefe659ecef6cdfefedeeeb3e3fe6efbeafecef9a97eee111074ef7f3fdce7beaefe659fdff6cdfefedeeeb3f3fe6efbeafecef9b97eee11107fef7f7fdfeffeefff6fdfdfffcffefedeeffbfbfe6ffbebfecffbfb7eef5b5a0a702c02c00801004400802200201100100,
  0x9490848014100417e0c0a08060402017c0a06013d8904813e0a04013c0804013e0c0201360402013d8c018139084141394801413948410139080101348400813181008139490041384800413141004131000100000000000100010000000000010001000000000001000100001010100dce6fe6eabaeaaaef6cc7eee44004400fe6edce6aaeaabea7eeef6cc11011100dce6fe6ebfafbeaef6cc7eeeeeefeeeefe6edce6faebfbea7eeef6cc55115510dce6fe6ebfafbeaff6cc7eeefefffefefe6edce6faebfbeb7eeef6cc55115510ddf6ff7fbfefbeeff7dc7ffffefffefeff7eddf7faeffbef7ffef7ddfffffffe12501c01c00801004400802000201200100,
  0x100000000000000000000000000000001000000000000100010000000000010011000000000001000010000000000010110007ce7deee3f7e7e2ef66dfecede8f9ededeef7ce6faabbbeafecff66cb1e1f1a000300f00f00801004400802040201200100,
  0x9490848014100417e0c0a08060402017c0a06013e0806013e0a04013c0804013e0c02013a0802013604020139084141394801413948410139080101394900413848004131410041344004400100010000000000010011000440044001000100000000000100110005466546632aa32aabaccbacc980198005466546632aa32aabaccbacc9801980074e7de6e3aaf7eaebacdbaeedaef9eeede6f74e6f6ebb2eabaefbaccbc01f80074e7de6f3baf7faffecdfeefdbff9ffede6f74e7f7ebb3ebfeeffecdbd11f910feeffeefffefffeffeeffeeffffffffefeeffeefffefffeffeeffeeffffffffe10502002000801004400802080201200100,
  0x100000000000000000000000000000001000000000000000000000000000000010000000000000000000000000000000100001000100000000000100010000001000010001000000000001000100000010000d4e6feeeba6fbe2efe6c7ecefa8ffecefeeed4e6f6abf2ea7ecefe6c1ce118a000400e00e008010044008020c0201200100,
  0xe0c0a08060402017c0a06013e0806013e0a04013c0804013e0c02013a080201360402013484008138480041300000000100000000000000010000000000000001000000000000000100000001000000010000000100000001000001000000000100001000000000010000110546e0c263223aaaa7e44260c98890010148edc463020a1a09e0456cc9080011074eefe6e3b6baeaefe647eeedb8beefedeeedce6f6a7ebeafecef6ccbced011074effe6e7b7bfeeffe657eeedbdbfefedeefdce6f7f7fbeafecff6ccfdfd51500a501d01d00801004400802100201200100,
  0x9490848014100417e0c0a08060402017c0a06013e0a04013e0c020136040201390841413948410139080101318100823949004131410042300000000000000000000000000010000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000001000100220022009a8a9a8a220022000001000022002200b8a8b8a82200220001000100fe44fe449a8a9a8a76cc76cc22232222fe44fe44b8a8b8a876cc76cc01000100fe64fe46da8a9ecf76cc76ee66676667fe46fe64bcecf8a976ee76cc01010100fe74fedffababefff6dc7effeeffeefffedefe75befefabb7efef6dd777777760c601c01c00801004000802400201200100,
  0x9490848014100417e0c0a08060402017c0a06013e0806013e0a04013c0804013e0c02013a08020136040201390841413948014139484101390801013181008139490041384800413141004130000000010001000000000000001000000000000100010000000000000000000108810881000100098009800000100001088108810001000980098000101010054ee54ee3a083a08dc66dc66eecdeecc54ee54eeb280b280dc66dc66ab89ab8874efdeee7b2b3f6edce7fe6efeeffeeedeef74eeb7e7f3a2fe6fdce6bbabbbaaffefffee7f7f7f7fffefffeefefffefeffefffeef7f7f7f7ffefffeebbbbbbba11501601600801004010802400201200100,
  0x1810081300000000000000000000000000010000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000012001200102010201200120080a180a0120012001808180812001200010101005ee4deee3a687a28d6ecde6ea6a5a6a4deee5ee41c2c1829de6ed6ecc1e1c1e07ee4deef3b7a7f3fd6ecfe6fbeafbeafdeee7ee5fdbdb9f9fe6ed6ede1e1e1e001601f01f00801004040802400201200100,
  0xc0804013e0c0201360402013848004130000000010000000000000000100000000000000000010000000000000000100000000001000100000000000010000000000000010001000000000000000010010220800302210009020120001200010000a3000100218081022108082a2011074eefa483a3a9c8cdce6368cabaac2d058eafe443626b8889e26f6cceaea011074eefecc3a7b9ecddce67ecebfaefededeeefe64f6b7f8a9fe6ef6ccfaeb111074fefecf3b7b9fdfdce67eefbfaffefedeeefe65f7b7f9b9fe6ef6cdfaeb111004602902900801004100802400201200100,
  0xc0804013888008131810081314100413000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000010000100a10003222302018021000000000001a00100098889080120810000011001014ae14ae362632229c269c26aaaaabaabe04be049c8c9888368c368c011100105eee54eef6a6b2e2de6edc66eaeaebebfe4efe44bcecf8a87ece76cc01110010deee74eff7e6f6e7fe6edce7faeafbebfecefe65fdecfced7eeef6cd5151515004702402400001004800802400201200100,
  0xe0c0a08060402017c0a06013e0806013e0a04013c0804013e0c02013a08020136040201388800813181008131410041300000000000000000000000000000100000000000000000000000000000100000000000010001000000000000000010000000000100010000000000000010000000000001202120200000000000001000000000018081808000000000001000054e454ee32223222d464dc6650415140f444fe449888988874c476cc0001000074eedeee36273222dce6fe6ef0e1fbeafe64fece9c8d9888f6cc7eeea1b1abba74eedeee7e3f3b7bdce6fe6efeefffeffe64fece9edfdb9bf6cc7eeeabbbabbafeeffeee7f7f7f7ffeeffeeefeefffeffeeffeeedfdfdfdffeeffeeebbbbbbba0b701f01f00011004800802400201200100,
  0xe0c0a08060402017c0a06013e0806013e0a04013c0804013e0c02013a08020136040201388800813181008131410041300000000000000000000000000000000000000001000100000000000000100001002100010001000100210000202010012001000100010001200100000010000506250e230607828d0625062aaaaabaa7240f2401808180872c072400101040456ee74ee3a6a7e2efe66dc66baaabfaefe46fe64b8a9b8a876ee76ccc5d5cddc56eefeee7e6e7e6efee6de6ebeafbfaefe46feeef9b9bdfdf6ee7ececdddcddcf6fffefffefffefffef7fefffeefffeffef7fefffbfbfdfdf6fffeffdfdfdddc0b601f01f00021004800802400201200100,
  0xe0c0a08060402017c0a06013c080401360402013141004130000000000000000000000000100000000000000000000000000000000000000100010001000100000000000010000000000000010001000000000000001000014aa14a01022122098669c620baa0aa010441a441088188032cc36c800110e1074eedeea32a67ee3dc66dee6afeaaeeabecebe64d8ec9ea976ec7eccfe11fe107feedfef3fff7ffbdceefee7efefeeeffefffef5dfff9ffbf6ee7eedfe15fe1005501a01a00081004800802400201200100,
  0xf0e0d0c0b0a09080706050403020101f28200813848004130000100000001000100010001000101000001000000010001000110010001110fee67a6ef6eebeaa76ce9acfde66febafe6eb6e67eeefaaadcecfdecfccc1110fee77e6ff6effeab76effeeffe67febbfe6ff6e77eeffeabfcedfdedfced753003301301300800204400002200801100100,
  0xf0e0d0c0b0a09080706050403020101fc0a06013a090301360503013b0a0101370601013302010132820081384800413424002134000144040001400400004404000040040001040400010004000004040000000dce05440f4c8bca856ea8ecafe42e6a2fe42b2e256eada8af4c8e8e8dce00000feebfffffeebffabdeebcecffecbeeabfee3f2f3f6ebfaabf7cbebebdfe3c3820a301301300800404400002200801100100,
  0x9490848014100417e0c0a08060402017c0a06013e0806013e0a04013c0804013b8902813e0c02013a080201360402013b8a01813908414139480141394841013908010132820081318100813949004138480041314100413fee6fe3af6ee7eaa47cece9bee66eebafe6efeb27eeef6aaecec65b9cdcccd10fef6fe3bf7ee7fba57cfde9bfe67febafe7efeb37feef7bafced75b9ddcddd1014201201200801004400002200801020100,
  0xe0c0a08060402017c0a06013e0806013e0a04013c0804013b8902813e0c02013a080201360402013b8a0181390801013282008131810081342400213000000000000000000000000000000000004000000000000000400000000000000000000000000001000100010001000000400000000000010041000100010000040000000400000104010001041100000450000004000001044100010411000faeefa2bfaea7eaa5aeefa8afa4bdeaaf667f2a37aeafaaefccd59a8d1e1f004faeffe2ffeee7eab5beefe9efe4fdebaf667f6a77eeefaaffccd5dbcd5e5f114feeffe3ffeee7fbf5ffefe9ffe5fdebef767f6b77eeefebffcdd5dbdd5f5f5140e601901900801004400002200801040100,
  0x9490848014100417e0c0a08060402017c0a06013e0806013c6844213e0a04013c0804013e0c02013a08020136040201390841413948014139484101390801013c6c0061394900413848004131410041342400213060402130044000000000000104410000000000000440000000000001044100000000000ee6fee2af6aa7eea54cffe8afcabdeaaeee7eea27eaaf6aefeed54a8de01fc44fe6ffe2bf6ab7eeb55cfff8bfcabdebafee7fea37eabf6afffed55a9de01fc54fe7ffe6ff6ef7efb55dfffcffcefdebafef7fee77eeff6bffffd55edde45fc5414402002000801004400002200801080100,
  0xe0c0a08060402017c0a06013e0a04013e0c0201360402013908414139484101394900413141004137ae63e2abeeebeaa98cefe8afc66deaab66ef2a2faeefaaafeec98a812cc3000091011011008010044000022008010a0100,
  0xe0c0a08060402017c0a06013e0c02013a08020139080101342400213000000000000000000000000000100000000000000000000000000000001000014401c009448948804ea060a24432e221c40140014c01400a640a4a00e6104007eef3e2eb6eabeab84efce8eec4beeabbe67fea6feeaf6afeecda4ac0ee10c04063013013008010044000022008010c0100,
  0xc0a06013e0806013c6844213e0a04013e0c02013a080201360402013282008138480041306040213000000000000000010000000100000000000000000000000100000001000000010000000100000001000000010000000100000001000000010000000100000001404100014041000544400005444000050401000504010001000000010000000bee63e2ab6eebeaa54ecce8afc44eebafa6ef2a27aeefaaabacea8a99aee0010fee63e3bf6eebeea55ecce8bfd44eebafe6ef2b37eeefaaefecea9a9deee0154fee63f3ff6eebffa55eddfcffd45ffbbfe6ef3f37eeefbbefeceb9a9deee11540a602802800801004400002200801100100,
  0xe0c0a08060402017c0a06013e0a04013a08020132820081384800413000000000000000000000000000000100000000000000000000000000000001010444400100044001044440010004410104444001000440010444400100044103266ee22baaa66aa98cc468b1000ce123266ee22baaa66aa9ace45881202cd107a6efe3bbeaa7ebb98fdce8bfc99eebbb6e6feb3faaaf6bbfedf65a91233cd1006401601600801004400002200801120100,
  0xe0c0a08060402017c0a06013e0806013e0a04013e0c02013a08020136040201394801413282008134240021314444000140440000444500004045000104040001000400000405000000050005e46f000b6ae58a884ccfa8beca4d2a3bce4d2a2d48cfa8ae6ee58a80e06f0007e76ff2fb6ae7fab87cffe9fefb7debbbefef2a3feaefaafeeee5bba0e1ef3160a301601600801004400002200801140100,
  0x9490848014100417c0a06013c6844213e0a04013e0c0201360402013908414139080101318100813c6c00613949004131410041342400213060402130000000000000000dc44dc00000000000000000000000000dc44dc000001000076ee76aabeaabeaafc44de22aaabaaaa76ee76aafaaafaaade66fc0010011010f6ee7eaabeaebeabfc45deaaeeefeeaa7eeef6aafaeafaabdeeffc0054555454f6ff7eabbeaebefbfd55dfeffeeffebb7efff6abfaeafabfdffffd45555555540e401c01c00801004400002000801200100,
  0xc0a06013e0806013e0a04013c0804013e0c02013a08020136040201390841413948014139484101390801013181008139490041384800413141004130000000000440000100010000000000000000000004400001000100000000000fe66fe223a6e3a2a10cc1088aaefaaaafe66fe22b2e6b2a210cc108889cc8988fe66fe227a6e3e2a74cc56bbbaefbabafe66fe22b6e6f2a256ee749999cd9998ffe6ff7f7f6e7f7fffefffbbbaeffebaff6efff7f7e6f7f7ffefffbbddcd99980f401601600801004400002020801200100,
  0xe0c0a08060402017c0a06013e0a04013c0804013e0c02013a0802013604020139080101318100823424002230000000000000000000000000001000000000000000000000000000000000000100010001040100010001000004100001000100010401000100010000040000014643602584818081444140080c1c08036461420184818081444140080c0808054e4fe0a7c683c2854e4fe0a86c3c683fe4e54a01a4a1a0afe4e54a0a0e0a0a0f6eefe2a7f6e3f2b5ce4fe8a9edfde8bfe6ef6aabaeafaaffece5ca0e1e1a1a4feeefe2f7f7e7f7bfef7febffefffefbfe6efeafbafafabffefffeb7e3f3a3a60a601d01d00801004400002040801200100,
  0xe0c0a08060402017c0a06013e0806013c6844213e0a04013c0804013e0c02013a080201360402013c6c00613848004134240021306040213000000000000000010000000000000000000000000000000000010000000000000000000004000001000000000000000000000000004000000001000004400005040140000400000544410000000001014045000000400001000541000440010fae63eaa3a6ebaaa54ec9aaa8bcfaababe6ef2aab2e6baaabacefc10a8ec0110fee67eaa7a6fbeea55ecdfab9bcffebafe6ef6aab6e7faaeffcefd11fced1154fee67ebb7e7ffefa55fddfbbdfcffebafe6ef6bbf6f7febeffcffd11fced55540d601c01c00801004400002100801200100,
  0xe0c0a08060402027c0a06013e0806013e0a04013c0804013e0c02013a080201360402013848004530000000000000000000000000000001000000000000000000000000000000010004400000000000000440000000000100044000000000000004400000001001044cccc009c881400dc4444884400cc9844cccc00d8885000cc4454880001889866eeee22beaa3622dc44568a4400ecb866eeee22faaa7222de4654882021889876eefe22beaa3622dc6456aa4602eeba76eefe22faaa7222fe46748820218898f6eefe2bbeaa3e6edc64deabcf8beefe7eeefea3faaaf2e6fece7489202189dc09602c02c00801004400002120801200100,
  0xe0c0a08060402017c0a06013e0a04013c0804013e0c02013a0802013604020139480141342400213000000000000000000000000000000000000000000040000000000000004000000000000000000000000000000000000000000000004000000000000000400000000400010001000000050000000000040400000100410005040000000040000604470089286120250445800010400005864402010041000504c500000048180fac6f0089a8e3e2af04cfa826b2ece8a58e4d2aaf4a45808d2ee58a00c0ca1a0fee6fe2abaae3e3af44cfe8aebbece8b7eeef6aaf6a6fabbdefe5ca00c1ca1a0fee6fe2bbafe3f7af65efe9bfbfefeeb7efef6abf7f6faffdefe5ea33c7db1e409702502500801004400002140801200100,
  0x9490848014100417e0c0a08060402017c0a06013e0806013d8904813e0a04013c0804013e0c02013a080201360402013d8c01813908414139480141394841013908010134840081318100813949004138480041314100413060402131000100000440000100010000000001010001000004400001000100000000000dcc4dc08084c5c08d4cc5c88dc88dc98dc4cdc80d4c480805cccd48888888888fee6fe3a2b6f7e2bf6ee7ebafeeffebafe6efeb2f6e7a3a37eeef6baabefabbafff6ff3a6f6f7e7ff7fe7fbafeeffefeff7effb2f6e7e7f77ffef7baefefeffe15401501500801004010002400801200100,
  0xe0c0a08060402017c0a06013e0806013d8904813e0a04013c0804013e0c02013a080201360402013d8c0181390801013484008131810081300000000100000000000000000000000000000000000000000000000100000000044000010440000004400000000000000440000004410000044000010001000d4ccfe2a7a6e3a3adcc47eaaaeabbaaafe6ed4888ccc99887eeedc80d0819180f4edfe2b7b6e3a7afce57eabbeabbafafe6ff4a9bcecb9ad7eeffca1f1a1b1a4f4edfe6f7b7f7e7afce57eefbeeffefafe6ff4edbcfdfdbd7eeffce5f1e5f5b40d502002000801004040002400801200100,
  0x9490848014100417e0c0a08060402017c0a06013e0806013e0a04013c0804013e0c02013a0802013604020139084141394841013908010139490041384800413141004130604021344cc448810cc1088444444221022103244cc448810cc10884466440010001000dcccdc8832cc3288764476aa98aa98badcccdc8832cc328876ee760098009844feedfe8b72cf368b764576abbeabbebafecffea936ed72a976ef7601fa01fa54feeffeef7fef7feff6677eefffefffbafeeffeeff7eff7ef7eeff667ff67ff7610401801800801004080002400801200100,
  0xe0c0a08060402017c0a06013e0a04013c0804023e0c020136040201390801023000000000044000000000000000000000000000000440000000000000000000010001000004400001000100000010000100010000044000010001000000100005e205408024c4608d4a056004401440054085e20c46480205600d4a00aa10ab05e645628027c4628d6e4562046214660566c5e20c67482205664d6a00aa10ab45eecde288a7cce28d6e4dea8cea9cee9de6c5ea8c6fc82a8deecd6a00aa10ab45efcfe2b8a7ece2bf6f4deabeeabeeebfe7e5ea9e6fca2a9defef6a10aa10ab45efcfe2b9b7fdf7ff6f4deabffabfffbfe7e5ea9f7fdb3fddefef6a11ba11bb407702c02c008010040c0002400801200100,
  0xe0c0a08060402017c0a06013e0a04013c0804013e0c020136040201348400813848004130604021300000000104400000000000010000010000044001044000000004400100000003244008810448888106688003222001032445488104488881066dc0032220000f644dc8a10448a8b54e6de883a2a88987e4454a81044a9a8546efc00b2a20110fee6fe8a7a6fdecff6eedeaabeaafebafe6e55b8b6e7a9a97eeefd10faaa0154fee7fe9a7e7fdecff6efdebafeeefebafe6f55bbf6f7efbb7eefff11feee455409501f01f00801004100002400801200100,
  0xe0c0a08060402017c0a06013e0806013e0a04013c0804013e0c02013a0802013604020139480141348400813000000000000000000000000000000000000000000001000000000000000100054001000004400005400100000000000540000000044100054000000000010005ec470288ace3828d44e782088883060dccea42080c43020decc24a00a0ab0a45ee6fa2a8acf3e2bf64e7aaaeebabeeafeceb4a8e6e7f9a8deeebca00a1af1a45ee6fe2a9acf3e3ff64e7eaafefebeeafecef4a9f6e7f9e9deeefca11a5ef1a45ef6fe7bdfcf7e3ff65e7efbfffefefbfedef5adf7e7fde9defefda55f5ef5b40a602602600801004140002400801200100,
  0x9490848014100417c0a06013d8904813e0a04013c0804013e0c0201360402013d8c018139084141394841013484008131810081384800413141004130604021300000000000000000000000000000000000000000000000000000000000000105466542288cccc88764476002222222254665422cccc88887644760000000010fe66fe228acede8b76ee76aaeeaaeeabfe66fe22fceca8a976ee76aa00450010fef6fe3b8acfdecff6fe7ebbfebafebbfe7efeb3fceda8ed7efef6bb555555540f401c01c00801004200002400801200100,
  0xe0c0a08060402017c0a06013e0806013d8904813e0a04013c0804013e0c02013a080201360402013d8c01813908010134840081318100813000000001040000000000000000000000000000000040000000000000000100010441000104000001044100000010000104410000005100010441000100110005ee6fe8a7a6e3a2af64edeaabaabaeaafece5ea2acedb9a8deeef60ab1a1f0a05ee6fe8a7b7e7a3bf64edeaafaefbefafece5ea2bcedbdb9deeef60ab5e5f1a45ee7fedf7b7f7e7ff64fdefffeefbefbfecf5ef7bcedfdfddeeff65ff5e5f1b40d501c01c00801004240002400801200100,
  0x9490848014100417e0c0a08060402017c0a06013e0806013e0a04013c0804013e0c02013a080201360402013908414139484101390801013949004138480041314100413060402130000000000000000000000000000001000000000000000000000000000000000104410000044000054cc548888008810104410000044000054cc5488880088005466762232cc3288dceedcaaba22ba327666542232cc3288dceedcaaba00ba4454e6fe2a7ace3e8bfceedeaabeabbebafe6e54a2b6ecf2a9deeefcaafa01fa4454e6fe2b7ecf7e8bfceedeabfefffebafe6e54a3f6edf6a9deeefcabfe55fe5477efffefffffffffffefffefffffffbbffef77efffffffffffefffefff77ff7610601b01b00801004280002400801200100,
  0xe0c0a08060402017c080401390801013f4e4d682825ec61a7c4e5e286c836c92d6c6f4a0e47ca0385e6c7c0a0aa10aa003100a00a008010042c0002400801200100,
  0xc0804013484008138480041306040213000000000000000000000000000000100000000000000000000000000000000054ec6e0010440203fc44442a3a2a00101046e6001044a9a8124444a2b2a2010054ecfe2b7a7edecffc447eabbeaafebbfedefea3b6f6a9b9defef6abfaaa011004301301300801004300002400801200100,
  0xe0c0a08060402017c080401394801413484008130400000000440000040000000000000040000000004410004000000000001000c44410020246180844c4120000001000544c1200004410005c44100202029080d44cb88a8ace3e2b5cc49aa8eca8b6a2f66e1aa0e4e459087ee6b00a0a0ad180f4ecfe8b9adf3e2ffce4deabfebabeebfe7e5ea3f6f7f9e87efef60b1a1af1a404401d01d00801004340002400801200100,
  0x9490848014100417e0c0a08060402017c0a06013e0a04013e0c0201360402013908414139080101318100813848004131410041306040213dc44dc00106e102adc44dc0000aa00aadc44dc0010e610a2dc44dc0000000000fe66fe227a6e3e2adc44dcaaaaaaaaabfe66fe22b6e6f2a2dceedc0001010110fee6fe2b7e7e7e2bfc54deabfeeffebbfe6efea3f6f6f6a3defefc01cd33cd760c301901900801004400002400801200100,
  0x9490848014100417e0c0a08060402017c0a06013e0806013e0a04013c0804013e0c02013a08020136040201390841413948410139080101318100813949004138480041314100413060402130000000000440000100010000000000000000000004400001000100000000000544476009a449a00766676227601761076445400b844b800766676222200220054ecfe8adace9e8a76ee76aafeeffebafece54a8bcecf8a876ee76aaaaaaaaaa54ecfe8adacf9e9bf6ef7ebbfeeffebafece54a8bcedf8b97eeff6bbabababfe76eefeefdfdfdfdffffffffffeeffebbfeee76effdfdfdfdffffffffffabfffe11501a01a00801004410002400801200100,
  0xe0c0a08060402017e0a04013c0804013a080201360402013908010131810081300000000000000000000000000000000000000000000000000000000100010001000100000c000800000000000810080100010000004000000000000100010005ec45c0a08c448807ce45c083aa73ae25c4e5e8026e622a25c4c7ca011c011845ee6fe8a8acece8afce47eabbeafbefafece5ea2e6e6a2a37eeefca1f1e1f1b47ef6fe8bdadfdedbfee57eabbeafbefbfede7ea3e6f7a6a77eeffea1f1e1f1b407501c01c00801004440002400801200100,
  0xe0c02013604020138480041306040213000000000000000000000000000000000000000000440000000000000000000054cc7e228bcd102254cc1222b28810321044f6223045102254ccfc003a88010054fcfe2babdf3e3bf6eedeabbeaafebbfecefea3fcedf2b37eeefe21faaa015604301201200801004500002400801200100,
  0xe0c0a08060402017c0a06013c080401360402013948014130000000000400000000000000000000000000000000400000000000000000000104c5080504400801404108000080480104c1400044c00805048108000085000d44cf882534e8080344e7ea22a2a9e82f66e16a0bc6ca2a2da6c5c80080871a0f6eefe8b7b7feeeff65e7eabeebabebbfe6e5eb2bcfca2e7defefea32a3af1a005401801800801004540002400801200100,
  0xe0c0a08060402017c0a06013c0804013e0c0201360402013484008131810081314100413828002130604021300000000004000000000000000000000000010000004000000001000000000004c44500010442222444c5000100090805e4450000044a8a8544e5000000100107e445e221246b2a2546e760a9a8abaaa5e4e54a888cca8a85e4efc0000010010fe4efea2b6e6f2a25eeef6aabaaafaaafece54a8fceca8a8deeefc0001111110fe6efea3f6f6f6e37eeef6abfaeafaabfede54a9fcedb9a9defefc01155571740a502602600001004800002400801200100,
  0xe0c0a08060402017c0a06013e0806013e0a04013c0804013e0c02013a0802013604020134840081318100813141004138280021306040213000000000000000000000000000010000000000000040000000000000000000000040000004000000004000010001000000010000044000000001000000000007464700010440000746450201000100014e4100000440000b444100000000000f4e4fe0032663020f4e454aab8a8580854ecf8888acf8080fc44d8a8a2a20212fee6fe223a6e3a2af6ee76aafeea7a2e54ecfe8a9ecf8b8bfc44deaaaaab8292fee6fe2a7e7f7a3bf6ee7eaafeeeffbf54ecfe8adecfdb8ffc44deaaababbbbafee6fe2f7e7f7e7bf6ee7eafffeeffbf54ffff9bdedfdfcffe55dfbbbbbfbbfe0d702502500011004800002400801200100,
  0xe0c0a08060402017c0804013604020134840081318100813141004130040000000040000004000001000000010000000004000001000000000000000d666362232661c0876c63622baaa988876461488a0e4b9a856669c00c4818c98fee6fe2b7a7e7e2ff6ee7eabfeaabefb76dedeb9b8fdfdb9de76fc9bcdd9cd9806301401400021004800002400801200100,
  0xe0c0a08060402017c0a06013c0804013e0c02013604020134840081318100813141004131840000010441000104800001000202050481400004400005840140000000212fc6c9c22b0e4b2a27cec3688b8a8b6e25ccc548888cc8e8adc4cdc0066236632fe6efea3f2f7b6b77eeef6abfeeebeebfcfc768bdacfdfcffcfcde237773663208301701700031004800002400801200100,
  0xe0c0a08060402017c0804013e0c02013604020131410041306040213004000000040100000000000000000001000000000400000104000000000000050640ea21044102050ec54a0922812aa50c456a88b4408a050e6140068010c10dc6edea27a6416a076ee56a8baaa9eaa54cc5ea88bc48ea0d8ee5e00ee016e10fe6efea37ef63fa3f6ee7eabfeeebebf55defea9fbeddea9fcffde31fe11fe5006401c01c00081004800002400801200100,
  0xe0c0a08060402017c0a06013e0806013e0a04013c0804013e0c02013a08020136040201314100423000000000000000000000000000000000000000000040000000000000001001000441000104410000404420010001200140050080144000890441200200122183664d6081066122044cc562818a052c8544c56888d4c82889c44d20822092298fe66fe28f666f22276ee76a898aadae8d4ce56a8cdec8288fc64d60822892298fee6fe2af67ef62b7eeef6aafaaafaeadcce76a8cfed8aa9fc66de88229d3298fee6fe2bfe7ff77f7eeef6abfeeefffbfefff7bdfffffefdffffffbd36dd7298096021021000a1004800002400801200100,
  0x100000001000000000000000000000000000000000000000000000000000000010000000100def76a7ff6dfbeabf67f9adf7ef7eeab7edfa6f7de7ffaabfcfdfdfdfcfd010000301301300800604400402200801100100,
  0x10000000000000000000000000000000100000000000006eb6eefbf63efeead79ede5aeeb76eeaeebe6ef3febef66afc3cf5f84d9dcdc000201201200801004400402200801020100,
  0x400000000000000040000000000005abefedafe1adefaebbeee6aeebb6eeaf69756f2debafa5aec3cede865b1e1e05ebfffdfff1edffbffbefe7efebf7ffaf79756f7debefe5ffd3dfdfc75b5f5f400301a01a00801004400402200801040100,
  0xe0c0a08060402017c0a06013e0806013e0a04013c0804013e0c02013a080201360402013d6c01613908010134240021300000000000000000000000000010000000000000000000000000000000100004e3eee7ae6eaceaae49eeedaecab6eaaeeb64ef2ceaae6aeeebce4f86e41ec045e3ffe7bf6ffdeebf49ffedbfcbf7eebfeb75ef3debff6effebdf4f97e55fc440b301801800801004400402200801080100,
  0xe0c0a08060402017c0a06013e0806013e0a04013c0804013e0c02013a08020136040201390801013000000000000000000000000000100000000000000000000000000000001000012b656e29e2e9e6af81cbc48748574c056b612e2da2eda6abc1cf848308530c05eb67efbfe2edeebfc9efe5bfca7feeaf6bed6f3deaefe6bfe3cfcf9768d74c0093015015008010044004022008010a0100,
  0xe0c0a08060402017c0a06013e0806013e0a04013c0804013e0c02013a08020136040201390801013424002130000000000000000000000000001000000000000000000000000000000010000000000000010000000100000000100000000000000100000001000000001000004924e42a41aa64a4438044844114ce06e1024c0461044408410c4600cb1044066be6e4bf61afefa54be5e7ae43beeeaee16e6e37eb27656fe34f4f04eb144646ebf6edbf61afefad4bede7becbbeefaee97eef3febaf65efe3cf4f94eb14cf4eebfeedbff9afffbddbfdffbecbbeefaee9feefbffbaffdeffbdfdf9ceb9ccfc0a6027027008010044004022008010c0100,
  0x5fb76e7bf71ffeebf5bddedbfdb5eeebfe9ee2f3debefaeefe3ef9f87ebe414400100b00b00801004400402200801100100,
  0xe0c0a08060402017c0a06013e0806013e0a04013c0804013e0c02013a080201360402013d6c016132820081342400213000000000000000000000000000000000000000000000000000001000000010000000000000000000000000000000000000000000000000000000100000001002636aa0a262602a204146160a4a46968a2ba42622a226242283021a00008a1202e36fedab6eedefad49cff7aeca47ffaeebe52f2feaefa5ebebef9f80e4ef1f46e36ffdff6fedffad5ddff7fedb57ffaeefe57f3febeff5efebefdf94e5ef5f4ffbfffdfffffdffadfdfffffffbffffbffffdffbffbfffdefebefffbdedefffe0b601a01a00801004400402200801140100,
  0xe0c0a08060402017c0a06013e0806013e0a04013c0804013282008130000000000000000000000000000000000000000000000000000010000000100000000000000000000000000000000000000000000000000000001000000010000000000000000000000000000000000000000000000000000000100000001006a2e5e5a6e2a1e1ac88cbefacc88febae6a696d2e2a2d69246067570420235306abe7e5bfe2a9ebbd89cbefbeca8febbe6b69ef3faaaf69bfe3ef5f842823d307fff7e7fff7ffefffcfcfefffcfcfefff7f7fef7fffff6ffff7ff5fc77f77d7406601601600801004400402200801160100,
  0xc0804013d6c0161390801013181008134240021300000000000000000000000000000000000000000000000000000000000100000000001004000400000000100000000000000010400040000000001000010000f61edefabeaabeaafcb47efaeeabeeaadebef65afaaafaaa7ebefcf044414404f61fdefbbfbebfabfcb57efbefafefebdebff65bfbbafbeb7ebffcf15555555405401401400801004400402000801200100,
  0xe0c0a08060402017c0a06013e0806013e0a04013c0804013e0c02013a08020136040201390801013181008130000000000000000000000000001000000000000000000000000000001000100001000000004004000100000000100000010000000040040001000000100010012161242000444403034306000010000121612424404004030343060010101005e96deca6e2e6e6af4bcfc68aaafaaeade9e5ec2e6a6e6e2fc3cf4e8898d89c87e96defa7e3e7e6bf4bcfe7aeabfaeeadebe7ed2f6b6f6e3fe3ef4f88d9dc9c8fe9edefb7f7e7f6ffcbcfefbeebfeeeadebefedbf7f6f7e7febefcf9cd9dcdc80a602402400801004400402020801200100,
  0xe0c0a08060402017c0a06013e0806013e0a04013c0804013e0c02013a080201360402013908010131810081342400213000000000000000004000400001000000000000000000000040004000000000040004000001040400400040040110050400040000000000004000400011001004490ce4a2232627244b4ec08c89988d8ce1a44c0aabaaaeaec1c44a00111014056befeda6e3e6e7afcb4fe7ade9fdedafe9e56faeabaaaeefe3efcf0a1b1e1f456befeda6f3e6f7bfcb4fe7ede9fdedafe9e56faeebaeefffe3efcf4f5b1f5f4ffbffffbfffefffbffbfffffdfdfdfdaffbffffbeebeeeffffbffffffdbdfdfc0b601c01c00801004400402040801200100,
  0xe0c0a08060402017c0a06013e0806013e0a04013c0804013e0c02013a0802013604020134240021300000000000000000000000001000000000000000000000000000000000001004014000000000000401400000100000000044040000400000004404000040100521640c02a3a060250b4406041104c08c0145252441460206014f050041401005eb6defa6a3ffeaaf4bc7efadb9eeeaafe9ef65ae6b6faaefe3efcf0fcbc41045ebfdefbfebfffebfcbd7efbdf9fffebfe9ffe5bf7b7feeefe3ffcf9fdbdd5c409501a01a00801004400402100801200100,
  0xe0c0a08060402017c0a06013e0806013e0a04013c0804013e0c02013a080201360402013d6c016134240021300000000000000400000100001000000000000000004000010100000000401400010440000000040040050100100000044100000000400005010040000040140ba12fe422a2a6e7aa42cf27aebaa8e9a56be12aae6a6a2b27ab22ca004046170fe16fedaaaee6e7af4bcfe7aebae8fdadebe56fae6a6aafe7ebefce00d4ce1f4ff16ffdbfeff6e7af5bcff7befbfdfdbdfbe57fbf6b7eefe7fbefdf14d5cf5f4ff9effdffffffffbffbefffbffbffffbdffedffbffbffffffffefffffdfdfdfc0a601f01f00801004400402140801200100,
  0xe0c0a08060402017c0a06013e0806013e0a04013c0804013e0c02013a080201360402013000000000000000000000000010000000000000000000000000000000000010000000000000000000000000001000000000000000000000000000000000001004616ceda2622aebae4b46e7a6d28c490ce9e4652eaaa62326e3ee4f080802938769ffeda7e3feefbfcb57efaefbfdedbdebfde72febfe6f3fe3ff4f8c4957d7808401501500801004400402160801200100,
  0xe0c0a08060402017d8904813e0a0401360402013d8c018139080101348400813181008130000000000000000000000000000000000000000001000000000000000000100f4bcfe7ada9e8edafcb47efaaeaaeaaafe3ef4f8acbcf8f87ebefcf041110500f6befe7bdf9ededbfeb67efbefaffeebfe3ef6fbfcfcfdfd7ebefef3dfdfcfce08301101100801004000402400801200100,
  0xe0c0a08060402017c0a06013e0806013d8904813e0a04013c0804013e0c02013a080201360402013d8c01813908010134840081318100813000000000010000000000000000000000000000000000000000000000000000000100000203020200010000040010400001000002034207000100000010000005eb6feda793c2c78f61edefa64316420fe9e5ef2a4b4f1f0debef65a212121205eb6feda7f3e6e7af61edefafebfefeafe9e5ef2e6b6f7f2debef65aaffbebaedfffffdffffefeffffdfdfffffbfffebffdfdffffebffffadfffffdfefffefee0d501701700801004010402400801200100,
  0xe0c0a08060402017c0a06013e0806013e0a04013c0804013e0c02013a0802013604020139080101300000000000000000000000000010000000000000000000000000000000100000000000000000000000000000001000000000000001000000000000000010000023000080214465000b0020000a900a80018022046140240021000a0004100045ebc56782a146e50d6b456f826ab26aa563c5ef8e614a25056bcd6f0624162045ebcfe7a6e9c6ed8f6b4defabebbbeaafe3e5ef8e6bce6f8debef6f0fa41fa045ebcfe7aef9eefdbf6b4defafebffeeafe3e5ef8efbceff9debef6f0fe45fe445fbcfffbefffeffff7bcdffbfebffeebffbe5ff9effdeffddfbef7f9feddfecc09702402400801004080402400801200100,
  0xe0c0a08060402017c0a06013e0806013e0a04013c0804013e0c02013a080201360402013484008130000000000100000000000000000000000000000000001000000000000000100521000002236004050120000206004000200040004004100000204004202010456b668502a3e0c58f6164078a6e2cc888e0ee4d8e6b649580e8eccf0f2a201045eb6fe7a2e3ededaf61e7efaaeeaeeaafe9ef4f8e6b6f9f8debefcf0faaa01045eb6fe7beebfdedbf61e7efbeeeeeeebfe9ef4f9f6b7fdf9debefcf1febe4d4cfffffefbefbffffffffffefbffffffebffbffdfff7f7fdf9ffbffffdffbf7d6c09601f01f00801004100402400801200100,
  0xe0c0a08060402017c0a06013e0806013e0a04013c0804013e0c02013a080201360402013d8c01813000000000000000000000000000000000000000000000000000000000100000000000000010000000000000008000008000000000090800000000000010000004010824041140440001604080c4000080814060000b4a04040920040012060047436e65a49366658c41ecee86ce2a628ec9e4ec02cb6a2785eb6667001a2e204f4b6fe7a5b3f6e5afc1edef8eef2e6aafc9e5ef8fcb7a6f87ebef6f005bafa04f4b6fe7adf3f6fdafc1fdffaeffeeeeafe9f5ff8fcb7e7f97ebef6f045befe44fdbefefbdfbfffdbff9ffffbfffeefebffbfdffbfdb7e7f9ffbefef95dbeff4c09702202200801004180402400801200100,
  0x10001005e96deda2a3e6e7afcb47cf8eeabeeaade9e5ed2e6b6a2f27cbcfcf00151010400200f00f00801004400402400801200100,
  0xe0c0a08060402017c0a06013e0806013e0a04013c0804013e0c02013a0802013604020139080101318100813000000000000000000000000000100000000000000000000000000000000000020300000001000000012020000010000001020200010000002100002000000006430440000144440441246004401440044106420441400404610440201010100f4b47c788a9ecedad61e5ed2663766627c3cf4f0ecbca8f85e96d65a23232322f4bcfe7ace9fcedbf61edefafebffeeafe3ef4f8ecbdecf9debef65aabfbabaef4bcfe7acf9fcfdbf61edefaffbfffebfe3ef4f8edbdedf9debef65aeffbefaeffbffffbffffffffffbffffbffbfffebffbffffbffffffffffbffffbefffefee0a701d01d00801004410402400801200100,
  0xe0c0a08060402017c0a06013e0806013e0a04013c0804013e0c02013a0802013604020139080101318100813000000000010000000000008002000200000000000020002000800000100010000040040401200420804086a002100200004004004060002082e0840012101204c364c62da9e9ada4c144ceaa8efa8aa4c364c62863682624cbe4c40b121b164fe36fe6ada9ededafc14deeaacffacaafe3efe6296b7d6e3debefc40f1b1f1e4febefe7ade9ededafc1cdefafefffeaafe3efefaf7b7f7f3debefc58f5b1f5e4ffffff7fdedfdedbff7fffffffffffeaff7fffffffb7fff7ffffff7ffdb5fde40a602002000801004440402400801200100,
  0xe0c0a08060402017c0a06013e0806013e0a04013c0804013e0c02013a080201360402013000000000100000000000000000000000000000000000000000000000000010000000000010000000000000000000000000000000000001000000000000001000000000001000040040400000200000000000000000420120000404000200100f4b44a5a43186442161e606286606c0aa624465284bca0b21e1ef0f0fa280104f4bcfe5adb986e7af61e66faaeeaecaafe3e5ef2bcbca2b2debefcf0faaa0104f4bcfedadf9f6e7bf61e7efafeeeeeebfe3e5ef3fcbce6f3debefcf0feae4544f5fffedbdfbf7ffbff3ffefbffffffebffbf7fffffbdeffbdebefef1ffbffdc608702202200801004500402400801200100,
  0xe0c0a08060402017c0a06013c0804013e0c020134840081318100813828002130000000000000000000000000000000000000000000000000000000000000100560e0e00a2a682925e06040a6a2a4a0a6c0c4060849401504c2c604001010100de1e5e52e6b6a2f25e9e565aeaaaeaaafe3e44e0acbcd9d87ebee44001010104fe9e5ef2e6b6a6f3debef65afaaafaabfe3ef4f8ecbcfdf87ebefcf055454104fe9e5effe7b7f6f3debefe5ffeaafbeffebefff9fcbcfdf9febefdfbffffdfce07502102100001004800402400801200100,
  0xe0c0a08060402017c0a06013e0806013e0a04013c0804013e0c02013a08020136040201348400813181008138280021300000000000000400000000040004000000000000000000000000000000000004000c04000140040400040c04000400004a4202000100110a40420200000000046b6e0ca2e3e6a7ae616cae04212e0a0f4b4f470ce9e8bdaf4b474f00909a1a05eb6feda2e3f6e7bf61edefafebaf2e6f4b4fe7ace9edfdaf4b47efaababa9a85eb6ffda6f7f7e7bf61edffaffbeffeff4bcfefade9edfdafcb4fefaeffbebaeffbfffff7f7fffffffbfffffffbffffffebcffffdf9ffffbfcbeffffefffebee0b601f01f00011004800402400801200100,
  0xe0c0a08060402017c0a06013e0806013c0804013e0c02013a0802013604020134840081318100813000000004000000000000000000000000000000000000100000000000000000002100000400004000012000000000000000000000010010000000000010100004616d6d26e3e2e2a4616d6d2a6e2aeaaa6b66c40b0b43d78a6b6446885814d087696defa6e3e6e7ad636fedaaefebeaae6befc78f8bcfdf8eeb67cf8cd99cdc8fef6defb6e3f6e7ff6fefedbbffefeebf7bffcfbfdbdfdf9ffb7fef9cf9fddc809501d01d00021004800402400801200100,
  0xe0c0a08060402017c0a06013e0806013e0a04013c0804013e0c02013a08020134840081318100813000000000000000000000000000000000000000000000000000000000101000000000400401080800000040000000000081040400004044000184040010104000c1c4640e0b086920c1c444228280602681874784014474248387c7005014500ccbc5e50e2b6a6b3ec9c545aaeeaaeaa6c3cf4f84a1ec7d26c3cfcf065216722cebe7ed2e2b7a6b3ee9ed67aaefabeaafc3cf6face9edfda7cbcfef267236762debefedbf7b7f7f3fe9edefbbffebeabfc3cfefadededfde7cbcfefa67376762fffffffbffbff7f3fffffffbbffffffbfcfdfefbdededfdefcfdfefbeffff7e209702602600031004800402400801200100,
  0xe0c0a08060402017c0a06013e0806013e0a04013c0804013e0c02013a0802013604020138280021300000000000000000000000000000000000000000100000000000000000100000000000040000000000000000000000000000000010000000000000000010000000004404a100800009040000022040240104000010400400020044000010400569ad6e24ab46ad040b64e5a06aa24aa403e6cf80bb4025054b85e604c41c4005e9efef26ab46ef2f6bede5abeaabeae743efef81bb4cef8fcbe7ef0ee41ee045e9ffef36eb7eef3f7bede5afebefeaef53efef8dfbddff9fcbf7ef1ef51ee445fbffefbfeb7effbf7bfdffbffbeffefffbffffbdfbdfffffdbf7efbfffdff4e09702202200081004800402400801200100,
  0xe0c0a08060402017c0a06013e0806013e0a04013c0804013e0c02013a080201360402013000000000000000000000000000000000000000001000000000000000001000000000000000000000000000000000000000000000100000000000000000100000000000000040200000000004000000000000000010000000000000000010000441406482634027856044608504242007424c60885148048449424a8208122885e9666daa63ea278de1e56c878e2e22afcbcf6688dbcc27874b6e6f862892288de967efaa63ee67bfe3ed6dafeeafaebfcbef678dfbcdaf97cb6fef8668d6688ff9e7ffbf7fff77ffebfffdffffeffebfcbff7fddfbddff9ffb6fff97f9fffc808701f01f000a1004800402400801200100,
  0x100000001000000000000000000000001000000010000067bef6eeeefa7eabde97ee67de5beeabeebe7eee67faf6abfc3dcdcdfcf1cd0000200f00f00802004401002100801020100,
  0xf8a05813c0804013a080201328200813f72ef6eefeeafe2beea74ec76eebce8bfeaefe6ef76af6ab4c8dededccc16da004100f00f00802004401002140801020100,
  0xa4a0848024200417c0804013a0842413a4802413a4842013a080201338201813a8a00813a4a00413848004132420041300000000000000010010000000100000000000000000000100100000001000000010000000100001441045004410440000100000001000014510440045104500aabaaaaaaabaaaabe69747666e5bceaaaabaaaaaaabaaaab4d3decccc5f16500febefeeefefafeabe69747666e5bceaafebefeeefefafeab4d3decccc5f16500ffbefffefffaffbbe69747676e5bceabffbefffefffaffbb4d3deccdc5f16500ffbefffefffaffbbfefffffffefffeffffbefffefffaffbbfffffefffffffffe0b601d01d00802004401002180801020100,
  0x10000000000000000000000000001000000010001006e3ffefeeefb7e3bd6b7e7d7defbee9beebf7e7e6e7bfebbfd9dccfdf5d1c5b0002007007008020044010021c0801020100,
  0xf8a85013c080401350401013181008138480041300000000000000000010000000000000000000000000000000100000000000000000000000000000001000000000000000000000004000000010000000400000401040040000000140104104000000010010000440414000001100044141400067beeee6aeea3eabde9747ce2eeaaebbaebeae2eee63f6aabc3dacacc5c9cd1067befef6fefa7fabde9757de7efaeebbeebffe7efe73f6abfd3dfcfcd5d9cd1077befef6fffe7fbbdf9757de7efefebbfebfff7ffe77f7fbfd3dfcfdd5dddd5005601c01c00802004401002200801020100,
  0x1000100000000000000000000000000010100000001010000debefecedefafe8be627f6666eea7eaafcbefeecfcfafea94dae7eccc563f60000201401400802004181002400801020100,
  0xc0804013a080201338201813b0a0101300100000001000000000000000000000001000000010000000000000000000006e9e4eeeee5ace2be6a7e6e7eeeaeeabec3eee6c6cfa6ea9ed8eceede5c3c6a07f9f5ffeff5bdf3bf6b7f7f7fefaffbbfd3fff7c7dfb7fb9fd9edffdf5d3d7b004300e00e008020041c1002400801020100,
  0x100000000000000000000000000000001000000000000000000000040000040010000104010004000000000000000000100000000000000101000005140444ca5bca8b040514446aeaeaab06120242e8f165a806021242c1c9cc0067befef6da5bce9bfe37f6ee6aeaeebbeebffa7efcf165b9febe7aeec5c9cd1077bffef6df5bde9bfe37f6ee7efaeebbfebffe7ffcf175b9ffbe7feed5d9cd1000501c01c00802004201002400801020100,
  0xf6f0c6c036300617a4a08480242004175250424012100217f6a45213f0a05013c6844213c0804013f0c63613f6c03613f6c63013f0c03013a0842413a4802413a4842013a0802013504212135240121336241213524210135040101330201013f6f00613c6c0061336300613a4a00413848004132420041352500213424002131210021306040213fcabf6afdebb7eaaf6affcab7eebdeaadebb7eebfcabf6aa7e55de55f655fc00fcabf6afdebb7eaaf6affcab7eebdeaadebb7eebfcabf6aa7e55de55f655fc00fcabf6afdebb7eebf6affcab7eebdebbdebb7eebfcabf6af7e55de55f655fc541f301501500802004401002000801080100,
  0xa4a0848024200417f0a05013c0804013f0c03013a0842413a4802413a4842013a08020135040101330201013a4a004138480041324200413302fba6e9a6aba2bbaaa30eebaaa9aaa9aa6bae630e3baa3ba899accba893088757fff6edf7fff6fffbf75fffffbdfffdff7ffe675f7ffe7ff9ddfddffd975dc0d201001000802004401002020801080100,
  0xc6844213c0804013a0842413a4802413a4842013a0802013c6c00613a4a0041384800413242004134240021306040213443ee6aaee7a6eebaa9eecabaadaceaaeeb66eaa44f2e6afaabcce01aaf8ec44553ff7efff7b7febff9ffdffffdbdfaaffb77fef55f3f7afffbddf55fff9fd440c201001000802004401002100801080100,
  0xc0804013f6c03613a080201342400213000000000000000000000001000000000000000000000000000000010000000000000000000000000000000100000000000000000000000000000001000000001044104010001000100410411000100010041040100010041044104110001004f4eff66adeabfe2bfeaf5ccb7eabfe8bdea7feeaf4a3f6af7e4dfee1fe095ca4f4eff66adebbfe2bfeaf5ccb7ebbfe8bdea7feeaf4b3f6af7e4dfee1fe195ca4f4eff67fdefffe7bfeaf5cdf7efffedbdea7fefff4f7f6ff7e4dfef5fe5d5cf404601d01d00802004401002140801080100,
  0xa4a0848024200417c0804013a0842413a4802413a4842013a0802013362412133020101336300613a4a00413848004132420041312100213060402130000000000000000000000000000000000000000000000000001000000010000aa8c00ccaac8228822aaa8aa22aa8aaaaa8c22ccaac8008822018a002201a800fe9f54cffedb768a76aafcab76aadeabfebd76edfef954a87641de017605fc44fe9f54cffedbfe8af6aafcab7eaadeabfebdfeedfef954a87e41de01f605fc44fe9f54dffedbfe9bf6aefcff7eeadebbfebdfefdfef954b97e67de67f667fc660e502502500802004001002400801080100,
  0x10000000000000000000000000000000000000000543ffe6ffe7bfe2afc88f689de887e88feb7fee754f3fea2de897e88fc89f688547ffe6ffe7ffe6ffcbff6ffdefb7ebbfef7fee754f7fee7deeb7eabfcaff6ee00301b01b00802004011002400801080100,
  0x100000000000000000000000000010000000100005e3ff46ffe7bfe2af6eafcabdeaa7eebfebdfeed5ef9f4a9deb17ea1f6b5fca400200f00f00802004041002400801080100,
  0x10000000000000000000000000000000000000001000000000000000000000001000000000000000000000000000000000000000100000000000022000000000100000000000100002200000000000022002200010000543f766faadb888bfc63f6227e88de9988b7aae776f954a9deaa7eaaf605fc44543ffe6ffedbfe8bfcebf6aa7efadebbfeb7fee7fef954a9debe7eabf605fc54557fff6ffedffe9bfcfff6ab7efbdebbfef7fee7fffd55b9debf7eeff655fc5400601e01e00802004201002400801080100,
  0x100000001000000010000000000000000000000000000000000000001000000010000000100001405104414401001100454441040540050041044504110011005104410411000bc27beee9eeabeabfeaefc66feeadeaadaaefaeef863faab328d56cc32c97400bc27beee9eeabeabfeaefc66feeadeaadaaefaeef863faab769d56dd76d9741000501b01b008020044010020008010a0100,
  0x10000000100000000000014b5546454603629d40494c5b658d40158063a4e18c35803320d5045504110805cb77eee7efa7e2bfe9edcc7fe5afe8bfabebe6e9cf3faabb63df2edf2f994a0003016016008020044010020408010a0100,
  0xa4a0848024200417c0804013a0842413a4842013a0802013a4a00413242004130000000000000000000000440000000000000000000000000000004400000000000000000000000000000045000000000000000000000000000000450000000000aeaeaa44eaaeaaea044445ae40440144aeeaaa00eaeaaaae040045ea40000018bebeee7efabebbfa96fc67be5adeeff6befaee90fafabbbe3c12cdfaf0304407401b01b008020044010021008010a0100,
  0xc0804013a080201300000000000000000000000100000000000000000000000000000001000000001004104410401001100410451040100010041044104010011004104510401000902e7e6e946a3e2b7a8494c57ec0d480d42e3a6ed06a7a2b3e84d0c53ac09080b82f7eee9eeb3e2bfaa79cc7feebfe8ad6afba6ef06bfaab3e8df2ed3ac190a0fc2f7eeedeeb7e2bfea7dcc7feebfe8ad6affe6ef46bfeab7e8df6ed7ec1d4a0025020020008020044010021408010a0100,
  0xc08040135040101384800413000000040000000100000004000000000000000400410000000000040041000018ff7ae69eeabeabfad798cefeeadebaf6bfb66ef863faebbe3dfeec32c9305003200e00e008020044010022008010a0100,
  0x1000000000000000000000000000000010001000000010000fa8698cebe4adc8b76ae546776ea54aabe2cdcecfae098a9328d10cd32c9100000200e00e008020040010024008010a0100,
  0xa4a0848024200417c0804013a0842413a4802413a4842013a080201330201013a4a0041384800413242004130000000000000001000000000000000000000000000000010001000000010000188c184418c81801540454cc54405488908c904490c89001100510cc1041108858bf3a663efb7e23fc26feeede62feaab6bff666d0fbb2239a27baeeb863baaa5cbf7ee67efb7e2bfc26feefdeeafeaaf6bff66ed4fbf6a39aafbaeeb863baaa7fff7fee7fff7fefffeeffefffeeffeff7fff7eef7fff7efffefffefffefffee0a501a01a008020040110024008010a0100,
  0xc0804013a08020133020101300000000000000000000000000000000000000000000000100000000000000000000000000000001000000000000000000000000000000010001000000010000123450645270102196249465966094201e141c441a50180152055044524150001ab678ee5efa3e2b962eb4e796eab6aa5e9d3e4c1ad17889d28df2ccd249f0805ebf7eee7efb7eabbeaebeef9eeabeaafebdfeecdef9fea9d2adf2ecf2e9f2a803501b01b008020040410024008010a0100,
  0xc08040130000000000000000000100000000000000000000000000000000000000010000000000000000000100010000000000000000000000000001000000000001000018b670663648dc899c25366456c8dc88d406364678d09889d826d26e32c91000d9bf7bf6fe5bfe8bbc27beeefeeadebaf6bff66efbf9d9a9deaefeee36c93c90014012012008020042010024008010a0100,
  0xc0804013908010133020102324200413d6aeb66e90eaf222d22cf2ecd863faaabe2cdeecfa6098a8328c124c32c81000041010010000020048010024008010a0100,
  0xc080401390801013302010132420041300000000000000000000000000010000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000040604060000000040044004400140000c040c0400000000000500040000000054b6346610fa7223580678c650417289bc14dcc4fa5098893887184632c810005cbf3ee632fa722bfc26feeed2e9f2a9be97dccefa58ba89baafb866b2e892a87cbf7ee67ffb7fabfcb6feeefffbffabfe97fcceffdbff8bfaaff8f7fbebfbba04601b01b000120048010024008010a0100]

theorem data0 : words0.all verify = true := by decide +kernel
end

-- OctPriceData1
section
set_option maxHeartbeats 14000000
set_option maxRecDepth 4096

private def rows1_0 : List ℕ := [
  0x100000000000000000000000100000000000012be72e65cf83e219e26beee9ce3beabfab59aecbe70dca9768d56457ec95c80002010010000220048010024008010a0100,
  0xc0804013242004130000000000000000000100000000000000000000000000000000000000000000000000000000000010010000004000000000000000000000000000400000100010bc366614d8f2239c27e26c1e4ad0a1b214dccc365098a95c86124d6e4a10009dbef76e7efbf2a3bd27feee9feafeabfeb6feecbe5bd8a9feae13cdfeeab120024014014001020048010024008010a0100,
  0x28200813c6c0061342400213fc14beaadefabeebf6beefab7efaefabdebefaaafc50faaf7ebe5511f6fa555403100e00e00802004401002000801100100,
  0xa4a0848024200417c0804013a0842413a4802413a4842013a080201328200813a4a00413848004132420041300000000000000000000000000000000000000000000000000000100000001001098004410980001880400448840000010980044109800018804014488400100549c6a6e54d82e2bfe36aaeffe72eeaa549ca6e654d8e2a3fe36cdccfe728988759d7f6edffb7f2bfeb6aaeffe7aeeaadfbff7e675d9f7a3fe3ecdccfef28988ffbf7f6efffb7f6fffffeeffffffeeffffbff7e6fffbf7e7ffffcdddffffcddc0a501701700802004401002020801100100,
  0xc0804013a080201328200813424002130000000000000000000000010000000000000000000000000000000000000000000000400010000000000041000000000000000000100000000001010000010014947c689c583c2904a486c3ae5ac6829c1c0a4a14d00a0bae0ea1e104f0a1a05cb57f7efeda3f2bf6be8ecffe7ace8afe9fbaea5cf0faaffe3ee1e1f6faa1a4ddbd7f7effdb7f6bfebfdedffefadecbff9fbefbddf9feaffebfe5e1fefaa5a404501b01b00802004401002040801100100,
  0x1010000000000000000000000000000000000000101000000000000000000000101400400000000000000100000000000000000410500000000400440040010054bc6a6e9afaaeabfab68bce3efaeeabba9ea6e6fc50eaabbe3eececf2fa010055fd7f7fdffbffebfef6cfcf7efeefbbff9ff7f7fd55ffaffe3eededf6fa455400401201200802004401002200801100100,
  0xc0804013848004130000000000000000000001000000000000000000000000000000000000000100000000000000000000000100000000000000000000000000000000000000010000000000000000000000010000000000000000000000000000000001000001004414848046da0401449445004c506420ce16480844504001441c2021c4508988dc34bebadefa3e2be6becf8aee7aeebafe9efaba74d8f2a36ebe2021eef2899802501501500802004401002220801100100,
  0x1000000000000000000000000000000000000000100000000001040000000000100004000001010000400000000000000040000010000148002585000020004411040404000d0144004004048004834081480608100f41cbaaffeda3f2beeb6ebbffe7ace8adebef7a65cf0faae7ebe0c1de6eaa1a4f51dfaefffdb7f2bfeb6ebfffe7ace8bdfbff7e65df1faaf7ebe4c5df6fae1a400501a01a00802004401002240801100100,
  0xa4a0848024200417e8a04813c0804013e8c02813a0842413a4802413a4842013a08020134840081328200813a4a004138480041324200413060402130000000000000000000000000000000000000000000000000000010000000100441089cc441088894410000044100000441088cc441089894410010044100100fe368bcefe72ce8b76beaaaa76faaaaafe36ececfe72a9a976be011176fa0100feb68bcffe7acf8bf6beeeaa7efaeeaafe3eededfef2a9a97ebe4555f6fa4500feb7cfdffe7bdfcff6bfefba7efbefbafe3ffdfdfef3eded7ebfeffff6fbeffe0e501b01b00802004001002400801100100,
  0x400000000000000000000000000000000400000000000000000000000000063060024020210204202100422020020400040042010100060101024010005e967878deda2829d61ea8a9dedaaca8de9eacad5ed2b9a9de9eb1a1d65af0a05eb67b7efeda7e2bf61efeabdefaaeebfe9eaced5ef2fda9debef5a1f65af1a45ef77f7ffedf7e6ff65ffeefdeffffebfedffdfd5ef7fdeddefff5e5f65ff5a400501e01e00802004041002400801100100,
  0xa4a0848024200417c0804013a0842413a4802413a4842013a0802013a4a0041384800413242004130604021300000000000000010000000000000000000000000000000100000000000000000004004422400001008c882200c888222204004400400001008c880000c8884454b67acdfe7a3e89dcbebeabdcfabeaafe3eb6cd54f2f289dcbefa01dcfafa4455b67ecfff7a7ecffdbefeefdffafeaaff3ef6ed55f2f6eddfbefe45fdfafe440a401a01a00802004081002400801100100,
  0xc0804013a080201300100000001000000010000000100000001000000010000000100000001000000010000000100001001000010010004000100000001000010010000100100004e490024c44120209641a00014c10004044128064e49080214c100aa1641a0aa4f4b68a7efedace2bfc1eeeab7efaeeeafe9ee6fcf4f2a2a97ebe0aa1fc5a0aa4f4b6cf7ffedacf2bfc1eefab7efaefebfe9ee7fdf4f2e7a97ebe4fa1fc5a4fa4f4b6cf7ffedacf6ffc1eefef7efaefebfe9ee7fdf4f2e7ed7ebe4fe5fc5a4fa4026024024008020040c1002400801100100,
  0xe8a04813e8c028134840081328200813a4a004132420041306040213000001000000000000000000000000000000000000000100000001000000010054bc8bce76da8a8bfc142222de722222769ea8ec54f8a9a9de360100fc50011054bccfdffedace8bfc14eeffdefaeeaafe9eecfd54f8eda9debe4555fc50455407301301300802004101002400801100100,
  0xa4a0848024200417e8a04813c0804013e8c02813a0842413a4802413a4842013a08020134840081328200813a4a00413848004132420041306040213dc100144dc1044015498cc885498cc88dc104444dc1001015498898854988988feb62b6efe7a6e2bf6beeeaa7efaeeaafe3ee6e6fef2a3a37ebeabaaf6faabaaffb76f7fff7b7f6ff7bfffff7ffbffffff3ff7f7fff3e7e77fbfeffff7fbefee0e301601600802004111002400801100100,
  0x100000000000000000004524602420202000406030242020202060444004001010206500100400100d49c7a7efe7a3e6adc94aeab7efabeaafe3e8cdcd4d8d98d7ebed081dcd0d180f4bc7b7ffe7a7e6bfcb4beef7efafeebfe3ebcfdf4f8fdad7ebef1e5fcf0f5a400401e01e00802004141002400801100100,
  0xa4a0848024200417c0804013a0842413a4802413a4842013a0802013a4a004138480041324200413060402130000000000000001000000000000000000000000000000010000000000000000449c62cc44d82689661404aa66fa04aa449c26cc44d8628966be400066504044febc76cffeda768b7614feab76fafeaafe9e76edfef876a976befe017650fe44febd7fcffedb7fcff615ffab7efbffaafe9ff7edfef9f7ed7ebfff01f651ff440a401c01c00802004181002400801100100,
  0xc0804013a080201300000044000000000000000100000040000000440000000000000001000000045e30024c54184609d4b04401561044405418c4645e30802156100aa1d4b00aa45ebc8a7ffe7ace2bf6b4eeabdefaeeeafe3ee6fd5ef8a2a9debe0aa1f6f00aa45ebd8b7ffe7bcf6ff6b5efefdefbefebfe3fe7fd5ef9a3eddebf0be5f6f10bb402401c01c008020041c1002400801100100,
  0xc08040134840081384800413060402130000000000000001000000000000000000000000000000010000000000000000141400440000000114140000000000000000004400000101000000000000010014bc00446a404401bc142e2a406a440004100444e240a9a90410a2a240e2010054bc7a6e7a7ace8bfc143e2a7a7ace9a9e9eb6e6f2f2a9a99e9ef2a2f2f2010055bd7b6ffe7acecffd15bfaa7efaeebafe9eb7e7fef2a9a9debefbaaf6fa014455ff7f7ffe7adfcfff55ffef7efaffbbfe9ff7f7fef2efabdebfffeff6fa455404602102100802004201002400801100100,
  0xc0804013a4802413484008130000000000000000000000000000000000000000000001000000000000000100000400000000000100040000000000000000000000000100000000000000010080040a4e1c5a000100844c081e58004050104444165011015010020214529180e4b48acfbcda2a2be4b4ecb89ef8a2e2f23ee4e51ef0b1a17ab60a1ab45ab1a4f4bdcecffeda2e2ffcb5eebadefaaeebfa3ee6e75ef2f9e97abe4e1af65af1a4f5bdcfcffeda3e2ffdb5efbadefabeebfe3ee7e75ef2f9e97ebe4f1af65af1a4f5bdcfdffedbffbffdb5effedefbffebfeffe7f75ef3fde9feff4f5ef65bf5a403702902900802004241002400801100100,
  0x2820081354bc7a7efeda3e2bf6beeeef7efaeebbfe9eb6f654f8f2a37ebe0111f6fa015401100f00f00802004401002400801100100,
  0xa4a0848024200417c0804013a0842413a4802413a4842013a080201328200813a4a00413060402130010004400100000000044000000440000100044001000000000000000000000763640ce7672048bcc144423ccfa4422763604ec767240a9ccbe0122cc500122fe36dacefe729e8bfc14eeefdefaeeaafe36bcecfe72f8a9debeabaafc50abaaffb7dfdeff7bdf8bfc14feefdefafebbff3ffdfcfff3fda9debeabbbfc50abeeffffdfffffffdfeffe37fffffefbffbbfffffdfffffffdeffebfefbbfe73effe09502102100802004411002400801100100,
  0xc0804013a08020132820081300000000000000000000000000000000000000000000000100000100000001000008004000084000101800011018000000080404000800011018010010180100e43ccace5e5ace8bf41eaaab5e78aaea4e1ee6e6f478a6a35e3cb1a1f45ab1a4f43ccadefe7acecbf61ebeafde7abeebfe3ee7e7f478a7a7de3ef1e1f65af1a4f5bddedfff7bdecbf61effbfdefaffebff3fe7f7f5f9e7a7debef5e1f65af5a403501f01f00802004441002400801100100,
  0xc08040138480041306040213000001000000000000000000000000000000000000000000000000000000010000000100000000010010000000000000000000440010000100000000000001008004010002100401541484800048202008040044545040010012480800c00100feb68bcfbad82e2bfc14aeaa7efaeeabfe3ecccd54f8e2a398beeaaaf6fa0144feb68bdffeda7f2bfd15ffaa7efafebbfe3efced55f9f7a3debeffaaf6fa0144feb7cfdffedb7f6ffd75ffee7efbffbbfe3ffded75fdf7e7debfffeef6fb475603601b01b00802004601002400801100100,
  0xc0804013a4802413000001000000000000000000000000000000000000000000000000000000010000000140000000010000000000000000000000040000000100000000000001001cb4714b424a020160242002d25a8ea0f8982c8d844002a1242408021612d1205eb47b4fe67ac6816cb46e2adefa8eeafc9eacfdd458a2a37eb6080af65af1a45eb67f6fff7bcf8bfdb5effedefafeebfedefcfdf5f9a3a37fbf0b5ef65ef5a402501b01b00802004641002400801100100,
  0xc080401348400813282008131000000000000000100000000000000000000000000000000000010000000100fe9ef6f654f8f2a3debefaaafc50faaafe3eecedfef2a9a97ebe0115f6fa010403200f00f00002004801002400801100100,
  0xc0804013484008132820081324200413828002130000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000010000000000400000100000000000000000010b0400000100000b0100400001050000404004400404101040400000040010014bc4a4eb0d02021bc144c0890f07121f4b40a4fee50c181f4b4030344fa818054bc6a7efeda6a2bfc147e2adefaf9adfeb6cecffe72cb8bf6be8b8b76faa3a254bc6e7ffeda7a2bfc14ffeadefaffaffeb6cecffe7acb8ff6beabbb7efaabeed4bd7f7ffffb7e6bfc95ffeefffbffaffef6cedffe7edfcff6feefbf7efefbfe05702002000012004801002400801100100,
  0xc08040134840081328200813242004130000000000000000000000000000000000000000000001000000000000000000001000440010000000100000001000000000000000000101000000000000000000100044105004000010000010500808000200400040212102004501004004005616064650d82c2956168a8ad8502829c636a0e0c2522d296696c58142d20c0876962e6ed4d86e2fd636bbaadcd0aeebeeb6a8edfe7aada9e6becd997efacc88769f7e7edcf97e6fde37ffaafcd9beebfeb6fdedfe7afda9f6becdd97efacd98f79f7f7ffef97f6fdfb7fffefcfbbfebfeb6fffffefafda9f6becdd9fefaedb804702202200022004801002400801100100,
  0xc080401348400813282008132420041300000000000000010000000000000000000000400000000000000100000000004c9c004450508081cc1c2828505082820818084c0870878208184501205806025c9cb0f476dab6a3dc1cbeaade72aeebec3c8ecefcf2cf8b6cbc6733f6f84602ddbdf7f776dbf7a7fd9dffeede73beebfe3ececffef3cfcb7ebe6773f6fb673204401d01d00032004801002400801100100,
  0xc0804013242004130000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000100000000001000000000100000001000000005010106450900001003202a01050000800000bc4006000014088080140000400549e1ae476f81423f8be1aaa545086aac83e0be5def28e81e6ba4a0156fa6c00549e5ee7fef83fa3fcbfbeaade51aeafee3ecbedfef2cea9f6beee117efaee40559f7ff7fff97febfdbfffaede51feaffe3fcffdfef3efebf6beff917efaee5002702002000082004801002400801100100,
  0xc080401324200413000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000001000000000100000001000000001410004404980021100400001240400100040144004080090000200104000208549e726676d88221bc141aa016d8d26976268dcca6488229449c228966f82208dc9ef66776f8f22bfc36faaaded8dbe9feb6cfedfe58caa97ebe229966fa2398dc9ff77f77f9f36ffd36ffeaffd9ffebfeb6cfedfe7acfad7ebe26ddf6fa779802601d01d000a2004801002400801100100,
  0xc0804013f6c03613a080201328200813424002130000000000000000000000000000000000000000000000000000000100000000bca4fe6ab4a87eabe6b65e4beeaade8af4ac7aeafca0fa2b0e4ed0c10612500405200e00e00802004401002000801140100,
  0xc0804013a080201328200813000000000000000000000001000000000000000000000000000000000000000000001004004010010000100100001000000010040040100100001100000011001404786c1440782926265247266252029484706494c070210606514406425100342cfaee7c68fe2baea65acfaeeada8afcacf666b4e8f2a38e8ed9cc8ec25988343cfaee7e7afe2baea67acfaeeadaabfebef666b4f8f2a38e8ed9ed8ec279887c7dfffe7e7bffbffebffadfbefbdebbfefff7f6fcf9f7b79e9fddfddedbf99803602102100802004401002020801140100,
  0xc0804013a0802013282008134240021300000000000000000000000100100000000000000000000000000000000000000404000004100000000000410010000004040000040000000000004000100000243412e22c78b203949458c99edad808acacba4aa4b01aaa0e0ed041041050802c34feee6e7afe2bd69e5eef9edafe8aaebefa6aacf0faafbebef1c1b6fa51a47d7dfffe7f7effabdfdfdeffdfdafecbefbffafbadfcfaafbfbff1d1fffad1e404501d01d00802004401002040801140100,
  0xc0804013424002130000000000000000000001000000000000000000000000000000000000000100000040000000000000004100000000010000000400004000000000040000410020345aeb988842231216514088884889889c60443020f000989cc04402025100243cfaefbeab7eabde965beeeeabdeabeebef666fca1faffbebefccc060bf15402401401400802004401002200801140100,
  0xc0804013f6c036134240021300000000000010000000000000000000000010000000000000000000000000000404004000505000000411400410500000045044041000000404504400501100346cea6a2478fa2a8e86fb4a9e92fa0bbca472e6acb062a6064e50e4165a51a4b4ecfaef6e7afe3beea6fb4f9edaff8bfeae76f7acf0faaf0e4eddecf6fa51a4b5fdfaef7f7bfe3bffb7fb5f9fdbff9bffbf76f7bdf1faaf1f5fddfcf7fb51b403502002000802004401002240801140100,
  0xc08040330000000000100000000001000010000000000000001000000000000000100100000000000010000000000100001000000000000000100000000000000010010000000000001000000000010000100000000000000010000000000000001001001404404004104000040441401410400014044040041040000404404014104100342440c12e32480826264948969a4080b6ae40412430c0000e06c040363241003c24faebaeba6aaaa6ae49c89e9ac888beaeea6ba4b8f2a28e8ec0c13e32c9083c24fffbaebe7febe6ae7fdade9effdbfeaefb6be4bcf3f38e8ed1f13e36d97801701c01c00802004401002260801140100,
  0x282008130000000000000000000000000000000000000000001000000000000000000000000000000010000000000000000000000000000000100000000000000000000010000000001000000000000000000000202000043070000000000101000000009696586c8ed27889a6a67848a6aad8282e2670c436725020060ed16106027100de965aee9edafe8be6aefe4beeaadeabbebefcccfef258a80e5ed1e1061af10401501b01b00802004001002400801140100,
  0xe8a04813c0804013a0802013484008132820081300000000001000000000000000000000000000000000000000000000000000001000000400500000000000010000000000000000101000000000000000000000140cdace0e5afa2a0c04d6c35e0a72a38e9ef26694d8d2830e0e72e30c00d382743dfbef3e7bfe2bfca5ffeffefb7eabbefff666f4f9f3a7aeef7bebaca1fbae05401001000802004011002400801140100,
  0xc0804013a080201300000000001000000000000100000000000000000010000000000001000000002406f0c424525081348e704b3c8a500a240650c42452f0813c4e5041340a70042496fbef6edaff8bbcbefe4bbeaa7eabeebef7cda4f2f3a9fe4e7ae1fc0afa0402301801800802004081002400801140100,
  0xc0804013484008130414304000100000044410600000000100000044025050001000004000025004243cfaef9edafe8bbce4faeaaeaadeabfebef667fef259a9feae7aea060af10402200f00f00802004201002400801140100,
  0xc0804023a0802033282008330000000000100000000000000000000000000000001000000000000000000000000000000010000000000000000000000000000000100000000000000000000000000000001000000000000000000000000000000010000000000000000000000424f0ee0c78500a840ed0498e005088ac0c5244a450f2a00e4450c0040ad004243cfaee2c78fa2aa62ed24bae2ad28aacbcf266a4f8f2a20e4ed0c0060ad004343cfaef7c78fe2ab6eedb4bbebadb8ffcbcf667b4f8f2a27e6ed6c6766ad60603601901900802004401002400801140100,
  0x10000000000000000000000000000000100000000000000000000002001000001210010000302100001000000210000210100100001000000030200e965ac646d25e0344847ce54cc07c2166b65c442ef258810c847961048079a08e965aefcedafe8bfcb4feeffeea7eabeebefccdaef258a9aeee7bebacb0fbae00401901900802004411002400801140100,
  0xc0804013a080201328200813000000000010000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000004004000100000000400410000000000040040001000010004004000000000940c5a409e587a01a46c5841a42858000e0c724604185203340c514134085104d49c5aee9edafa8ba6ee7a69a6aa7a28be0ef6c6b45852a3b62e7161b62a7124d49d5aee9edbfe8bb6ef7eefbebb7eabbebff6c7f4f952a3feaf71e1f6eb71a4d4df5aefdedffeebbefffeefbebf7eebbebfffe7f4ff5fe7febf79e1feeff9e403702102100802004441002400801140100,
  0x1000000000000000000000000000000000000100000000000000000010014141140065060210044d2c20e0a5809981c1044a4b0f2a33026084006027104df975bef7e7afe2bbce4feeeeeeadeabbebefccda4f8f2a3febe7aee074bf10400301301300802004601002400801140100,
  0xc08040134840081328200813828002130000000000100000000000000000000000000000001000000000000100000000aeae7044a4f052a33e2e5a6aa4a0fa0a1e1e5044bef259080e4e5141060a5104eebef667a4f8f2a3feae7aeafca0faabbebefcccfef259a99eded1e5065af90c04301501500002004801002400801140100,
  0xc080401348400813282008138280021300000000000000000000000000000000000000000010000000000000000000000000000000100000000000000000000000000000001000000000000000000000040400040050100114040000000010000000404000104000000040410000400024245aee0450f0215404f040040070a594844a4e101af100040440410a0050a02434faef2c78fa2bf4a4f2e25c0870a59e965aee96dafb8aa6aef9490e02d1a4347cfeef3e7afa2bfcb4faeefefa72a79e965eee9fdafb8ba6eefb4bafaad9ac347dfeff7f7efaabfcb5fefefffefbafdf975eef9fdbfb8bb7effb4fafabdbae04701e01e00012004801002400801140100,
  0xc0804013484008132820081300000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000002000040001000000002004100000000662612660c502c09a6a63242948800213636504496d2590806065141868258086636faee6c78fe2bb6e6faeabca87eabb6b658ccbefad9a98686dd49ce8afc88673ffeef6c7bfe2fbff7feeebef97eabfeb7f8ddfefbddf9c68fddfddedbfdd803501b01b00022004801002400801140100,
  0xc08040134840081328200813000000000000000100000000000000000000000000000000000000010000000080801040001000010000104000000000000000400050000000000041000000008c9c7044a4f8f2a3bcac5a6a3c20faabdc9cdace165056820c0cd1c12422d000bcbcf267e6faf6a3bcec7eeebeb2feabde9edaee9ed27f8a6e2ef7c3666ad62203401901900032004801002400801140100,
  0x1000000000000000000100000000000000000000000000100000000000000000100000000000000000010000000000000000000000000014000100000000000010000000020145a6000904aa1242010e21ca0542a06041bc4147050a0804450e102024000649e5a642cf87aa1bcac5aea3ea054ab9e3e5bc41ef2daa1a646dae18e0a5400e5bffa676ef9fea3bcaffeeabea17eaf9ebf5bcd9ef3fea9e74ffee1fe0bde0400601e01e00082004801002400801140100,
  0x10000000000000000000000000000000000000000000000000000000000000001000000000000000000100000000000000000000000000100001000000000000100000000a434726c2658d229544440c23408d2218c364144965850092686d04926885208ac3ef6efa678f22bfce67aeafee8faab9eb6dfccdefa7aa92e8ef269269ad288005019019000a2004801002400801140100,
  0xa4a08480242004173830282018100817c0804013b6863013a0842413a4802413a4842013a08020133028181338201813b6a412133828101330201013383008132820081318100813a4a00413848004132420041386840213121002136632440066324400040026220400262266324400663244004000400040004000fe3674ccfe7256aa26aeae2726aaae22fe3656eefe7274884089c84040c9c800fe36f4ccfefa5eaaaeaeaeafaeaaaeaafebe5eeefe72f488d889d8c8d8c9d888fe36f4dcfefa5ebaaefeaeafaebaaeebfebe5efefe72f498d999d9d8d9ddd99cfe77f7fffeff7fffeffeefbfefbaeffbfeff7ffffe77f7ffdd99fffbddddffbe15501c01c00802004021002000801400100,
  0x3830282018100817c0804013b6863013a080201330281813382018133828101330201013383008132820081318100813121002130000000000000000000000010000000000000000000000000000000000000000020e08440a4a0a0a820a28a1820a28a00a0e0a4e024a08001000100010041004561e5c445e5a5e0a920a38a1920a38a05e1e5e4e565a5c00d00170e0d04570a4f61efce4defa7eaabebabeabbebabeabdebe7eeef65afca0d00170e0d04570a4f65ffce5defa7eeabefebeafbebabeebdeff7eeff65afce0f4a1f4e1f4e5f4a4f65ffce5deff7eefbefebeafbebabeebdeff7eeff65ffce5f5a5f5e5f5e5f5a4fe5ffeffdeff7effbffebfbfbfbabffbdeff7efffe5ffefff7bffde5f7fffda40c702602600802004041002000801400100,
  0xa4a0848024200417c0804013b6863013a0842413a4802413a080201330201013a4a0041384800413242004131210021300000000000000000000000000000000000000000000000000010000000100000000000000000000000000000000000000000000000000000001000000010000440466cc444066882288000022880000440466cc4440668822890000228900007426fecc56eafe88768876897688768856aefecc7462fe883289328832893288f436fecd5efafeaafec876abfe8876eb5ebefeeff472fe8832993299329d329cf437fecd5efbfeaafeeefeaffeaafeeb5ebffeeff473fe88769976d976dd769cf577ffcd5fffffeffeeffeaffeabfeeb5fffffeff577ffcdfe9976fbfedd76be0b7025025008020040a1002000801400100,
  0xb6863023a0802023302010231210022300000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000001000000010000501050005010500044004400440044005010500050105000080102a1080102a07c10d6e05efa5ea06c0ac6a16c0ac6a15eba5ee07c50d6a00aa10aa10aa50aa4fc1ef6e47efadeaaeeaaeeabeeaaeeab7ebedeeefc5af6a00ab10aa10ab50aa4fc1ff6e57efadeaafefffebffebafefb7ebfdeeffc5af6a00ab50af51af51ab4046022022008020040c1002000801400100,
  0xa4a0848024200417a0842413a0802013b0a0102328200823b6b0061324200413121002130604022310000000100000000000000000000000100000001000000000000000000000001000ec441000ce2200230022002200221000ce661000ec000022000000230000fc14ec44defaceaa04ab002204aa0022debeceeefc50ec0040aa000040ab0000fc14fc44defadeaa36ab66aa36aa66abdebedeeefc50fc0072aa000172ab0044fc14fc44defadeaabeaf66aabeaa66abdebedeeefc50fc00faaa0011faeb0044fc14fc45defadeaabfafeeeebfaaeebbdebedeeffc50fc00fbaa4411fbeb4454fc15fc55defbdeaabfefefffbfaaefbbdebfdefffc51fc00fbaa5577fbef557609703903900802004101002000801400100,
  0xa4a0848024200417c0804013a0842413a4802413a0802013b0a0101328200813b6b00613848004132420041312100213060402130000000000000000000000000000000000000000000000000000000100000000769c444476d844008c00ee888c00ee88769c444476d844004000aa894000aa88f6bee6cc7efa6e88be88eebabe88eeab7ebe6eccf6fae6885000aabb5000aabaf6bff7ef7efb7feebfefeefebfaaeebb7ebf7feff6fbf7ee7322feff7367fefe0c401b01b00802004111002000801400100,
  0xb0863613a0802013b0a010132820081312100213000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000001000000005c947ce45ed27ea20e831e824e821a825e967ee65cd07ca00a0250810a035080fcb4fce57efa7eaaeeafbeaaeeaabeab7ebe7eeffcf0fca01a5af0e50a5bf1a405401a01a00802004141002000801400100,
  0xc080401318100813b6b0061384800413121002130604021300000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000040000000004000400000010000bc14b6e442fa480a9cab36006600ccab141e144ef6f0fc00d8aa72a000010000fc14f6ee7efbdeaabeabbeabefeaefafdebe7eeef6fbfc00faaafaeb0155014006401601600802004201002000801400100,
  0xb08636231810082384800413121002130000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000001000014143444ca524e805208502004020c811e1c3e64c450400012003022c0014888949cb466fefa5eaafe8afcaaa67aaeab1ebebeeef472748832023222c809c88804401601600802004221002000801400100,
  0x10101000101010000804226e0840222a1010100010101000800400c48040008076befcc4fefade2b2a2e6a6f6e6a2e2afebede6e76fafc81c58585c481c1c18000201301300802004021002020801400100,
  0xa4a08480242004173830282018100817c0804013a0842413a4802413a4842013a080201330281813382018133828101330201013383008132820081318100813a4a00413848004132420041300000000000000000000000100000000000000000000000000000000000000001010100010101000000400450040000010101000101010000004004400400000dc1076aadc1076ab0004004500400001dc1076aadc1076ab0004004400400000dc1476eedc5076ab22aec84566ea8c01dc1476eedc5076ab66ae8c4422eac800fc9476fede7afebbabafebefefebafabde3efefefcd076bbeeaeaeeeaaeaeaaafd9577fedf7bffbbefefefefefefefefdf3ffffefdd177bbeeeeeeeeeeeeeeeeffbffffefffbffbbffffffffffffffffffbffffefffbffbbfffffffefffffffe11701f01f00802004031002020801400100,
  0xc080401330281813382810133830081318100813000000000000000000000001000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000001296904412d290010a06606d4a4220281296904412d290010884a02c0880a0285696d4c4d6d2d6031a06726f5a42322bd696d64656d2d4819885b0ec98c1b0a87e96f4ecdefafe2b7a2e7a6f7e6a7e2bdebefe6e7ed2f4a9fdadbcecb8e9f9a8fefffeeefefffeef7e7f7e6f7e7b7e6bfefffeeefefffeeffdbdbdecbdf9fda805602202200802004041002020801400100]

private theorem passed1_0 : rows1_0.all verify = true := by decide +kernel

private def rows1_1 : List ℕ := [
  0xa4a0848024200417c0804013a0842413a4802413a4842013a080201330201013a4a004138480041324200413000000000000000100000000000000000000000000000001000100000001000000000000000000010000000000000000000000000000000100010000000100005427fecc5463fe893aae58667eea1c225427fecc5463fe89f68d9444b2c9d00074b7feccde7bfeab7eae7eef7eea7eaade3ffeee74f3fe89f68df6ccf6c9f68877bfffccfffbffab7eae7eef7eea7eabffbfffee77fbff89f68df6cdf6c9f6880a501a01a00802004081002020801400100,
  0xa4a0848024200417c0804013a0842413a4802413a4842013a080201330201013a4a004138480041324200413000000000000000100000000000000000000000000000001000100000001000010ae104410ea10010004006e0040002a10ae104410ea1001000500c400410080dcae76c4dcea762bba2eba6eba6aba2adcae766edcea7681ba85bac4bac1ba80dcbf76c4dcfb762bfa2eba6fbe6afe2adcbf766edcfb7681be85fec4fac1ba80fdff77eedfffffefff6effefff6effefdfffffeefdff77efffc5ffefffc5ffee0a5016016008020040a1002020801400100,
  0xc0804013a08020133020101300000000000000000000000100000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000d4105628d41056288004026d84400628d4105628d41056288404066c80400228f4927ea9febade2afa2eaa7fae6aee3bfebade2bf4927ea886adc6fcc2e992b8034014014008020040c1002020801400100,
  0xa4a0848024200417c0804013a0802013b0a0102328200813a4a0041300000000000000000001000000000000000000000000000000000000000100001000000010000000000100000000000010000000100000000000000000010000748c74cc56c856882205226622402222568c56cc74c874882204014422410100749c74ccdefadeab2a2faaef6e6aeeabdebedeee74d87489e6a6cddca2e38988fcbe74eedefadeab7f3faaff7f6aeebbdebedeeefcfa74abf7a6cdddf7f3899806501b01b00802004101002020801400100,
  0xa4a0848024200417c0804013a0842413a4802413a4842013a0802013b0a0101328200813a4a0041384800413242004130000000000000000000100000000000000000000000000000000010000010100101454441050540100af002a44ea002a1014544410505401448c01a200c901a2feb6fee6fe7afe2b98af086edcea4c2afe3efe6efef2fea3dc8cc5e698c981a2feb7ffe6fe7bff2bbbef2a6fffee6e2bfe3fff6efef3ffa3ddcce7e799cda3a2fef7fff6fe7fff7fffffbafffffefebbfe7fff7efef7fff7ddfeffffddffbbba0b501901900802004111002020801400100,
  0x1000000000000000000000000000000000000000100001000000890000001000500400000000090000000100000090004014000010100941c706cb470f029820f424f864a120ab434f06c945870298606914c8243c108f5bcf4ecff7afe2beaaf7a6faeea3e6bff3efe6ef5f8f4a98686bdedc2c7f9a8f5bdf4ecff7bfe2bffbf7a6fbefe7e6bff3ffe6ef5f9f4a996d6ffefd7d7fbee00501b01b00802004141002020801400100,
  0x1000000000000000000000000000000000000000000001000100000000000000100440000000000000000501050000004004401010100749c7666de72dc893a2d386e8262ea8b168c3e66dc725489b6863666c9c98988769dfef6fe7bdeab3e7f7e6eeeebeebbfebffe6efef3fc89f7f6b7e6c9c9c99800401601600802004201002020801400100,
  0x1000000000000000000000000000000000000000000000004000400000000000100000040000000000000000000000000000001410100dc9576ee7afada2b9aafbace6e6a6e2bdc3e76ee76fbdc81beae3e6ec1c1c18000300e00e00802004221002020801400100,
  0x3830282018100817c0804013302818133820181390801013382810133020101338300813282008131810081324200413000000000000000080048004008100800000000000000000000000000000000010041024100032028024806422c3228210241004320210000808080808080808543c7e6674587e22e6a6a6e6a2e3e2a27e36546c7e727408880d885c08c808985e3efe6e74d87e23f6a6a6e6b2e3e2a2fe3e5e6e7e727489880d885c08c80898debffe6e7edafeabf6b6f6e6f6f3f6a3fe3fdeeefefa7e8b8c8dccddc9c88998fefffe7e7ffafffbf6f6f6e6f7f7f7e7fe7ffefefffa7ffb9dbdddfdfbdbbb9a0b602402400002004801002020801400100,
  0x3830282018100817c0804013302818133820181390801013382810133020101338300813282008131810081324200413008000000000800000000000000100000000008080000000000000000000000010841004100090000004004400410000100410849000100000040044004000005494f6c6d0d0d021381c384c18791829f69654c4d070d081208420c480608020749dfee6d4f8fe237e3e3e6e3a7b7a2bfeb774ccfe72d4a9aeafeefeeaeaaabaf49dfee6dffaffab7e3e7e6e7b7b7b2bfeb7f4ccfffadfabeeafeefeebeaebbafedffefedffbfffb7f7e7f6e7f7f7f6ffefffedefffbdffbffefffffffeffffe0b601c01c00012004801002020801400100,
  0xc08040139080101330201013242004130000000000000000000000000001000000000000000000000001000000000000549c7e6654d85482182658665ce31ca27e3654cc54d254882a852ac52ac02a8075bfff6eded8feab7fb67fe67ef37ee3ff3f75eefefade89eb8dbbddbec9ee9804301501500082004801002020801400100,
  0x10000000000000000000000000000000000000000000010000000000000000001000000000000000000000000100000000000000000001000000010001000000500440040100110000000080010810000010000000100509cee665c59f2a3222d84464e6af2a17a2454c45c425081a2ae09452a628188749cfe665cdbfea37a2ff6e66e6af2a3feb6deeefe7b7489faaecdddaeeb89987d9dfeeedffbfea37f7ff7e67f7ef7e7febedffefe7bf7b9faaecdddbeeb999800601b01b00102004801002020801400100,
  0x100000000000000000000000000000000000000000000100000000000000000010040004000001000000000000000000000000000000010107e641058fc21c8a746440ec83021d63610c8565210818886214d024aa120d4bcfeee7edbfe23febf7666eefa7623fe367ecefefbd4a99a8eadfdcecbf9b800401501500142004801002020801400100,
  0xc0804013b09020139080101318100813242004130000000000000000000100000000000000000000000000000000000100000000549c7e265498fe02380d784c12c352827e36548cfe1254882206220709880988749cfee674d8fea37f7f7b6ef6f7f2e7feb674ccfef27489eaaeaaefc9c9898805301501500202004801002020801400100,
  0x100000000000000000000000540440040400000000000000000000000000000010000140c1604100812008085c0c4006040211604140c120010088004800521212120dc9efe4654f8762192a7d6e630697029fe16dcce767054a9c88c88cde361a320debffe6edcfafe23b2a7f6e63a6b7e2bfe3fdeeefe72dcabc88c88ddebebabbadfbfff6edefffe2ff3f7f7e67a7f7e6fff3fdfeefe7fdeafdc9d98ddfffbbbba00602002000212004801002020801400100,
  0x400000000000000000000000000000000000000000101010621058b82306070646044b000a10321040b87210090206020381c98188fc9dfe6efcd8fe2bf7a7b6e67e6b3e6ffe3ffcccfe7afc89aeaefeff8dc9dd9800301401400222004801002020801400100,
  0x10000000000000000000000000000000000400040000000000000000000000101000100000100901450461052d001540470465642f0a13834504412505089810d0057024889909cbefe66d6dbfea3f6a67a6e7e6af2a3be3e74ccfe7b7489898daaffaaea8998debfffe6dffbfea3f6f67f6e7f7ef6e7febf77ccff7b7ca98d8daaffaeef899c00501701700302004801002020801400100,
  0xc0804013383008132420041300000000000000000004000400000000000000000000000000010001000000000000004040400002080400440040000990101000101010010101202100000100549e346654501e031a0c346490c01c0b9a141044f07090898981206322600108569e7e6654fafe2b1a0eb4e6b2e03e2bfeb6b4ccfe719c89c98d667feae2cd9856befe6e56fbfe2b7e7ef7e6f7f67e6ffeb7fdccfff3fc89c98deeffeaeacd985effffee77fffeeffffef7e6f7f77f6fffbfffecfff3ff89cfcdeeffeeebcdda03601d01d00322004801002020801400100,
  0xc0804013a0842413a0802013282008132420041306040213000000000000000000000000000000000000000000000000000001000000010000004444000044000002000000020000000044440000440000200100002001007636dc447672dcaa9a9eeeab9adaeeaa7636dcee7672dc00b8bc0111b8f80100feb6fd54fe7adfabda9eeeef9edaeebbfe3edffefef2fd01bcbc4511f8f8455406401901900802004001002100801400100,
  0xa4a0848024200417c0804013a0842413a4802413a4842013a080201328200813a4a004138480041324200413060402130088444400884400221400002250000000884444008844002214010022500100549c44ccfed844893a1466013a506600fe9c44cc54d84489b2142300b2502300549cf7eefed87fab7a3efecd3e7afe88fe9c7fee54d8f7abb6b6ab88f2f2abcc54bdf7fefedb7fef7e3fffef7e7bffabfe9f7ffe54f9f7eff6b7ababf6f3abeeddbffffffffbffef7f7fffff7f7fffbbffbfffffddfbffeff7f7efbbf7f7efee0b501c01c00802004011002100801400100,
  0xa4a0848024200417c0804013a4842013a080201328200823a4a004138684021300000000000000000000000000000000000000000000000000000100000001000000000000000000000000000000000000000000000000000000010000000100440400004440000000002200000022004404000044400000000001000000010076366444767246000a1caaaa0a58aaaa7636464476726400a0948989a0d0898876bee4cc76fa4eaa1a1eaebb5e5aaeaa76be4eee76fae488f4b4c989b0f0c98876bef4ccfefa5eab1a1eaebb5e5aaefbfebe5eee76faf489f4b4c989b0f0c99cfffff7feffff7fab7edfeebf7edfeefbffff7ffefffff7abf6fdefc9f6fdef9c07702202200802004021002100801400100,
  0xa4a0848024200417c0804013a0842413a4802413a4842013a080201328200813a4a004138480041324200413868402134400000044000000001000000010000044000000440000000010010000100100cc948800cc5888010036042200720422cc1c8800ccd088010036412200724122dcb4cd66dc5acd2310be8caf10fa8caadc1ecd66dcf0cd2310be416210fa4122dcb4ff66fe5affabbabeaeaffefaaeeafe1effeedcf0ff23febe7362bafa7326dcb5fffffe5bffabfebfefaffefbefebfe1fffffdcf1ffabfebf7773fefb7726fffdffffffdfffefffffefbfffffefebffdffffffffdffefffff7773ffff77360b601b01b00802004031002100801400100,
  0xc0804013a08020132820081300000000000000000000000100000000000000000000000000040000000000004a10048442520c00001420a1405020e042120c044a5004800c141001081011005e96fce4deda5e8b2a3eaeaf6e7abaebde9e5ece5ed2fca1ecbcf1e1acf8f1a45fb6fcf7ffda7eab7e7ebebf7e7abeebff9e7eff5ff2fca3edbdf1e1adfdf1a403401b01b00802004041002100801400100,
  0xa4a0848024200417c0804013a0802013b8a0181328200813a4a0041324200413060402134498ec444498ceaa2a2600aa2a6200ab4498ceee4498ec00a2260000a2620000dcbcfc54fedadeaa3b3eeeff6e7aeeabfe9edefedcf8fc00e6b63355b3f2330008201201200802004101002100801400100,
  0xa4a0848024200417c0804013a0842413a4802413a4842013a0802013b8a0181328200813a4a0041384800413242004130604021300100000001000000000000000000000001000000010000000000000000000004436440044724400019c000000d800004436440044724400009c010001d80100feb6f6eefe7a7eab8b9ffeabdedbfeabfe3e7eeefef2f6abfcbdababa9f9abaaffb6f7feff7a7fab8b9ffebbdedbfebbff3e7ffefff2f7abfcbdabbba9f9abaafff6f7ffff7e7fefcfdfffffdfdfffffff7e7ffffff6f7effdfdefffedfdefee0c501501500802004111002100801400100,
  0xa4a0848024200417c0804013a0842413a4802413a0802013b8a018132820081324200413868402130010000000100000010000000000000000100000001000000000000001000000cc3474ccee5256aa2336ae232272ae22ee1656eecc7074882236c8002372c800dcb4f4ccfe5a5eabebbfaeafaefbaebafe1e5eeedcf0f489aebfd9d8ebfbd988ddb6f7dcff7a7fabffffaebfeeffaefbff3e7ffeddf2f789eeffd9d9ffffd99c09401801800802004121002100801400100,
  0x100000000000000000000000000000000000000000000400000000000000000050000000000004000000000000000001000100040c0c44064a2c21d21e0881825a0880060e2c6404480c010216500103020100f4bcfce4fe7a7eabdb9eaeab9adabaeafe3e7eeef4f8fca1a6b6f1a1f3f3f1a0f4bdfcf5fe7f7eefdb9fbeefdedafeebfe3f7efff4fdfce5b6b7f1e5f7f7f5a400501c01c00802004141002100801400100,
  0xc0804013a0802013febcf645feda7eabda3fbebb9e7bbebbfe9e7eeffef8f601bcb7fa11f8f3fa4402100e00e00802004181002100801400100,
  0xc0804013a080201354b6fceffe7adeab7a9fbebb3edbbebafe3edeef54f2fcabb6bd50bbf2f950ee02100f00f00802004191002100801400100,
  0xa4a0848024200417c0804013a0842413a4802413a4842013a0802013a4a0041384800413242004138684021366004400660044010004000000400000660044006600440100040000004000006694eecc6658ee890abe22880afa22c8661ceecc66d0ee89a0be2288a0fa228c76b4fecdfe5afeab1abf76ab5efb76eafe1efeef76f0fe89f4bf3289b0fb328cffb5ffcdff5bffef5fffffff5fffffebff1fffeffff1ffcdf5ff77fff5ff77ae0a4019019008020041a1002100801400100,
  0xc0804013a080201300100000000000000000000100100000001000000000000000000001001000045e30d4a47c1a5680081ec6214c5ac6607c1a56845e30d4a064940aa120d00aa45ebcf6e4fe7adeaa2b9feeeb6edbeeebfe3edeee5ef8f6a0ecb70be1b8f71ab4023016016008020041c1002100801400100,
  0xc0804013848004130604021300000000000000000100000000000000000000000000000000000000000001004410000008000000011020000010000000000000000044010004000000100100543c40c4c8108c822b382220005284820612404cc890fc01268462024050010054bcf6eefe7aceab2b3fbeaa9edaccaa669e76eefef2fc01e6a7faaad8f8014455bcf7efff7adeab2b3fffaadfdbfebbfe9e7eeffef2fd45f6f7fbaaf9f9014403501d01d00802004201002100801400100,
  0xc08040138480041386840213000000040000000001000000000000000000000000000000000400000000010000100444405000000100000000500000001040440400000000140000005001000410666650da0e8989884022425004080412fa6444628489aeb60022a0d00188dc946e66fefa5eaba9bffeaa5652aec9ee1efe6666fac489aebf3222b0f0898cdcb4ff67fefa5eabfbfffeaa5e5baeebfe1efeee77fbf489aebf7222f0f1d99cdfb4ff67fffa5fabffffffef5f5faefbff3efffffffff58baebff7e7f5fdff9c03602102100802004221002100801400100,
  0xc0804013a48024130000000000000000010000000000000000000000000000000010000000000100000004004010000001000000000000000000404004000000001400000000010080344446485a28005100020000582060803442484c00000080b402002858718494b4c64ffcda3cabd3968eaa2c5a2e6af63edeec4ed27ca1a6b6020a28f8f1a4f4bcf64ffeda7eabdbdfeeba6e7bbeebfe3edeee5ef2fca1b6b70a1aa8f9f1a4f5bdf74ffeda7fafdfdfffff7f7bffebffbfdeff7ff3fda5f7b71f5fbdfbfda402602002000802004241002100801400100,
  0xc0804013a48024130000000000000000011000000000000000000000000000000004000000000100401004040410000001100000004010000000040404104001100400000040010474b4eec6ee58ca2a0b1eaeaaaefafea8ea924ceec6faf429f69682822070096c7db5fec7fe5afeab5b1faefaaefbfeabfebe5eefd6faf56dfeffc2d2e0f1796c02401a01a00802004261002100801400100,
  0xc080401328200813242004138280021306040213000000000000000000000000000000000000000000000000000000000000010044144a2e5450000a80242a2003922a0aa4104e4412104c000010010108580100e49e5eee54d8460aa6b6faaaa3f2eaaaee1edeee5e12fc00acbc0101f8f80100fe9e7eee55fcf7abe6b7faaaa3f3faabfe3edeeefef2fc05bcbd0115fcf8415405401c01c00002004801002100801400100,
  0xc0804013282008132420041382800213060402130400000000000000000400000100000000000000000040000010000000100000040400004000402000041000014000000400400410104000001000000010000044b47004f4da40a00a145000015050010e14e444f010c4a00a1000090050010044bcf4eefeda74a12e3ff0a2217bd2a5feb6fc44ff7acea08a9ea1ab90da29a054bcf6eefeda7eab2e3ffeea6b7bffa7feb6fc44ff7adeabde9eabab9adaabe854bcf6ffffda7fab6e3fffee7f7fffafffb6fc44ff7afeefde9fabbfdadbabee5fbef7fffffeffef7f7fffff7f7fffefffbffcd5fffbffefdfdffbffdfdbebfe05702302300012004801002100801400100,
  0xc0804013282008132420041300000000000000000000000000000000000000000000000000100000001000004010000000100000000000000040000000000040000000000010000100100000461006c2045002000204808209408088401006460010140100140101081000087696a6c6447836a3622ea2a26d6abae9c632d6462c72d401b0b48d81b8f88d88769ef6e65cf876ab6a3ebea66f7abeebfeb6d666ee7afc81b0bccd99fcf9cd88779ef6eefcf97eab6e3fbeee6f7bbeebfeb6df77fe7afe8bf9bdcddbfcf9cd98f7fff7fffffbfeab7e7fffee7f7ffeebffb7dff7fe7bffefffbdcfdffdfddd9803702202200022004801002100801400100,
  0xc08040132820081324200413400000000000000000000000010000000000000000000000000400000000000040000008000000000000000001000000000004400000040000040001004000004410084844500009001008080310000348100c4c80100c0108140401465000005c9c2c6c46d83489a0b22a28a3f23a23f83acc4c8ab2dc01881e252146d22422dcbc3eec66dab6abe2b7baaaa7f3baebfe3efccceef2dc23ca9e6731c6da6722ddbc7eef76daf6abf2b7beaef7f3beebff3efccdfef2de67de9e6773dede6732fdfd7ffff6dbffabffb7bfeef7f3ffebffbffdfdfefbdfefdfdf677fdedf773203701f01f00032004801002100801400100,
  0x10000000000000000000000000000000000000000000000549000a844d0100a0b1420800050000a083044e4083044011814800100500000549ef6eefef87eab6bb7beaa6ef3beafda3efcefeef2de01dabcee119ef8ee4000301401400082004801002100801400100,
  0x100000000000000000000000000000000000000000000004000000000500000010000000000000080000400000004000000000100100000f01c2a404458b281211e8a28005aba20f012de44cc12fc2090140483105a0480fe9c6ecf445af6abe13faeaae27abea5fe32de44ee5afca1f09e44bbbc5a44a0fefd7fff54dbf6abe3bfbfaee67bbeafffb6df45fe7afdebfd9f45bbfddb54fa00501f01f00092004801002100801400100,
  0x1000000000400000000000000011400020000000000000044000000000000000100400080449c648656f844a927347002227060493e14fc449648c6089c1c228192782288dc9e7eee76f8f6abe73efaaaa27bfaebfeb6fc66fe7ade899ebc2299daf8229800401a01a000a2004801002100801400100,
  0x100000000000400000000000001044000000000000000440008004400001000010050000054a4506c5cc244a2273652a8285242638c12ce447c12ec03149c882138d0882276bcf6eeddda7fab6fb6faaa2af3fbebfe3edecdfef2fc23bc9e8833f8db8932004018018000b2004801002100801400100,
  0xc0804013a0802013282008230000000000100000000000000000000000000000001000000000000000000000000000000010000000000000000000000000000000100000000000000000000000000000001000000000000000000000000000000010000000000100000001003a2610c0121210000a0600c00a020080120610403a321080084421e1080021a47ea654c476725c006aae8ec36eaace8276265c447ef254800c4ce1e10818a1a4feb65ce47efafe8aeaee9edbeeaedfdf7ebefecefef25ca01c4ce1e11818a1a403601901900802004001002140801400100,
  0xc0804013a080201328200813000000000010000000000000000000000000000000100000000000000000000000000000001000000000000100000000000000000010000000000000000000009000302a101012004004044540400400100012009010302a0004004000000100d414f66ed4d87e2ae2ae0c4de6ea4c08d49c7e6ed450f62aa6a6c949a2a28908f41cf6eedefafe2bfabf3f6ffeeb7e2bdebefe6ef458f6aba6e7fbeba2b7bbee03501801800802004011002140801400100,
  0xc0804013a08020132820081300000000001000000000000000000000000000000010000000000000000000000206144402d2140a80865061808210200286144e025214001c0c016118080120de06fce4d6d2fe2baaee7e6faeba3e2ad686fe6ede52fca1dcadb1e1d8e9f1a4fe17fee5defffeebbaef7e7fbebb7e7bdebffeeffe57fee1fcbdb1e1fcedf1a403401901900802004041002140801400100,
  0xc0804013a0802013b8a01813282008130000000000100000000000000000000000000000001000000000000001000000740c1c641a7a7a0aa12402c3a02042825e2e3e4e305858201606206013022020f41c5ce4defafe8bbbfededfbeaacedadebefecef4585ca1f6a6e1e0f7f6a1a404301401400802004101002140801400100,
  0xc0804013a0802013b8a0181328200813000000000010000000000000000000000000000000100000000000000000000000000000001000000000000000000000000000000010000000000000000000000000000000100000000400000400000000000000001000001000414110000100908490c410d09000098400480c8000081084904490d090801804c14918008108f6b6d6e476f2d621abae2e6baeaa6e2b76b6d664f6f2d6a15c0cd9c959088988feb6f6ee7efafe2bbbaf2e6bbeff7e2b7ebefe6efef2f6ab5c0cfbff5908abfafeb7f6ee7efffe6bffffae6bfffffe2b7ebffe6efef7f6eb5c9cffff5998effe04701f01f00802004111002140801400100,
  0xc0804013a08020130000000000000000000000000000000000000000000000000000000100000000000000000010000000000001000000000000000000100000000000010000000000000000001000000040000100000000000000000010000000000081000000843204100432f01002484e14c1480a148032a410063250100000a430c100a030847e0456c47ef0568a48ee14c34caa14827ea456ce7e5056800ca43ae108a07aa4fe0cf6e47efafe8b6aee76cb6eaa368b7eaefecefe58f6a10cb6bae108a2faa4fe1cf6e57efafe8beaef7fdbeeab3f9b7ebefecffe58f6a10cb7bbf109a7fbf402702902900802004181002140801400100,
  0xc080402300000000000000000100000000000000000000000000000000040000000001003014964608101000012410484000c4801014024a16d25020908412620808a1a03414b6e66a7adc0a29ec5a4a6ea2cc881e94226ed6d25c20d48432620808a1a0b41cf6ee7bfbdc9ab9ed5e6befeacfdf1e95fb7ffef25cb0d7e4b36b080da1e001401801800802004201002140801400100,
  0xc080401300000000000000000000000000000000000000000000000000000000000001000000000000000000010000000000000000000000000000000000000000000100000400440018100011000040000004001010004400100400000400400000090814143266f8fada00b98e30c0a6a20e091016bae67072148808463062c000c98cfc147ee6fefafe0afbafbeeaaebb0e1b5ebffeeef67ad4893e7ef2e2c081e9ac01501901900802004221002140801400100,
  0xc08040132820081382800213000000000000000000000000000000000000000000000000000000000000010000001000001000000000000000000000000000000000000000000001000001000e041244101012a08004006001821a001a0e1444ba1244000844a1610808a1a05e1c7e6e505872aac686b8ead382faaa5e3ed44efe525c000c4ce1e10808a1a4debefe6ef458f6ebf6a6bafaf7a3fbab7ebefecefef25ca04c5de1e50c49a1a403501d01d00002004801002140801400100,
  0xc080401328200813828002130000000000100000000000000100000000001000000000000000000000000000b414f6e410b0ee2ad80e1a4859003009f4a654e430f0f00a000f82c108008102f41df6eedefafe2bfebf7a7efffb7b7ffeb65ce47efafe8bafefcbcfbeabcb8e03301201200012004801002140801400100,
  0xc080401328200813000000000000000000000000000000000000000000100000000000010000000052163666c0d074029286064a8d88080872360240567290804005256140082d20d63ef6eefcd8fe2bbaee7e6abfba3e2bfeb67ec67efadca9c88db5e9ccc9eda802301601600022004801002140801400100,
  0xc08040132820081300000000000000000000000001000000000000000000000000000000000000000000000000100000000000000100000000000000000000000000000100000000580c00400050000000041040010000000008004000100000000c014100000000dc9c284a54583222b0a49ccaa1a2968b583c9ccc787054016a0cc5c34e228782fc9cbe6ed478f6abb2e4bceab7a2beab7ebc9cecfef27e816a2cc5c36e2ac782fd9dfe6ede7bf6abb2f7fefeb7f3bebb7ebfdcedfefb7edb7e2fc7c76e7fc7c202602002000032004801002140801400100,
  0xc08040138280021300000000000000000100000000000000000000000000000000000001000000000000000000100000010000000000000000000000001000000000000100000000f0be1662545816a291a41eea98a214aaf0be48c456f21aa06a440e616a0084a0f4fff66fde59feabbba77feebea33eefffbf5cce7ef2fea1fb4ddfe1ef09cea002401601600082004801002140801400100,
  0xc080401382800213000000000000000000000000000000000000000000000000000000010000000000000000000000000100000000000000000000000000000000000001000000000000000000100000010000000000000000000000001000000000000100000000000000000010100001040040000008001000004000101000000a0041000000005814a066e450b20ab10eb448a080be085a14a4c0fe501c08004ea0c340222402da1cfeeef4d8f60ab38ebe4ab4a0be0f7e36fee4fe725c0b48efe4cb44abe48adf1dfeeef4fbf62bb7afbe6eb7bbbe2f7eb7fee5fefb5c8b58ffe5cb4dfbe48e02702002000092004801002140801400100,
  0xc080401300000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000100000000000000000000000001000000000000000000000000000000000000010000000000000000001000000100000050000020000000000010000000000041000000000414126c1458260855069860d000502016065044361850082e848049228882289c3efe6c16d8f628d7c69868d280d2293eb6dcc4fefa56882e8cc2e92a8982a8fc3efeeed6d8f62bf7feba6bf6abfb2b7eb6dcc7fefa7ea92fcdc2e92f8d82bc01701d01d000a2004801002140801400100,
  0xc08040130000000000000000000000000000000000000000000000000000000100000000000000000000000001000000000000000000000000000000000000010000000000000000000000000100000000000000000000000000000000000001000000000004400010101000010400405000000000040000041200000004004108200000149cf246d470fca2d7c432c8528278813ebe7cc41ef25c028c2ca0c38823a882d69cf66efc7afeabffe67aeafaa37aabbebe7eec7ef2dc828c2fe8c3882fa88201601b01b000b2004801002140801400100,
  0xc08040133028181338201813362412133828101330201013888008133830081328200813181008133630061324200413121002130604021314004420500020000014024600500000140064005000002000000000000000007c3454ecf47074008a9e8ace8ada8a8b743cfc4474f054200000222200002020feb654ecfe7aff8ade9fdecfdedbdf8bf6befc447efadfaaaaaaaaaaaaaaabaaffb677eeff7affabdedfdedfdedfdfdff7beff667ffaffabbfffeffffbffabfe0e401901900012004001002800801400100,
  0x3830282018100817c080401330281813382018133828101330201013888008133830081328200813181008132420041300000000000000000000000000000202000000000000000000000000000000000810008880100000000400440040020200188800009000000000212000002020fc3cdcccfcf05488ca9e8ace8edacf8a7cbcdcccf4f8dc002020213020202232fe3eddecfef2768bca9e8ace8edacf8a7ebefdccf6fade236622673366226632febefdfcfefafebbdedfdecfdedfdfcffebefdfcfefafebb6f3fefffe7f367320b501b01b00032004001002800801400100,
  0xc08040133028181330201013888008132820081318100813febe5eeefe72f488dc9c8ccc98d8c989febefe4e76fadca0e0a0e1a1e1a1e1a006100f00f00042004001002800801400100]

private theorem passed1_1 : rows1_1.all verify = true := by decide +kernel

private def rows1_2 : List ℕ := [
  0x3830282018100817c0804013302818133820181338281013302010138880081338300813282008131810081324200413121002130010000000100000001000000010000000100000001000000000000000000000f414c484d0b04080001080808090000054b4c484f090c0000202000000000202f434f4c4f0f050a02a3ea8eca0f0232274b4d4e4f0f0f0004a0a4a0a480c4a0efe36f4ccfcf056abfabfaaeeb8f8ebab76bedce4f4f8fe034e0a4f4b4b4f4a0efe36f4ecfefa7eabfabfbaeebafafbab76befce4fefafe2b4e0f4f4f4f4f4f0efe37f5fcfffe7fbffebffefffefbffbb76bffdf4fffeff3f5e0fefffdfcf6f3e0c602202200052004001002800801400100,
  0xc0804013362412133020101336300613242004131210021306040213000000000000002000000200000000000000002000000000000100000001000050340044147044a80ab48b64827802a850b40064147844000801a801800120005e3e54ced6f276a88abc8bec8af88aa956befcee56fa5600ea01aa01ae01ee00fe3e55cefef2fea9dabc9bec9ef8dea9f6befdee7efade01ee01ef11ee01ee10fe3f57fffef3feabdfbdffeddff9ffabf6bfffef7efbde33eed1ef31ee1deefe07502102100082004001002800801400100,
  0xc0804013302010332420043300000000000000000004004400400000000000000000000000000000000000007e201088f62056880e94ce64c25802a872a8dc0036a8560022802000220822887e3654cef67256b80ebccfecc2f803a876bedc7676fa56002288208822882388033014014000a2004001002800801400100,
  0xc0804013302010132420041312100213000000000000000000100100001000000000000000000000000000010000000072b054ea565256802a9cebcce0d822885698504276f256a00ea10e21042106a0febef4eefe725e88ba9cebccffd8ae8976bedc4efefafea04ea10ea10ea54ea4043016016000c2004001002800801400100,
  0xc0804013888008132820081324200413060402130000000000000000000000000000000000000000000000000000010000000000000000000000100000000044000000000000000000001000000001010000010022144444225054a8809400440858a8a8003644440072fc00828201010a0a0100f636eece7e7254a9da9ea8ec9edaa9a976b6ceee767afc01eeaa0111eeaa0154feb6ffdefe7a55abda9ffced9edbeda9f6bedffe7efaff01eeae4555eeea317405501701700102004001002800801400100,
  0xc080401388800813282008132420041306040213000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000101000001003014000030501000081c004480d00000103400001070100000008b8b000003027e3644ecf6725602b8bc88ccb8f80203763eec4476f256020400abab40008b8a7e3644ecf672fe8af8bd8acebcf98b8b763eec4476f2deaa4400abbb4400abfefe3f54eefef3fe8bf8bddecfbcf9cfcf7ebffe44f6fbdeab6424efff6460bbfe05602102100112004001002800801400100,
  0xc08040138880081328200813242004130000000000000000000000000000000000000000000000000000010000000000100000000000000000040040180880801000000000000000000001000000000036345266045270002a3e80c41a5a81803436724606505020004021210808a1a47e3656eeee7af480babe80c51e5ac989763efe466efad4a00e4ae1a10e0ae1a4fe365feefefaf489babf9ccdfefbd98976beff4efefadca11e5ae7a74e4ae1a404501c01c00142004001002800801400100,
  0xc080401388800813282008132420041310000000000000000000000000000000100000000000000000000000000000001010000000100000000000000010000010100000001000000000010000000000343240042670420200140a4e90d00202363040042472420200000909a0a00100b43644446670420a889caaee94d06b2a36b4444464724a02a0e00b0ba0a00b0efe3ef4ccfe7256aa989caaee9cd8ebab7ebedce476fafe02b4f04b0ba4a04b0efebff4ccfe735eaa989daeefdcddebebfebfdce476fbfe0afdf8cf8fe5f04f0e04602502500152004001002800801400100,
  0xc080401338201813242004130604021300000000000000000000000000000000000000000000000001000000010000000010100000100200000400000040002020001002200000000100000101000000081654448052462008848b44804802a976901066761800000182aa01010a4600fc365444fc7246a83c9e8becf0da8aa976961066765a460001a2aa01012aee00fc365444fc7266a8bc9e8becf8da8aa9769efc6676da460101aaee0101aaee44feb654cefe7aeea9bc9f8bedf8dbdea97ebefceef6face2101aaee1101aaee54feb675eefe7affa9bcdf8bfdf8dfdeb97ebefefff6fadf215daaff57d5aaef7404702d02d00182004001002800801400100,
  0xc080401338201813242004130000000010000000000000040040000000000000100000000100000101000000e63414e6f65a160018beabcc80da2288623e5c4672505ea001420a21a10a02a4fe36f4eefefa5e88dcbeebcc98faae89febedc4e76fafea0e55a4ea1e50a4ea4033017017001c2004001002800801400100,
  0xc0804013a88820138880081318100813242004131210021306040213c23644e4fa7254280a1e0a4e88d829286296e44472fa7c008282aaab00010100feb654ecfef254a8da9edbcef8f8b9a8f6befc44f6fafc00eeaaeeaf4511055407201401400202004001002800801400100,
  0xc0804013a88820138880081318100813242004131210021306040213000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000100006836464450305600e8bca0e4d8d88282623c44467010540200000000a9bda3a27e3e7ece7672f682f8bca8ecdada8a8a7e3ede6e7672d6a240004400abffafaafe3ffecefe7aff8bfcfda9eddfdb9bcb7ebfdeee7efadfab4c1c6421ffffeffe07501a01a00212004001002800801400100,
  0xc0804013181008130000000000000000000000000000000000000000000000000000000000000100363250640e504020021686c680d0a4a036327044045a6000020222220c090100fe3edcecfe7adca99e9ecfcebcf8ecb97ebefccc7efafc8966622223cd89dd9802301601600222004001002800801400100,
  0xc08040131810081300000000000000000000000000000000000000000000000000000000010100007e14544ce6706202a8bcacec08180e0a543e5c4464f242220808080821216322feb676cefef2768bbcbdedec9edbce8bf6bede66f6fade2388ccc8897733673202301901900232004001002800801400100,
  0xc080401338281013242004131210021306040213000000000000000000000000000000000000000000000000000001000000000020000000001000000010000c009002a81012104044124000018001a0000002007c30f2e4f470e620b89ea8ce0ef84ea95ebe5e4456fa560001a201ab2a01e200feb6feecfef2fea9bc9ffccf9ef9cea97ebedf447efade0145ae41abee05ee7005401801800282004001002800801400100,
  0xc08040133828101324200413000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000001000100000100007034222430303608a01c804612d802a9461644c45650d48001000521000902007c36766cf6787628f89ea8ced2f88aa976b6dec4765ad688cd42cd2322892298fe3e76ecfe7a77a9f8dea8cfdbfd9aa9f6bedeccf6fede89cd62df776699269803501d01d002a2004001002800801400100,
  0x3830282018100817c080401330281813382018133828101330201013888008133830081328200813181008132420041300108000009000000000000008080808001000808010000000000000000000005696c4c4d4d8cc010a1e084c08580909d616c4c4dcd044894602c480c4804400769effe6dcf8fe2b7a3e3a6e3c787f2bde36f7eefcd87eabe6a2e7b3eca8eebaf6bffff6fcf9febb7e3f7e6e7e7b7f2bfeb7f7fefcf9febbeebfefffeefbeebaf6fffff7fefffeff7f7f7e7f7f7f7f7ffef7f7fffefffeffffbfeffffffbeeba0b501801800022004011002800801400100,
  0x3830282018100817c08040133028181338201813382810133020101388800813383008132820081318100813242004131210021300140004001000000014000400100100001400040010000000000000000000005414640450184820001500440050010154144424581060084000400040004000f49cfe665efafeabaabf0a4e22728181dcb476eefe5afeabeaaa4a4a6262c080f49dfe665efafeabffbfbeefbefbfda9dcb576eefe5afeabeaaaeafaeaeee8bcfebfff7f7fffffbfffbfffffffffffbffebf7fffff7fffbffeeaeffbfbefeafe0c501701700052004011002800801400100,
  0xc08040133624121330201013363006132420041312100213060402130010080000900000000001000000000008100080001000004000000004004400509408443cf8cc800a9409c408d20881f8b400c41c504c88ee214c8164abc408549eff6efef8fea36ab72be72ef36ea3fcbef7eede507eabfeabefabfeabeeaa5e9ffffffefbfeb37fb77fe77ff37fa3febfffffded37ebbfefbffbbfebffefe07401801800082004011002800801400100,
  0xc08040233020102324200423000000000000000000000100000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000801001000018800800000000000000000000000000000100d41cee4654d8c428b43665647278a028dc1446eed458e4080802088002800100dc9efee676f8fe2ab63ee56cf27aa128fc367eeeded8f6aaeab22aa22ebaefaa035017017000a2004011002800801400100,
  0xc080401330201013242004131210021300000000000000000000010000000000000000000000000000000000000000005098d0e054d8dc008836494440728003d01050c8dcd054a80400040004000400d4befeee5ed8dc23aa37cb66ea728823dc1e56eedef0fcabaf2b2e992eabac1af5bfffee5ed8ff2bfe77ff67ff73fe63dd1f77eefef8ffabafbbaffbaeffafbe04401a01a000c2004011002800801400100,
  0xc0804013888008132820081324200413060402130000000000000000000000440000000000000000000000000000010000000000001c44000858900020340044005000010814440008581080440001004400808054bcee44dcd8f6802a3e004402528181fc1444eedcd8d4a26c2801014c08818054bcee6ededafea37a3fe6e73e7ba3a3fc146eeededaf6ab6e2e81814e4a819054bcfe6efedafea37a3ff6e73e7be7a3fc147eeedefaf6abfebeabbbfefaa3f65dbffffeffdbffb37f7ff6e77f7fe7e7ff1dfffedffbf7bbffbfefbbfffbbbfe05602302300102004011002800801400100,
  0xc080401388800813282008132420041314000000001000000004004000100000140000000010000000000000000000001414800044500000889c00440050010014140080445000000000010000000000d49cc80e44d8ea20aabe0044befa6121dc944a8ccc5060aa040049190400e0b0f49cfeee5efafa23babf0246befb6323dcb4feeefe5a72abaeeacb9b2622ebbef49cffee5efafe23bebf6667feff6363dcb4ffeefe5a76abbffeebfbafaafbbefcddffff5efbffb3febf7667feff7763dcfdfffffe5bf7bbbffffffbefbbfbbe04602302300142004011002800801400100,
  0xc080401338201813242004130604021300000000000008000004010000400000000000000000008000000000000000004618984444104c80003c0144a0500881441010ccc4124c800000000100004400f6bcdc6e5458cca3863f2be6e25b2aa3d414f6ccfc7a6e8903a8d409a9024c80febcfe6e54dafea3f63f6fe7f67b6ea3de14f6eefcfa7eababbeffbbabfaeffefebdfffff4dbffa3f77f7ff7f77f7fa3de3dfffffcfb7fababbfffffabfbfffe04501b01b00182004011002800801400100,
  0xc08040133820181324200413000000000010000000000004004000000000000010000000000000000000000040100000001004000000010400400001400000001000040000000000000000004094144cd0589c00128ca14400520821c81404ccd850048940000001000004004e9cfecef4fadc2072beab4722fa8e23feb464ccdc524eab63aaa419fb220db04e9cfeeef4faff2376bfef6772fbae23feb476eedc5afeabebeeafdbfbaa8fbe5e9dffeefcfbffa376ffff6772fbbe27ffb476ffdd5afebbffffeffbffabefbe036022022001c2004011002800801400100,
  0xc0804013a8882013888008131810081324200413121002130604021300000400100000000000000000000000000004001000000000000000000000004014040410101400400000405040000040140404101014004000440100010000c29c4c0e50985c28e0b4a0e472722929c8964e0cd8107c08c296440120212120de9ede6efed8fd2be6f7a1e47a7a2b2bde9e7ecedcfa7fa9f2b6eebba3a7a9a8fe9efe6efedaff2bf6f7a3e77f7b3b6bdebe7eeedefa7fabfebfffffabffafaafedfff7effdeff3ff7f7e3f77f7f3b6bdeff7ffedffe7fbfffbfffffebffafbe07601f01f00212004011002800801400100,
  0xc0804013a8882013888008131810081324200413000000000000000000040000000000000000000000000000000000000400000004000000041000000004000000000001040000000410000000000001040101001410084404304800a2a60504020206031410004c241040080000000104010100dcbcce4edcf8ec29a2b687c622720e0bfc9c4ecefcd86ca982820213e5e10100dcbcfe6edcf8ee2bb2b6e7e72a7e6f2bfc9c7eeefcd86eaba6b29b9be7e3cf9adcfdff6edcf8fe6bb7f7f7f73e7f6f3bfcdd7feefcd87eebfefa9b9beffbefbaddffff7efcf9fe7bb7f7f7f77e7f7f3fffdd7ffefcf97efbfefbfbfbeffbffba05701d01d00222004011002800801400100,
  0xc0804013a8882013888008131810081324200413000000000000000000000004000000000000000000000000000000000000000000000000000000000000004400000000000000000000000000000000000000001418804004988000081c0544001004001c1000c08c1000800808000105014400769cfce456dafa832a3f6d6ca2b2e4a0dc36f4ecde52d2ab180828290d494c08769effe676dafea33e3f6f6ea6f3e6a7de36f7eede72f6abb8a8e8b9efebeda877dffff676dbfef37f3f7f6efeffe7e7df77f7fede73f6fbbffafefbfffbefba05601b01b00232004011002800801400100,
  0x100000000001000000000000000000000000000000000000000000000000000010000000050105040449040000034000400300001101010880c10008a0020010100000000d6bcdc64e4d0ec81123f406606f24ca3de145aea4c104e8b03a8099154ab4d80febdffe4fef8fca3b63ff66f2ef36ea3de147eeede507eab8baa8bffffabfdaafffdfff7fefbfee3f73ff66f7ef76ee7de15ffeefe51feebafbeabffffeffffe00601a01a00282004011002800801400100,
  0x1000000000000000000000000000000000000000000000000000000000000000100000000600c040456184400001400441050000190940000909016000400050102010000769cfc6c76f8dc287ab622c4f27aa209dc9c76ceded8d6896fa2e5190269820876bcfe6e76f8fe2b7af72ae7f37bb36bde9cf6eeded8f7abefeaefbbaaebafba00501c01c002a2004011002800801400100,
  0xc080401330281813382018133828101330201013000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000216024602520001808020200808a9a90216024602520001808020200808a8a8d69676665e5afca9e8bcb8ecacf8fda9d69676665e5afca9fca9fca9fca9fca8deb7f66f7edbfca9fdbdfdedfdf9fda9f69f7ee7de7bfca9fdbdfdedfdf9fca805501e01e00062004041002800801400100,
  0x100000000000000000000000000000000001c1cccccd0d000010a1e386c025233221c1cccccd0d000010202a0a0828222227e9efcecdef2f62b7a3e386c3e7a7f2bde3efcecf6da7ea3f7b7f5e5f7f3f6a200301601600072004041002800801400100,
  0xc0804013302010130000000000000000000001000000000000000000000000000000000000000000000000000000000002040104000000010000000000000000000000010001000042140044065246800a94494442500281429400440652460002812021000120a0569e544e56d27ea90a947b644a583aa9569e74ee5e5a56811ea1bca194a134a05f9ed46edef27ea97a9d7bed7ad97aa957befceede5a5ea1bfa1bea1bea1bea05fdffceffefafee97ebd7fed7eff7fadfffffcefdeda7ee9bfa1bee1bee7bea402602202200082004041002800801400100,
  0xdebed4ee56d25e298a3cbb6d8278b229561e5ceedefad6a15ee1fea1dea57ee400100e00e000c2004041002800801400100,
  0xc080401330201013000000000000000000000100000000010000000000000000100000001000000056864446564a46880e946d644a502aa156864446564a46889201b0219209b2287ebefceededaf7a82ebd7ffd6af93ab9de9efceef6fa7fa8b3b9b2a9b3b9b3a8023014014000e2004041002800801400100,
  0xc0804013888008132820081300000000000000000000000000100000000000000000000000000000000000001000000400400000001000040050010010000004004000000000000100000000120000040250000120300004005001011002000400520001202000010000000016166e46ce5ae0812236084c0a5a89891616466e4edac0a1b2e211018a8a908456967e6ededaf4a96a3ebced7e7afda9d6167e6ededafca1beeaf1a1aeaaf1a45eb6fe6fdedaf4ab6e3ffced7e7bfda9f61e7eefdedafea1befef1e1aeaaf1a45efffeeffedbf4af7e7ffded7e7bfdadfe5ffeefdefbfea5bffff1e5bffbf1a403701e01e00102004041002800801400100,
  0xc080401388800813282008130000000000000000000000000010000000000000000000000000000000000000000000000000000000100000001001000000000000000000000000010000000016044044064040000010000400500101140640440442400000000001000000009606504c06f25a03081c2a6ea0f0232316865844a652520b1040bbaba0a032269e9ef4cc46f27a0b889c3e6ffcf87b2b9e9edce4e6525a2b94c0fbaba4a0fbaefe9ff4ec5ef3fe2be8bc3e6ffcf87f2bdebffce4f65b7eabb4f4fbeba4a0fbaeff9ffcefdff7fe6bfcfd7f6ffcf97f2fdfbffeedf7df7eebb5f4fbefb5e0fbae03702502500112004041002800801400100,
  0xc0804013888008132820081302140044005210010004104400402120001600440250100100000001000030209616cece525a742182965c4c0a5a7d291696cece5a527421968281815a0ab0e4de96eeef5edaf429eabe7c7caefa7d39d69eeeefde5a7ca1feaaa1a1feaab1e4fed7ffef5efffca9eaff7d7daeff7d39d6ffffeffe5ffca9ffbfb1e5fffbb1f403401c01c00142004041002800801400100,
  0xc0804013888008132820081300000000000000000000000000000000000000000000000000000001000000000002000002001000000010000000010002000000000210000000000100000000000e444482401202081cfcec005045010a04444400c212020000a9a9808010445e9e7464ded2de8b283cfeef2878df8bde1e7464d6dade8bf4a0ababf4a09bce5ebff46cfed3feab683cfeff2c78ffbbfe1f7ce4d6fbfeabf4a4ababf4e0bbee5ffffeefffd7feab787dffff3c7dffbbff5ffeefd7fffeabf5b4ffeff5f0bbee03601c01c00152004041002800801400100,
  0x100001000000000000000000000001000000004a169464525a16a18c3679eca85a30a94a169c46d25a148141eaa821b18aaca4feb7f46e5edbfea9ed3f7feded7b7ea9de1ffceef6fb7ea1f1febee1f1babea400301501500182004041002800801400100,
  0x100000000000000000000000000000041044024200000810014400100021021610440050000001001001810000205e97f4eefedbce292c9ebb6d68dafe29fe9e7ceed65adea1b18afea1b18aeee400300f00f001c2004041002800801400100,
  0xc0804013a88820138880081318100813000000000000000000140000000000000000000000000000000000000000000000000000000000000014000000000000000000000000000000000001000100000216004000480001021625240010000102160040084000010202000111010000421ec444dada9c092636b7e6005035214a1644c4dada1c891202a2a39581b5a0debefc6cdefafc69aebebfee6c783d69fe9e7cecfeda7ce9b2a2f2a3bda9bda8dfbffe6ddefbfc69febebfee6c787d69ff9f7ceffedb7ce9f6b6f2e3bfebfda8dffffe7fdefffe69febeffff7e7f7d69ffdf7efffedf7cebf6b6f6e7fffbffea04702102100222004041002800801400100,
  0x100000814000402120002081c010408480000001c00040212020008080001010100007e1676ee5e5276832c3c3d6ceafabda9563efe66565ad623e8a8b8a99383b4a07f97f6ee7ed2f6eb6c3d3d7ceefbffebd73ffee6d67afee3f9a8fce9f7e3b7e200401c01c00232004041002800801400100,
  0xc08040133828101312100213000000000000000000000000000000000000000000000000000000010000000000000000000000000010006000000021000000400010000000000021000000004e160ee4165216810c1e0c64029818a94a165e64525a568051aa50a3828102a0deb7fee4fed2fea9ac3eac6e7ef83ea9de1e5ee45e5a5ea1d1ead1abbac1bea0ffb7ffeffffbfee9ed7fbd7f7efd7eedde1f7ee4dedb7ef1f1fef5effff5bea403501701700282004041002800801400100,
  0xc0804013382810130000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000010000000000000000000000010001000014161204065002200014402c025000090004c00442c0000801000021000100207e165624565a5628081e502c2a587229d696da4cc6dac209bd82b1e1a289b2a87e9ef66c76faf62968be78eeaa59fa29d69efeecd6dad6a9bda2bde3f2a9f2e8febffe6efffff62d79bf7dffff79ff69dedffeefd7dbffa9bdb7bdeff6f9f2e802601d01d002a2004041002800801400100,
  0xc0804013302010131210021300000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000002000000040004000001000002000000000000000000000000002052064844505a50228016884c885aa1205016504e5a42402014810c81188120a0deb6deec5fda702bcc169c4e8c5afd23d6bedcee5b5a7ea1b6a1bea1bfa1b6a0fef7feee5fdbf4abed7ffd7fec7bfd7bf6bffceedfdb7ee3bea1bee1bfe5bea403601801800882004041002800801400100,
  0x100000000000000000000000000000000001e965e4452521083289638c408523901161654c65ad21a010ea144a1428108a05e97fe6dfefbf4ab7cbe7def7cda7dabd61f7ceffefbfea1fee1fea1dea5fee4003013013008c2004041002800801400100,
  0xc08040133020101300000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000d60ec44446424408801ea04c205a2108c60ec444564244089209902192219028de9ef6ec7ef2fc2be87fb87fac7ffd7fde9efce6f67a7ea9b2a9b3a9b2a9b2a8024015015008e2004041002800801400100,
  0xc0804013a88028132820081300000000000000000000000000000000000000000000000000000001000000000200000412400000000c00400810000000020004104200000000000100000000c68670cc1652fc0b0c9c7b648858302a46065aec96d2dc21a2ca30a19aa2b124f69ef4ec5ef2fe2bacbd7b6eacf97a2bf61e7eeedef2fca1aefaf1a1beaaf1a4fedffcef5ff3feaffdbd7f7fedfd7e7bf65ffeefdffbfeadfffef1e5bffaf5a403501a01a00902004041002800801400100,
  0xc0804013a88028132820081300000000000000000004000000000000000000000000000000000000000000000004100000400000001400000050000000041000004000000000100100000000521614445a524e820c3c814c68581880521e964e525244009a00b021008a21e05ebed44cfed2eeab2c3cebee6879feaad6befeeefe5a4c81dea8b0a1fc8aa1e45ebff46ffedbfeab7d7dffff6d7dfebbdebffeeffe5b7ea1feaeb1a1feeab1e403501d01d00942004041002800801400100,
  0xc080401338201813000000000000000000000000000001000000000000000000000000000000000010040040000000000000000000100100000000040050000011000001010000001a068444425200020a1c006422500923121e10c4025212011182a081012222005a9e96ccea52940b6a9cbc6c6a581d2b9e1ed4cec67a5a8191eaa481c1a2aaa45e9ffeecfef3f42b6a9dbc6e7ef9fd2bde1efceee6fa7ea1d1febee1f1aabea45e9ffeedfef7f6eb7ebdfdff7efdfd7bdf5ffceffffb7ea7f9ffbee5f1fbbea402601c01c00982004041002800801400100,
  0x100000000000000000000000000000000004004004042021000001418440250018004000004064210000100080101021080febefe6c5ed2b4abea3d7ceeae797dabfebe7ceed65afaa1b1aaeea1b1aafee4003011011009c2004041002800801400100,
  0x100000000101a1040025a400204040404005a20200002044000020400800a008111011000de1efe4efe5afe2bacbdbcec6e7a3e6bf61efce4f65afca1baeabeabf1e1f1a000301301300a02004041002800801400100,
  0x10000000000020000000000000000000000100000000400040000000000000001000100006696422656d25201001460442ada7a295e965c0c5cd25c08228220611581b1807e96f6ee7ed2f6ab691d796dbafbfeabfe9e7cecfeda7ca9f2b2f2e7bd89bde800401501500a22004041002800801400100,
  0xc0804013a8802813a8882013382810130000000000000000000000000000010000000000000000000100000100010000121e1644425a8601009c14cc885089001a1614c64a52040383809481808380807ebef66c5efaf6693cbf3ceeee78bf28fe1e7ce6fe7a7ce3b788b6a9d8a3bca27efff66d7ffbf66b7cffbdfeef7cffbdfe7f7ee7ff7b7ce3f7bcb7edf9f3fce204401901900ab2004041002800801400100,
  0xc080401324200413060402130000000000000000010000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000014040044440000882110004402504001108040c40408400130820001008a800054b6facc4e7af2a92b9436cc2a58f2a93c9e76ee4cdaf60138aada012eaad20055b7fecfff7bfea9ef9ff7ed7fdbf3adfcbe7eefdefaf621bebafe11febafe7403501701700102004081002800801400100,
  0xc0804013242004130604021300000000000000000100000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000122450cc00605400011c204420504201103c404404d04002120000a300000802963efeec44f27e8b039c3ecc22d87a8196be7644e4fa7e8b9200f8abae0078aafebffeed54f3fe8be7fdffefe7f97f8bdebff644fcfb7eabbe14febbfe50fefe03501901900112004081002800801400100,
  0x1000000000000000000000000000000000000000000000000000000000810000104004000000000000c00000048000000000001000010001026cccc024ad489a114124422582281508e664654d834a040020821460ab0a47036ecee56fafe89ebbf77cda6db7389dcbeee4e5eda76a1fe4a8ab17e0abab4f437feef5ffafe89efbf7fcdaefb7389ddbffe6fffff76a1fe5abab5ff0abab400501d01d00142004081002800801400100,
  0x10000000000000000000000000000000000000000000000000000000000100001000000000000000080004400001000000000010000000050be004c447010080314b04c22d00003408c644444fa16024000000bc4a0180256beeeccf472dc8b639df7ce26d1eb0bdebe76e4dcfa7e0bfee0a21bfea01a1e7fbffeccf5f3feab679dffef26ddffabfebf76e5dcfbfe4bfff0ba9bffe0ba1e00501c01c00152004081002800801400100,
  0x10001000042944ee452f07ca9469404cc06d814a942be464450fa540152aa12ab32013c00ffb7feecfefafea9e69fb6ee6ef83ea9dfbf7e44defa7e01faaafabbbe05be1400301901900282004081002800801400100,
  0xc080401324200413121002130604021300000000000000000000000000000000000000000000000000000001000100000000000800000000000000402040000000080000000000002000000100010000401ef64e5452f60b269c02cc26583601f4bc74eef4d85483b800b001aa8b968a543efece547afe8b6ebd3eece6d8b68bfcbef4eefcfaf6abfa00fa11beafbeaa55bfffef55fbfecbeffdffeffedbf7cbfdbff7effffbf6ebfb15fe51ffeffffe04501901900292004081002800801400100,
  0xc08040132420041300000000000000000000000000000000000000000000000000000000000100000400000000000000000400000000000000000000000000080000000100010000763674ac46784488221c724422d87289d4be568cc4d846882e023023d209d008763efeec767afea92a9f7acfa3f8f3a9debef6ccdefaf689be62be77fb89fa98024018018002a2004081002800801400100]

private theorem passed1_2 : rows1_2.all verify = true := by decide +kernel

private def rows1_3 : List ℕ := [
  0xc08040132420041300000000000000000000000000000000000000000000000000000001000100001484108c444240802294508c22504801148c700644c260228400080920231822dcb6fecedcf2fe8ba2bdf2ed2adb7b8bfcbe7e66fdfa7e23bec8beddfe23fa32023015015002b2004081002800801400100,
  0xc0804013000000000000000000000000000000000000000000000000000000010000000000000000000000000100000000000000000000000000100000000001000000001030ce2456585620111486641258a2a9141642640458d2a04c620aa14c0a02a4f4b6ee6efeda5ea9db3fb6ed9a7ba2a9fc1edeee7efaf6a1feea4ba1eeaa1ba4014016016001020040c1002800801400100,
  0xc08040130000000000000000000000000000000000000000000000000000000100000000000000000000000001000000000000000000000000000000000000010000000000000000000010000100000000100000000000000000000000000001040000001214424894b05600b11c004cb0f00201509046645050162846c000014ca00a047e9e46ecf4f2de28f3bc866cb0f88a297abec6e4fc525e2a4ec0aaab4ea00a2efe9f5eecf4f3fe2bf3bdde6fb3f98a6f7ebef7e4fc5adfab4fe0ebaf4fa0bbae01601d01d001120040c1002800801400100,
  0x100000000000000000000000001000000000000000000000000000000000000010000000014100020041000200114004410580001101012000010002000004a0104000020541458ecce5ade20abbe00449a7ac2217c1e5ee44e5896a00482eaa1048aeae4f4965eeeeefafe29bbbf867dbffbc2297cbefeeefe5ad6a11eaaeba14ebaebe400501a01a001420040c1002800801400100,
  0xc0804013000000000000000000000000000000000000000000000000000000010000000000000000000000000100000000000000000000000000000000000001000000001000000000000000011000001000000000000000000000000000000104000000963a4224445008000114826c90500a09141c524424f85a000e0040a1ae804044d6beda64e4d25eaa811c8aee9050caabfe1c52e464fa5e82ae2040a9aea048eefebefe6cf4d25fab933daeff9779eaabfe3ed6e47cfafeabbeb05bafeeb04bee016020020001520040c1002800801400100,
  0xc080401300000000000000000000000000000000000000000000000000000001000100001400142416183628401402641258022914941604169016284080068100010a28f6be7e6cf6fa7e29faffaaefd3798369fe9ed6ecfedad6a9cea2cfa32aa92be8013013013002a20040c1002800801400100,
  0xc0804013000000000000000000000000000000000000000000000000000000010001000000000000000000000000000000000000000000000000000000000001000100005c94d6a45c92d482d03c826cd87282217c3c5e247c325c226c204e2108830ac0fc96deeefcd2deaad27d826dfffbbbff7c3efee67c7affa26ea87fa98aa38fe2014015015002b20040c1002800801400100,
  0xc080401388800813060402130000000000005400000000000000000100000000000054000000000000000000821422440a5054a8001400440050a9a900960066005afc00828222220a0a01009e94e6647a5854a8c09430640c58a9a9949e64e6587afc00e2a23a2a8e8a0100de9ef6e67e7a54a9e6b77a6f9edba9a9de9ef6e67e7afc01f2a23e2ace8a0154fe9efee6fe7a54a9f7b77f6fdfdba9a9debef6ee7efafc01ffbeffeefffa015403502802800302004201002800801400100,
  0x88800813060402130000000000000000000000000000000100000000000000000000000000000000143c7e44f2f0de00283c0044a0f001013c14546ef0f2548a2a2aa2a200008b8a54bcff6efef2de8b7e3ff7e7fdf98b8bfc147feef6fade8bffaaffef54008bde02301401400312004201002800801400100,
  0x4000000400000000000000000000000040000004000000000000000000000000614306442508881001420651050490804163064405280891242202002068d98569e7c66fef298a92a3e3267dadaeda9de16766cf6fab889beeab0a00206cd98769efe6efef2dda92b3fb6e7dfdbeda9de367eeef6fafd89fffefaee2376cd9800401e01e00322004201002800801400100,
  0xc08040138880081300001000000000000000000000000000000010000000000000000000000000000434120048500208001400452070c180241410024058080280c0020200040712dcb492e6fc7a468ba2b73a6f7879cf8bf49cb2c67ef8ce03bce81a0a888c4712dcbcfee7fe7a768ba2b73e6ffcf9cf8bfc9cf6ef7efade23fefafaaa889c673202401e01e00332004201002800801400100,
  0xc0804013888008131000000000400000000000040010010010000000004000000000000000000110141032446670480a8a9f0044c4d04b0b1410106664724a0888c85a0aa0a04114b49cfeeefe724eabaebf3267d4d1ebab9cb4feee76faee0bbaeafeaaa4a04b1ef49cffeffe735eabaebf3367ddd9fbabdcb4ffef76fbfe0bbefeffeea5f04f1e02401d01d00352004201002800801400100,
  0x1000000000000000000000000000000000000000100000054141246e0500aa829141047505040a904161064f45a00013c82122001028600549efee6fe7adea92bb7b66ff8dbcea9fcbe7eeef6fade01beaafaaa01aace5400301601600382004201002800801400100,
  0xc0804013000000000000000001000000000000000000000000000000000000000100000000000000000000000100000000000001000000200000000000000020010000000c1e4666b050548841100066209282893016446440525e8828020220850200881c9e4666b8d076a9671c1867acda8aa9b816c46472dade88e8ca1220c5062298dc9efe6efef276a9f77f7fe7bddf8bb9fc36f6ef7efade89fbeeffeedd66239801501a01a003a2004201002800801400100,
  0x1000000001010004040000001140040001000010000000400400000000000000100000000b6be24f65a5e898915146690fbaa8944161e6670dadea1ee622222e1080c94f4bffe67fefa5e89eb3776efd8fbae89dc1efeef76fafea1fefebaaee14a0eb4004017017003c2004201002800801400100,
  0x100000000000000000000000000000000000000010000000e14b0444ad254800b34104f505048010414d64e60d0002a1c8292280182a600febcfe6efef3558b2bb7b66ff8dbcea9de15f7ee7efafcabbeaafaaa01aaee5400301601600782004201002800801400100,
  0x10000000000000000000000000000000000000000000000000100000000000001000000000000000000000000010000002018304402505c800118004480100889041c4446c0389800a002022081200080769c3864de525c8a471c304788d28aa95e1c4666d47afc00a2ca32a0c526009076bcfee6fe7adc8be77f7ee7bddf8ab9de9c7eeef6fafc23fbeafeaacd26229800501c01c007a2004201002800801400100,
  0x100000000000000000000000000000000000000010000004214344ef85014a00114344410f3888960143044d85a5c0262c8220201000c945e9dfeeefe72f4abeb3776ef98fbae89feb576effefadc0bfeeabaaee14a0eb4003014014007c2004201002800801400100,
  0xe0c0a08060402017c0a06013e0806013e0a04013c0804013e0c020136040201384800413424002131000100010041000100010000004000010001000100410001000100000040000d20e784832ae9c88f02e5a4840aeee8878a4d2c0dc0472005aa6f0c0ae260000feae7e4833aebe89f4aede79d8affe99feaef6c0feaefb015eaefcd3beaf103209301801800801004400202200001100800,
  0xe0c0a08060402017c0a06013e0a04013c0804013e0c02013a08020236040201384800433000000000000000000000000000000000000000000040000000000000004000040264088102610885204528822042288402640881026108870047088000400887626fec8ba263688de0456c86204ee887626fec8fe267288fc0474c8040588887e26fec8ba77be88de145ec8ea44ee98f626fec8fe767288fc14f4c80445889808401c01c00801004400202200001110800,
  0x9490848014100417e0c0a08060402017c08040139080101384800413141004131614021376ae76c8be22be8874ae56c8ee88ee8876ae76c8faaafa0056ae74c80004004007100d00d00801004400202200001200800,
  0x9490848014100417e0c0a08060402017c0a06013e0806013e0a04013c0804013e0c02013a08020136040201390841413948014139484101390801013181008139490041384800413141004130504011332ae32c854265440102210000000000032ae32c854265440102210000000000032ae76c8762e7648b8ae9ac8ee04ee4076ae32c876a676c09aaeb8c8cc04cc4032aefec87e2e7e49b8ae9ac9fe27fe50feae32c8f6a6f6c19aaeb8c9cc04cc4032aefec97e3e7e49fabebec9fea7fe59feae32c9f6b6f6c1bebefac9cd1dcdf277feffef7ffe7fefffbeffebfebffed9fffe77eff7fef7efffbeffebcd9dcdfa12501d01d00801004400202220001200800,
  0xe0c0a08060402017c0a06013e0a04013c0804023e0c02013a0802013604020139080102318100813424002130000000000000000000000001000100000000000000000400000000000000040148832402020204000aa04401080104032881440020a024004aa00401000104014aa36407020704804aa26405081504036aa1440020a024026aa0440100010c01cae7e407e207e48c4aea6405c815c487eae1c40a20aa2c0a6aec440900090c03eaefec87e227e48c4aeaec8de8bde48feae3ec8faaafac1aeaec4c8f020f0d07eaefec97fae7f4bf6bffed8debfde79feae7ec9fabafae5febff6d8f1abf1d60a602602600801004400202240001200800,
  0xe0c0a08060402017c0a06013e0806013d6944213e0a04013c0804013e0c02013a080201360402013d6c016139480141342400213161402130000000000000000000200000000100000000000000000001020000000000000b22e364832267a40302e00c00404524072a63ac0b62632405aa684480804b040f2aefec8be2e7e48f8afaec9ee94de58feae3ec8f6a6fac05eaec4c90c1cf0c0f2aefec9be7e7e49fbafbfebffb6fe79feae3ec9f6b6fac57eafd5eb1d7ef3d60d401c01c00801004400202340001200800,
  0xe0c0a08060402017c08040239480143300040440040000887026044004885288400400400088400012260040000030003e26b6c83e22b688f0260c4084985a887aaef2407aaaf20096ae48c8c0103c003eaef6d87e23b688f4ae4cc9c4985e897eaef2d87aabf60096bf48c9c0103c1003301801800801004400202360001200800,
  0x9490848014100417e0c0a08060402017c0a06013e0806013e0a04013c0804013e0c02013a08020136040201390841413948014139484101390801013181008139490041384800413141004131614021305040113000000000000000000000000880088000000000000000000000000000000000054aa548866266640328c32c88800880054aa548866266640328c32c800000000f4ae5ec87e2e7e4832aefec8ee88ee885eaef4c8f6a6f6c0feae32c800000000f4ae5ec87e2e7e4832aefec8ee88ee895eaef4c8f6a6f6c0feae32c801400126f4ae5ec87e2e7e4832aefec8feaefec95eaef4c8f6a6f6c0feae32c801510136f4be5ec97e2f7e4932aefed9febffed95ebef4c9f6a7f6c1feae32d967d967be13603503500801004600202400001200800,
  0x9490848014100417e0c0a08060402017c0a06013e0806013c5844113e0a04013c0804013e0c02013a080201360402013908414139480141394841013908010131810081394900413848004131410041316140213100010000004004010261040002200001000100000040040102610400022000076ae76c85404544010ae10c82222220076ae76c85404544010ae10c82222220076ae76c8de84de4810ae10c86622660076ae76c8fc0cfcc010ae10c822222200feaefec9dea6de4998aefec9fe26fec9feaefec9fc2efcc1feae98c9baaeba40feaefec9dea6de4b98aefec9ff77ffcdfeaefec9fc2efce1feae98c9baaeba5013502202200801004610202400001200800,
  0xe0c0a08060402017c08040139080101318100813800a8208500e5040c02ca44830213008820a8008060606c0a42cc04800a00000f4aef6c8568f5640c2aea6c836213688f6aef4c8f606f6c0a6aec2c8f0a0f00004201501500801004640202400001200800,
  0xe0c0a08060402017c0804013a0802013604020132820081318100813141004238280021316140213414001130504011356a636c87686768066aa32c832223a0056ac64c854045c4000ae08c800000000feaef6c8f6a6f6c0feae32c8faaafa005eaef4c8fc0cfcc0aeaec8c8000008000b201601600001004800202400001200800,
  0xe0c0a08060402017c0804013a0802013604020132820081314100413828002130000000000000000000000001002000000000000000000000024000000000000fc2e5648762e4440102610401222100074ae54001004904000a6004000008000feae5e487e2e7e4856a692487222b280f4ae5ec8de84904004aea0c82288a288feae7ec97e2e7e4877eebec8fa22fac9f4ae5ec8de84de4b8caefac9babfffdc07401f01f00011004800202400001200800,
  0xe0c0a08060402017c0a06013e0806013e0a04013c0804023e0c02013a080201360402013181008131410042300000000000000000000000000200000000000000000004000000000000000000020084080a080c010040040002000000022100000000040082000400000000020a048c090a690c0322c1248382a1200142a5448180c5440082806482000460036a05ec8b0a6d6c03aac32483a2a32005c2a54c85c0c544088ae86c86600660076ae7ec8b6a6d6c03aae32c83aaa32005cae54c85c0c54c0c8aeaec866116610f6aefec8f6a6f6c0baae76c8befe3e007caed6c85e0edef0d8afbfc866316650feaefec9f6a6f6c0baae76ccbefffef97caed6cafeffdef9feafffc9663767500a702f02f00031004800202400001200800,
  0xe0c0a08060402017c0804013a08020136040201314100433dea6b0c076a67ec076ae3ac872ea7a0056ae7cc8740c7ce027ae48c888008800feaef6c976a67ec076ae3ac8f2ea7b0256ae7cc8740cfde42fae48ce88008800052017017000b1004800202400001200800,
  0x181008132120011342203620c2881e8812084e0832a0c6a00680d2800e287228fca800aa55000102f6fd7e75cafdbe897efdde5db2fdeea1defdf6d52efdfa29fcfdfcfffdfd010202201301300800604400402200001100800,
  0xe0c0a08060402017c0a06013e0806013e0a04013c080401363422113e0c02013a0802013604020136360031342400213212001130302011300020040000a000000080040400040000000004040004000000000400000000040064e4000ba0e00400c4e4040b04e004ea040404e1040004ea040400e100000f2b67e500bbfbea0f8bcde50f0b4eea0debef2f0eebefb057ebef8f0bebe0004f6be7f510fbfbfe1fcbedf51f5bfefe1dfbef6f8efbeff457fbefcf2bfbe054efebe7ff14fbffff1febedff1ffbfeff1dfbefef8efbefff57fbefef2ffbe4ffe0d501b01b00801004400402200001100800,
  0xe0c0a08060402017c0a06013e0806013c0804013e0c02013a080201342400213000000000000000000000000000000000000000000040000000000000004000000000000001000000000000001100000000400000014000000040000001401004a164a800a1aaea04a1c4a20ab100e00c21662200e1e0a00681cc880041401a05a365ae00a1baea05a9c5ae0ebb04ea0d29672e04ebe4aa4783cd8e0041401a47e36def1ea1fffa1de9c7ef1fbb4efa1f696f6f1efbe5aa4fc3cfcf15515e1a407502002000801004400402200001110800,
  0xe0c0a08060402017c0a06013e0806013e0a04013c0804013e0c02013d6c0161321200113000000000000000000000000000000000002000000020000000000000000000000000000000000000000004000000000000200400002000000000000000000004c369e000c1ace409c3c4cc0cd100c80861654c0ca3a08805c1e8c000032c1406e36fed10e3afee0fcbe4ed0fdb22ee0c6b676f0eabb3ac07e3eecf23232c1c27e3effd1ce7efee1fcbe5ed1fdbeeee1d7bef6f1eebf7ec1fe3efcf2767ec5c208501f01f00801004400402200001120800,
  0xe0c0a08060402017c0a06013e0806013e0a04013c080401363422113e0c02013a080201360402013d6c01613636003134240021321200113030201130030020000000e000090080000a00440029200000eae00400838000004040000763ede200a0eee11dc9e7e80e0ae0ef0de927680eeae0af07e38dc200e04e010763edef0ba0eeff1dc9e7ef0e0afbef0fe92f6f0ffae0af0fe38fcf00e04f0f076bedef1fafeeff1dcbe7ef1e1bffef1febef6f9ffbe4af5febefcf34efef1fe7fffdffdffffeff1dfff7ff7effffffbfffeffffffff4ffffffeffff4ffefffe0e501d01d00801004400402200001140800,
  0xe0c0a08060402017c0a06013e0806013e0a04013c0804013e0c02013a0802013604020134240021300000000000000400000000000000000000000000004000000000000000400401a021a000aaa4a501a081a004ba00a1012a612004a0e0a1018ac180000044150fab67e500aaeeef0fabcde50eba4aeb1d6b6f2f0eeaeaa147cbcf8f0a4a44154febe7f551eefeef1febedf55efafbff1dfbefef1feafae557fbefef1afee5f5409401a01a00801004400402200001150800,
  0xe0c0a08060402017c0a06013e0806013e0a04013c080401300820000000200000080000001000000000200000082000000020000008201006ea24e100e8a0e30cc886e304da0ce104682c630eaaa4a104eaa4c1002822130feb65e707e9eeeb1dc9dfe71edb4feb1f696f6f1fabeca317ebefcf2c297713205301401400801004400402200001160800,
  0xe0c0a08060402017c0a06013e0806013e0a04013c0804023e0c02013a080201360402013d6c0161390801023181008234240022303020123000000000a000a00000000000000000000000000000000000000000000000000508206901e0a1ea050280c30e4a0e40006825090e0aae0000c2850300001000456aa5eb01e0a1ea15caa5eb0eea0eea05eaa56b0faaafa005eaa5cb00041000456be5ef01e0e1ea15cbe5ef0eea0eee05ebe56f0fabafa005ebe5cf0044b0404f6bedef0be0ebea1fcbe7ef0eea0eee1debef6f0fabafa017ebefcf0055b054ef6bedef1fefefef1fcbe7ef1eff5efe5debef6f1fafffa4f7ebefcf155fb55fe0d602802800801004400402200001200800,
  0xe0c0a08060402017c0a06013e0806013e0a04013c0804013e0c02013a0802013604020139080101318100813000000000400040000000000000000000000000000000000000000000000000000000a000400044000a00000002100000a0000000080004000a00000000000001ab44e4056025640c0b43e40082d08604eb41a40528252c83eb4c040080c08421abe5e405e0a5e40d0b43ee06aaf6a605ebe1a40d2a6d2c83eb4d0e0490c49423abedef07e0e7e45f0bebef0eeafee60debe3af0f2a6f2c9bebef0f0cd0ccd423abedef17ebe7e67f0bebef1eeafee69debe3af1f6b6f6cbbebef0f1cdadcdca7ebedefb7fbf7f67febefef1efbfef69debe7efbf7b7f7cffebefef1cdbdcdca0a702d02d00801004400402220001200800,
  0xe0c0a08060402017c0a06013e0806013e0a04013c0804013e0c02013a08020136040201390801013181008134240021303020113000002000000000000000800000000000200000000000000080000000000000000a246404030400000180c004490440046a20040000a00400c1800000000004006baee406a306a400cba0e00c490c440eeba0640400a40400eba0c004000404006beee406a306a41ecbeae50ce91ce40eebe0640ea9aea54aebeec50e131e15e06beeef07a347a51fcbebef0de91de50eebe06f0fa9afaf4bebefcf0f131f1fe0ebeeef07f3e7f5bfebefef0de9bde55eebe0ef0febbfef5febefef0f1b1f1fe4ebffff77fbe7f7bfebffffddfbfdfd5ffbf4ef7febffeffffbffefdf5bbf5fe0c702702700801004400402240001200800,
  0xc0a06013e0806013e0a04013c0804013e0c02013a080201360402013d6c01613908010131810081300000000000000004000400000040000000000000000000040004000000000004a04ca200632060060144ac04c8c4c10ca044a20428442104a1460c008340800cabeeeb02e322e80e0b46ef0de9dde10eebecab0d694d6396eb4e0f028342802cabeeef0beb6be81f0be7ef0de9dde51eebecaf0f6b6f6797ebef0f03d3d3d02eebeeffbfefffedff4befff1df9fdfdbefbeeefbffb6ff7fffbef4f17f7d7f7a0a502202200801004400402260001200800,
  0xe0c0a08060402017c0a06013e0806013e0a04013c0804013e0c02013a080201360402013d6c0161300000000000000000000000000000400000200000000000004080000000000000010004000100040001000000000044000120000000000400418004000100040c296ce502e3a2e40ad982e40ce90ee40ee3a2a40ca9aa2482e3ac0502030cd42c296de702e3a3e60bd9c2ec0de90ee60ee3e2ac0da9ab2c83e3ed0702030cdc2c6bedef0be7a7e61fdbebee0de90ee65eebf3ae0fa9af6c97ebef0f03070cdc2cfbfdef5feff7e6dffbffef5debfef67eebf7ef5febfffcf7fbff4f574ffcfce09602602600801004400402320001200800,
  0xe0c0a08060402017c0a06013e0806013e0a04013c0804023e0c02013a080201360402013000400000000000000000000000000000000000000000000000000000000000000040400040a0000040004000400000000080000000a000000020000000004002226ce100e0a0e104d280410c4a0ce10ce8a401020aa42180e8a201040002d1222a6ce104e0a0e104da84410c4a0ce10ceaa401060aa42180eaa601040002d1222a6ce105e0a0e904dac5410c4a0ce90ceae401070aa42380eae701040002d3232b6eef07e0abe91fdbc7ef0eea0de90debecaf0faaaf238bebef0f0c0003d3276feeef17efefed1fdfe7ef1eefeded1defecef1fefef679fefef4f1c4fe7d7208702502500801004400402360001200800,
  0xe0c0a08060402017c0804013b8a01813908010132820081318100813414001130302011300aa7e00ce84ce50003a1690cea0ce807eaa000060386070163a009000000000ccbe7ec0ce9cce50f0bebef0eea0eea07ebeccc07c3c7cf0bebef0f04040409008201801800801004000402400001200800,
  0xe0c0a08060402017c0a06013e0806013e0a04013c0804013b8902813e0c02013a080201360402013b8a01813908010132820081318100813000000000020000000000000000000000000000000800000000000000000000070b246206a326a0058980a504c084c0046b27020409440400a985850088a0800f6b6d6f07e367e515abe2e70ee0beea0d6b6f6f0f696f6f02ebe5a702aaa2a04f6bedef07e367e5d5bbebef1ee0feeeddebef6f0f6b6f6fabebe5bf1aabbaa04f6bedff57efe7edf5fbefefdffffffeddfbef6f5febffefffebe5ffdefffef4c0d501c01c00801004010402400001200800,
  0xe0c0a08060402017c0a06013e0806013e0a04013c0804013e0c02013a08020136040201390801013414001130302011300000000000000000000000000a000000000000000000000000000000000000042ac4600001400400a1c4e400ab10a0046ac4200400c40704e1c0a4040004000c2bccee06e3c6e510abceed01eb11e01cebcc2e0720c7270eebc0ad0f201f204f6bedef07ebc7e5d0abeeef0bebdbee1debef6f0f6bcf6f2eebe0af0fa01fa0cf6bfdef17eff7e7d4fbffff1febdfeefdebff6f1febffefbffbf4ff1fe4dfe4e0b501e01e00801004080402400001200800,
  0xe0c0a08060402017c0a06013e0806013e0a04013c0804013e0c02013a080201360402013908010130000000000000000000000000000000000000000000000000000000000000004000008000000000000020400040204000800000000000008040200000002000448a24e005ea05e50a0b244700e0a0e004ea248000c120c0844b2a07050a250046cb26e705eb45e50a0b6cef0be0bbe206eb26c70cc16ccc8ceb6a0f050a25004fcbe7ef0deb6de50a0beeef0be1bbea07ebefcf0fc96fcf9eebea0f050eb5004febe7ef1deb6ded3efbeeff1fe9ffea17ebefef1febefef9efbeeff156ff564c09602702700801004090402400001200800,
  0xe0c0a08060402017c0a06013e0806013c0804013e0c02013a080201360402013282008134140011303020113002000000000080000100000000000000000000000000000000000000000000060300c4062020c0002ba0c0008020c0006824000808000000a0060404082000072324c5076364e400abe2c604e0a6c008e9edce0d6964cd24eaef170eaaa010476be7ef07eb6de500abebef0fe0eeea1debefcf0f696fcf2eebef1f1faaa010cf6befff17ebedf5f4fbffff1ff5fefeddebefefdf6befcfbeebef5f1fabe0d4e0a501f01f00801004100402400001200800,
  0xe0c0a08060402017c0a06013e0806013e0a04013c0804013e0c02013a0802013282008130000000000000000000000000000000000000000000000000000000000000004008402000c0c024000100a000aa006000a0a0000080840080404420040000204ccae4200ce1c4a5020beaa502ea046805e3e6040683c50586eb442405000a204dcbe5ee0de9c5e50a0bebef0aee0eea17ebef6f07c3cf6f8eebe5af05000aa04febedef1debe7e51a4befff1befceee37ebef6f3febef6f9efbf5bf057bfabc608502102100801004110402400001200800,
  0xe0c0a08060402017c0a06013c0804013e0c02013a0802013908010131810081341400113030201130000020000000000000000000000000002000000000000000000000000000000c23046005c105c000a3c4e00eea0ee004630c200700870704e3c0a0000000000d2becea0dc9cdc500a3eee70eea0ee00cebed2a0783c7870ee3e0a7000010006f6bedef0de9cde500abeeef0eea0eec0debef6f0fc3cfc70eebe0af00145010ef6bedef1debede5d4ebffef1eeb5eee5debef6f1fcbcfcf3febf4ef1477f47fe09502302300801004200402400001200800,
  0xe0c0a08060402017c0a06013e0806013e0a04013c0804013e0c02013a0802013604020139080101318100813000008000200020000000000000000000800000000000000000000000000000048924c1062306250a09044504e0b4e004c924810c012c0804490a0500a820a007cba7e507e327e50a0b6eed04e0f4e007eba7c50c692c6d0eeb6a0d00a8a0a04fcbe7ef07e367e52a0beeef0ee1feee07ebefcf0f696f6f8eebea0f0aaeaaa04fcbe7ef97ebe7e53ecfeeff5fedffee57ebefcf9f6b6f6f9effeecf5affbaf5c0a502902900801004210402400001200800,
  0xe0c0a08060402017c0a06013c0804013e0c02013a0802013908010131810081341400113030201130000020000000040000002000000000002000000000c0000020000000080000042ae06404c084c4002980e400600068006ae4240088c08400e98024000a0000046be0ee07c387c50cabe0ed08e008ea00ebe46e04c9c4cc00ebecad0f0a0f000f6be7ef07e3e7e51fabe3ef0be81bee17ebef6f0fc9cfcfb3ebefaf0f0b1f004febe7ef37ebe7e7dfebffef1fff5ffff7ebefef3febdfefffebffef1f1bdf14e09502302300801004240402400001200800,
  0xe0c0a08060402017c0a06013e0806013e0a04013c0804013e0c02013a080201360402013908010131810081300800c000604060000200400082a08000c8000000020004004200000000200004ca05c608686864050b2be600aaa0a205ca04c60e222e240beb250605a0a5a04fcbedee0ce96ce5050bebef03eab3ea0debefce0f636f6e8bebe50f05a0a5a04febefef1debfded754befff1beffbeabfebefef1f6f6f6fbffbe54f15fba5f640a401d01d00801004250402400001200800,
  0xe0c0a08060402017c0a06013e0806013e0a04013c0804013e0c02013a080201341400113030201130000000000000000000000000800000000004000000000000000000000000000000ccc002c22ca0060304e000c0ac4000c1270700486c0400ca00af0088a000058bcce407e36de4071b6ce400e0aee000ebaf0701696c0d00cb60af068aa0104fcbedef07eb6de50f1beeef07e4eeea17ebef6f0f696fcf23ebe4ef1faaa010cfebfdff17ebedfd7f5bfeff1ff7fefed7ebef6f1febffef3bfbe4ff9ffbe454e09502002000801004300402400001200800,
  0xe0c0a08060402017c0a06013c0804013a0802013000000000000000000000000000000000000000000080000020000000000000014a24a401e1c0a50520a664002a04e8056ae0080103860401e9e200050002b0476b66e70de9c6e505bbeee408ea06ea05ebecce0583c66f89ebea0905000ab04f6be7ef1de9e7e515bbeeff1bef4eee3debefef1febef6f9febea0f150bdaf4604401d01d00801004310402400001200800,
  0xe0c0a08060402017c0a06013c0804013a080201396801613282008131810082341400113030201230200080002000000000008000000020000000000000000000000000000000000f2a2cc8072124a4002b08ec09e0a0e802c2cc000682c48400eb4c00000000000f2b2ccc07e364e500abeced0be0a8e807cacc0807c2c6c500ebee09000000000f6beccc07e367e500abeeef0be0abea17ebefcf0fc3c7cf09ebef0f000410004f6bedef17e767e550affeef1be0ebeb1febefef1fcfcfcf1fefef0f1bf7fdfee09502602600801004800402400001200800,
  0xe0c0a08060402017c0a06013e0806013e0a04013c0804013e0c02013a080201396801613282008131810081300000000000000000000000000000000000000000800000000000000000000000282600086064240200c42500c800400580842408a084a4020004210008000005eae76608696c6d8aabe4a703eaa2e015cbc7670de9cda50a4be5a702aa12a24debef6f0f6b6f6faeabe4e71befe3e01fcbe7ef0de9cde50b4be7f70aba1aa64debefef3f6bef6ffefbf5ef5bfffff4ffcbe7ef9debede59fdbefff1affdebec0a502202200811004800402400001200800,
  0xe0c0a08060402017c0a06013e0806013c3824113e0a04013c0804013e0c02013a080201360402013282008131810081341400113000000000000000008000000000000000000000000000000000000000000000044260000428040000e0a0200028a080002800c0000300c0040800c40400040004ebe527046b674504ebe02704a8a7a044ebe7c704cbc7c7040bc0c704c814c00eebe5270e6b6f6d8cebe2a70da8afa25febe7cf0fcbcfc72f2bcbff0cd81cd82febedff0f6b6f6dbcebe6ffbfabafb6fffbe7cf1fcbcfc72ffbebff0cf8fcd82febedff7f6b6f7dfdfbf6ffffbbfffefffbf7ef3fcbffd7fffbffff1cfbfcfce0c602102100821004800402400001200800,
  0xe0c0a08060402017c0a06013e0806013e0a04013c0804013a0802013282008131810081300000000000000000200000000000000000000000000000000000000000000000210020008120200422200004020000448008000440c0280003002000020000056b692805e161a504eba88c0682aca844cbcca804e1cced050b407b064206208d6befef05e1e7e706ebe88f0ea2aea856cbefef0ce1cded0f8beb7f067316628debefef17f3f7ef96ebfcef3fbfffaef7cbefef1debededdfcbefff16735676c08501d01d00831004800402400001200800,
  0xe0c0a08060402017c0a06013e0806013e0a04013c0804013e0c02013a0802013604020139680161300000000000000000000000000000000020008000000000000000000000000000000020040000000008200004280080002000800400004000080000040800000c480020048800a100e8a02304aa24a004a8c0800441c3c004284204040a14404e6b28e704a943ed84ebe2af04aaa7a006a8edc007c9c7c105b86a07044a14424e6bede707e967ed84ebeaaf07aaafa006ebedc707c9c7c505bbea4f044a144a4f6bedef07e967efa4ebeaef0faaafa017ebefcf07c9efc507bbeb5f044a144a4febedef17e9e7eff5ebfeff3fffeff6bfebefcf1fcbeffd3ffbeb7f145ff75ee09702f02f00891004800402400001200800]

private theorem passed1_3 : rows1_3.all verify = true := by decide +kernel

private def rows1_4 : List ℕ := [
  0xe0c0a08060402017c0a06013e0806013e0a04013c0804013e0c02013a0802013604020130000000000000000000002000000000000000000000000000000000000000000000000000002000000000200000004040000000000000000000000000001000002000400820200400032420006000404000048008008080001000000002108088632464082166640083e4a5086280e04ce304c408818685007ba504088210828d6b25640e616e64008be6af096280e05deba4c40e81cecd007be70c088210828febed6f0f616f67088be6ef0be2abe85febe7cf0fc1cfcd0b7bef0f088318868febedef1f636fe77cbbe6ef1bebfffcdfebe7cf1fe3efcdbf7bffcf18bb7cd6c087024024008b1004800402400001200800,
  0xa4a0848024200417f8a05813c7844313c0804013a0842413a4802413a4842013a080201328200813a4a0041384800413242004130504011300000000000000010010004400100000000000000000000100100044001000000032444400324401449800444498000100324444003244014498004444980000ccba6e44eeba6e01e6baee446ebaee01eebae644ccbae6016ebacc44e6bacc00ccba7e66eeba7e01f6beeecd7efaee11eebaf666ccbaf6017ebecccdf6facc10ccbf7f76effb7f6ff7beefcd7ffaefbbefbff776ccfbf7e77fbecccdf7facc98ddbf7ffffffb7ffff7beffff7ffaffbbffbff7ffddfbf7ff7fbeddfff7faddba0d601e01e00802004401002020001100800,
  0xf8a05813c7854213c0804013a080201328200813424002130302011300000000000000000000000000000001000000000000000100000000000000000004046a04100400000404c0041004010404006a00100001040400c000100000f0ae7e6adeba7e01faaedec07ebade01deaefa6af0bafa017eaef0c0fabaf000f0bf7e6fdffa7e65fabedfc57efadfc5dfbffa6ff0fafa0f7ebef0c5fafaf004f1bf7e6fdffb7ef5fabfdfc57efadff5dfbffa6ff1fbfa4f7ebff1c5fafaf14e07501e01e00802004401002040001100800,
  0xc7844313c0804013a080201305040113000000000000000100000044000000000000000000000001000000440000000030bebe67defabe81fabededdbefade11debefa6730fafa09bebe30ddfafa303204200f00f008020044010020a0001100800,
  0xc7854213c0804013a0802013424002130302011300000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000043a1c6ae63a1c015490e6c11c90e601e63a546a043a54001c9004c1549004000cbfbe6aeefabe81f6beeec1befaee21eebff66a0cfaf640bebe0cc1f6fa0c4a054017017008020044010020c0001100800,
  0xa4a0848024200417c7844313c0804013a0842413a4802413a4842013a080201328200813a4a00413848004132420041305040113000000000000000100000044000000000000000000000001000000440000000000aa444444aa4401ea000044ae00000144aa444400aa4401ae000044ea00000030be6e66defa6e81fabeefcdbefaef01debee66630fae609bebecdccfafacd2230be7f6edefa7fc5fabeefefbefaef01debef7e630faf74dbebecdccfafacd2231be7f7fdffa7fe7fbbeffefbffaff99dfbef7f731faf76fbfbeddccfbfaddba0c501d01d00802004401002120001100800,
  0xc7854213c0804013a080201342400213030201130000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000400106004101000040010c0040010010400000a0410000004000000040000000cb67e60eeb27e01e60cd4c1ae18d401eeb67a4b0cb27a01ae0cd041e618d0000cbe7e6eeefa7e01f6aedec5befade01eebefa6b0cfafa01beaef0c1f6faf0000cbf7e7feefa7ec1f6bfdfdfbefadf61eebffaeb0cfafa51bebff0e1f6faf05a05702402400802004401002140001100800,
  0xc7844313c080401384800413050401130000000000000000000000000000000100000000000000010000000000000000200404aa4422400100048e00405844018e0400aa440040010404200040d0440030bebeabeefb7e01fabede017e7aee01debefaabccd8f601bebe3001f6f2cc0004301101100802004401002220001100800,
  0xc7854213c0804013a480241342400213030201130000000000000000000000000000000100000000000000000000000000000000001000000000000000000000000000010010000000000000000000000000000008b2a2a64a5a4001e218480c40504a0148b2e2a66020c000a218080cc08060000cb2bea65ffa5401f618ee0c54f05f01eeb2f6a6712bd000be180c0cd08a71000cbebee7dffa7f85f6beee4d7ffadf25eebef6e7f1fbfa05bebe0c4dfafbf10e05501d01d00802004401002240001100800,
  0xc6854313c0804013a4802413c6c00613070601130000000000000000000000000000000100000000000000000000000000000000c03e6e6a149a14006a84c4c0148a1401c43e6a6a142014016e84c0c014301400c0be7e6bdffabe45fabeeec1befbdf25eebefa6b3dfbf60d7ebec0c1f6fa3dc605301301300802004401002260001100800,
  0xa4a0848024200417c7844313c0804013a0842413a080201328200813a4a0041384800413060402134400000044000001000000000000000044000000440000010000000000000000dc366e66dc726e0150becc2214facc01dc36e666dc72e60114be882250fa8844fcbe7e6edefa7e8150beefefbefaef01debef6e6fcfaf609bebeaaab50faaa44fdbf7f7fdffb7fe755bfeffffffbefdddfbff7f7fdfbf76fffbfabbb55fbabdc09401601600802004011002400001100800,
  0xc0804013a080201300000000000000000000000000000001000000000000000000000000000000000000006000000000000000a0000000010000000c000000000000000000000000f63e7e6cdef27e010a3ebea1eef2be01de3efc6df6f2fc00ee3ef0a10af2f00002300f00f00802004041002400001100800,
  0xa4a0848024200417c7844313c0804023a0842413a4802413a4842013a0802013b8a0181328200813a4a004138480041324200413060402130010000000100001000000000000000000100000001000010000000000000000449844004498440100144422445044014498440044984401441400220050000066ba666666ba6601889ccc22ccd8cc0166ba666666ba6601cc9c882288d88800f6be7e667efa7e01889cccaaccd8cc457ebef666f6faf601cc9c88aa88d88800f6be7e667efa7e4daabfefabeffbef557ebef666f6faf6c5efbfaaabaafbaa10f7be7f767ffa7f6fabbfefbbeffbefdd7fbef776f7faf7e7efbfabbbabfbabdcf7be7f767ffa7fefefbfefffeffbefdd7fbef776f7faf7efefbfefffeffbefdc0d702a02a00802004111002400001100800,
  0xc7864113c0804013a0802013b8a018132820081341400113030201130000004400000000000000000000000100000044000000010000000000000000441a4e6c4e924e40c01e06a006d206014e1a446c44924405061ec0a0c0d2c000fc1e7e6c7ed27e41f01ebea1bed2be017e1efc6cfcd2fc05be1ef0a1f0d2f000fcbe7e6d7efa7e41f0bfbfe5bffbbfc17ebefc6dfcfafc0dbfbff0e5f0fbf004fcbe7fef7ffa7ff7f1bfbfffbffbbff77fbefceffcfafc4fbfbff1fff1fbf14e07501e01e00802004141002400001100800,
  0xa4a0848024200427c5844123c0804033a0842423a4802413a4842023a0802033c5c00523848004130605031307050213414001230706011303020113448844cc448844000000000000000000448844cc44884400000000000000000044ae44cc44ea4401408c040004c8040044ae44cc44ea4401048c400040c84010e6be6ecd6efa6e01ea9cae00aed8ae016ebee6cde6fae601ae9cea00ead8ea10f6be7ecd7efa7e01fabebe00befabe017ebef6cdf6faf601bebefa00fafafa32f6be7eff7efa7e01fabebe11befabe117ebef6fff6faf601bebefa11fafafafef7be7fff7ffa7fedffbfffddfffbff337fbef7fff7faf7cfffbfffddfffbfffe0e602902900802004181002400001100800,
  0xa4a0848024200417c7844313c0804013a0802013848004130604021300000000000000010000002200000000000000000000000100000022000000000000000000000001000000220000000000000000000000010000002200000044ec00ce44ce00ce014022ae22ae22ae00ce00ec44ec00ec01ae22402240224044fcaede66deeade8150bebeaabefabe00deaefc66fceafc09bebe50aa50fa5044fcbede67defadec550bfbeabbefbbe01debefc67fcfafc4dbebf50ab50fb5044fdbedf67dffadfe751bfbfefbffbbf99dfbefd67fdfafd6fbfbf51ef51fb51dc06602202200802004191002400001100800,
  0xc7864113c0804013a080201303020113000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000004430006c00900000001c00a0007000010030446c44904400001c00a000700000f6b8de6cdeb2de810a3eeea1eef8ee41deb8f66cf6b2f600ee3e0aa10af80a0c044011011008020041c1002400001100800,
  0xc5844113c0804013c5c00513848004130604021341400113000000000000000000000000000000010000000000000000000000000000000000000000000000000010000000000001000000000000000000000000000000000420004000000401001100000000040104020040000004010400400040000000ec3448664850ce01003704aa0450cc01ce16c066c050ec01cc0440aa40500000fcbc7e667efade0100bfbeaabed8cd11de9ef666f6fafc01cdaefaaafad80000fcbc7e667efade2101bfbeaabefaef11de9ef666f6fafc03efbefaaafafa01dcfdbe7f677ffbdf2105bfffeffffbff15dfbef767f7fbfd03ffbffbeffbfb05fe06702702700802004201002400001100800,
  0xc7844313c080402384800423060402230000000000000000000000000000000100000000000000000000000000000000048200cc000004012200000000002601042800cc00000401260450005000220066b256cc56626601aa989c009ceaee01663a74cc74626601ee8c500050eaaa00f6bedecddefa7e89aabebe05befbee517ebefccdfcfaf689eeae500550fbaa5004401901900802004211002400001100800,
  0xc7864113c0804013a480241341400113030201130000000000000000000000000000000100000000000000000000000000000000f08cccc6cc38700170006e0a6e70340170b2e4c6e438f00034be080a08707000fcbfdec7defa7ec1f1bfee4feefabf417ebef6c7f6fafc43bfbe0a4f0afaf10e05301601600802004241002400001100800,
  0xc7824513c0804013282008132420041382800213060402130000000000000000000000000000000000000000000000000400000000000000c400006400024001400040a000104001640000c400084001140000000a500000fc964e665692660144b45aaaaaf0e001f63c4ecc5c38cc0114b40a00aaf0aa00fcbe7e66defa7e0144bffaaaabfafa01f6bedecc7efade011eb4aa01faf0aa10fcbe7e6fdefa7ec545bffbefabfbfb45f6bedecf7efade65bfbebb45fafaab5406502502500012004801002400001100800,
  0xc7864113c080401328200813242004134140011305040113020000400000000000000000000000000400000400000000400000000000000012324e66dcf26c012292aeaaccd22c01e698e4cc5c587c01ea96cc0014d04c00debe7e67fcfa7e0122bebeafcdfabe01f6befcec7efafc01fabecd03befacd3006301b01b00022004801002400001100800,
  0x706050403020117c3824123c080402324200423c3c0031306050313070403138280022307050213060402134140011307060113050401132000004040000000001000000000000080000040400000004000000000000000f0220c64cc320401001004a040f01401f08806c466980401f0144400a0504400f4b24e66ccf25c0100b00eaaeef0b401f4b84ecc66f85601f0b44e00aaf04400fcb25e66def27e0100be1eaaeff0be01f6b85ecc7ef8de01fabeee01bef0ee10fcbe7e67defa7e0100bebeabeffabe01f6bedecd7efade01fbbeee01befaee50fdbe7e6fdefa7e0901bfbeefeffbbf05f7bedecf7efade03fbbeef01bffaeffefdbf7fffdffb7f6f01bffffffffbffeff7bfdfff7ffbdfcfffffefeffffffffe0d703203200082004801002400001100800,
  0xc7824513c080401324200413828002130604021300000000000000010000000000000000000000000000000100004000000000004a32e466cc32d601aabeaeaa40fabe014a98e4cc66987c01aa0e4401140a4410debef667fcfaf6c1abbfbeaf45fbbe017ebefccdf6fafc61fabe454bbffa445005301501500092004801002400001100800,
  0xc7864123c0804023242004234140011305040113000000000000000000000000000000000000000c0000000000000000000020004c005064000004014c2c502800a04001080844cc448004000400220000002000cc0c74645600c601ccbc70a800f842014c984ccc6688ce0114142201fa502210dc2cf466d6aad601cdbc7aaa00faf2017c9ccccc76b8ce011c342201fa782210fcbef667defaf601cdbefaab22fafa417ebedeccf6fade01bebe2201fafa2210fcbff7efdffbf7a1cdbffbefeffbffe57ebfdfeff7fadf03bebf72edfffb3778056025025000a2004801002400001100800,
  0xa4a0848024200417c08040130000000000000001000400000040000000000000000000010004000000400000ba1cbeeefe7abe01dab674ee9e7ade01feb6faeebad0fa01341c9aee70d03000022011011008020044010020a0001110800,
  0xc0804013a0802013424002130000000000000001000000000000000000000000000000000000000000000000ae34b6eaee5abe01fe9e4cebbe5aee00e69efeeaa6f0f6041c34aeeb5cf00c0403200d00d008020044010020c0001110800,
  0xa4a0848024200417c0804013a0842413a080201328200813a4a0041384800413000000000000000100000000000000000000000000000001000000000000000000000000000000010000000000000000000000000000000100000000000000000004000000400001000400010040000000040000004000010004000000400000ba146600ba5066019a9ecc019adacc00ba146600ba5066013034cd003070cd00ba34e6eefeda6e01da9eccef9edaee01fe9e6eeeba70e6013434efee7070cd00babef6eefefa7e77da9eccff9edaeeddfebe7eeebafaf6773434efff7070cddc07601c01c00802004401002120001110800,
  0xc0804013a08020132820081342400213000000000000000100000000000000000000000000000000000000000000000000000000000000010000000000100000000000000000000100000000001000000404202a04fa0a011414808114fa0000a6a65a2aa65070051c1c50801c50d004ae1dffeaeefa7f01feb7f4ebbefade01e6b77aeaa650fa451c1ddbea5c50f14404401201200802004401002140001110800,
  0xc08040238480042300000000000000000000000000000000000000000000000100000000000000000000000000000001000000000000000000000000000000010000000000000000000000000000000100000000005000000000000000000001000000000050000020348a20446a4401009e008a447a44008a9e208a45c044010034002044d04500ba34beaa666a66019a9e34aa4c7a4c00be9ebaaa45c0440134349aaac4d0c500ba34beaa6e6a7e11fa9efeaafe7aee00fe9efaaae7c0f611be34baaadcd0cd0002601d01d00802004401002220001110800,
  0xc080401342400213000000000000000000100000000000000000000000000000001000000000000000000000000000010010000000000000000000000000000000100000000000000000000040404001001000004040400000000000010000040010000000000104aa0cb2aa5a5a5b01fab648aa515a5000e2a6faaa21e02004181caaaa80e18104ae1cb6ae7e5b7f01feb64caedf5ade01e6b6feaefbf0fa051c1caeaef0f1f10402501501500802004401002240001110800,
  0xc0804013c6c006136a14eeea3cda3c00eabec4ea96db9600eebe6aea96709601c414eaea3c713c0002100f00f00802004401002260001110800,
  0xc0804043a0802013282008438480041324200413060402431000448810004400883200228832000010004488100044000010002200100000de16ccaade52cc00babe00aabafaaa00fc34ccaafc70cc001014aaaa10500000de96ecaade5ace01fabe00aabefaaa00fc3cceaafcf0ec011414abaa50500144de9effeededaff45febf44bbfefbee32fcbcffeefcf8ff455437efba5473456606401901900802004001002400001110800,
  0xc0804013a08020132820081384800413060402130000000000000001000000000000000000000000000000010000000000000000001c44aa005844010014440000d84400009444aa00d04401009c0000005000006e3c66ee6e5a66019814ee8998faee11e69666eee6f0660198beaa889850aa007e3cf6ee7e5a7e23fa14eeabbefaee11f6967eeef6f0f623bebeaabbfa50aa5405402202200802004011002400001110800,
  0xc0804013a080201328200813000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000040000000000000000100000000000000046616600a665a4801a21ea082e6da00404c9c0c0a4cd02401449410820050b0047e36fcee7e5a7e01aa1eb4abeefabe41fc9c6eeefcf0ec01e4b4faaaa050f01403401401400802004041002400001110800,
  0xc0804013b8a01813a4a0041384800413060402130010000000100001000000000000000000100000001000010000000000000000663cecaa665ace01ab1444aaaafa44006696ceaa66f0ec01aabe00aaab5000007e3cfcee7e5ade01ab1454baeefafe11f696deeef6f0fc01eebeaaabab50005405301a01a00802004101002400001110800,
  0xc0804013a0802013b8a018132820081300000000000000010010000000100000000000000000000100100000001000008e8cacaeda4a24019bb420aa8afaa840522670ea06e0f801021eb9aa13503104de9cfceede5a7e45fbb5b4aabefbbe51f6367eeef6f0fc451e1ffbaa5b51f10404301601600802004141002400001110800,
  0xa4a0848024200417c0804013a0842413a4842013a080201384800413060402130000000000000001000000000000000000000000000000010000000000000044cc3466aacc526601aa14aaaaaafaaa10cc1666aacc70660100beaaaa0050aa44de3cf7efde5a7f45fa15bebbbefbbe11fc967feffcf0f74514bffabb5051fa5407301501500802004181002400001110800,
  0xc0804013a08020130000000000000000000000000000004000000000000000000000000000000004000000000000000000100000001000400000000000000000001000000010000400100000001a020100b40200005000402010020020b00001201e0000205002047c9cd6aa7c5ade01a8b44eaaecface41fc36deaafcf0d601e41e8aaaa0500a147e9cf6ee7e5ade45aab54eabeefbee41fc36deeefcf0f645e41faaaba0510a1402501a01a008020041c1002400001110800,
  0xc080401384800413060402130000000000000001001000000000000000000000000000010000000000000000241c208848508401221432aa00fa8c0006940288c0500c0122ae228850500100643c60eede5ace01ab14beaa98facc00469642eefcf0ec0126ae22aa505101447e3cf6eede5ade01ab15ffaabefafe11f6967eeefcf0fc01eebffaaa5151014403401f01f00802004201002400001110800,
  0xc08040130000000000000000000000000000000000000000000000000010000000000004809c860e685a080151b402002afa00408036c2e02cb00801021ea2aa20507104de9cf6ef7e5a7e05fbb44eaaeefbbe41f736deeefcf0fd051e1eaaaaa051f11401301301300802004241002400001110800,
  0xc080402328200823242004138280022306040223a004422844f06600a01e0aaa0a500a00a004488244f0cc0004100aa000100000e6965eeef6f07600aabebaaaaa50ea00ec3c5eeefcf0dc005414aaaa5050000005201301300002004801002400001110800,
  0xc08040138280021300000000000000000004000000000001000000000000000000100000000000004e3cf6ae705842010414f0a0a1f0a0054e96fcaed0524801001400aa00faa0007e3cf6ee7e5a7e01ee15faaaabfafb05de96fceede5ade01bebf01aafafaab4402301901900012004801002400001110800,
  0xc080401328200813242004130000000000000000000000000040004100200000000000010004000000000000661626e2667824018a3682a209c89241f034068264789c01809c068200d804007e1ef6ef7e787e01aa36beaaefd8bec1fdb4deeefc78fc03d89d67aa9cdccc1003301601600022004801002400001110800,
  0xc0804013828002130604021300000000000000010000000000000001000000000000000100000000000000000290248840f000010ab400000050aa050830842240f000010a100400105000005a96e4ea46f024010bbeaeaaaa50ba055a3ce4ea4cf084011a1444aa1e50ae407e96f6ee7ef97e41abbfbeaaee51be15de3cfceedef3de41fb1544abff51ee4403401901900082004801002400001110800,
  0xc08040138280021306040213b010068860504601a10400aae00a1400b0100c22c0504c01001e000010100000f63c7eeaf65af601ab14beaaeefabe05fc96deeafc5afc0150bfeeab14fa444003201401400092004801002400001110800,
  0xc0804033242004130400000000000000010000000000004000000000000000000010000000000000461c64862668660005345800a258e041c4b4588c84685a00149c88aa22d80200671e7eaee678e600af36faaaaad8f241ceb4fceed6785e40369c88aa32d92200023017017000a2004801002400001110800,
  0xa4a0848024200417c0804013f6c03613a0842413a080201352401213362412132820081384800413242004130504011300000000000000008800000088000000000000000000000000000000000000009c3266cc9cba6601ccaa4400ccaa4400d8ba66ccd83266010062440100264410bc32f6ee9eba7e01febaccccfebacc00daba7eeef832f6013272cccd3236cc10bc72f7ee9ebe7f23febaefcdfebaef33dafa7feef836f72376facccd76becc100b401e01e00802004401002120001120800,
  0xc0804013f6c03613a08020132820081300044000008000000000400000080000000000000000400100041000000050008c3eca4eaeba4a01fe94d0c5dcbad821e6b6786cc432f8011c1cd8c43e32d0028c3efaefaebb7e23feb6d2cdfefade33e6b67eeec47bfa333e3efdcd3eb2f13204301601600802004401002140001120800,
  0xc0804013f6c03613848004130504011300000000000000000000000000000000000000000000000100000000000000001432004000620001000010040440040010320404004000010000104004400400bc32b8ea4c6a7e019eba12ccfe7acc119aba9eeec5f2c4013032bcc8ccd0cd00bd32feef6e7b7e11febe13ccfe7aee11dfbebeefc5f2e7233232fdcceff2cd3204401701700802004401002220001120800,
  0xc080401300000000000000010000000000000001000000000000000100000000000000000836a64c58704801a61408c04840580184362ac0804280012a14844c804080008c3ef6ee5e7a7e01feb62ec8fe7ade31e6b6beeaf9f3fa013e3eccccf2f2f10201301501500802004401002240001120800,
  0xc0804023a480241300000000000000000000000000000000000000000000000100000000000000000000000000000001000000000000000000000000000000010000000000000000000000000012000100000000000000000000000010200001000000000000100040224004049a0401409840040488042140aa40041430040140104004040014024c32ea660c9a0c01eebac04484988421c8ba6e6615300401e232cc44040015124c32faee8e9a9c01febac044dcbace21c8ba7e66f530c401f232cccc0c323d124c33faee9ebbbe01febae2ccfebade21eabb7eeef5baf601f232cccc3eba3d1202702402400802004401002260001120800,
  0xa4a0848024200417c0804013a080201328200813a4a0041384800413442ec400446a4c01dc100000dc10000044a64c0044e2c40198100000981000005c3ee6225c7a6e01dc328844dc32cc00d4b66e22d4f2e6019832cc44983288007c3ef6ee5e7a7e33dc37aafffefbee45d6b67eeef4f2f633babbefff9833ab5406301c01c00802004011002400001120800,
  0xc0804013a080201341400113000000000000000100000000000000000000000000000000000000000000000040000000400000010000100000801000040800200400000100001020000010005e12f86c5e7a3c018e3af0e58e9abc01de9e0c6cdeb2c803c2b29ce4c212d0027e36feec5e7a7e318e7af2edaebabe31debe6cecfef2ec13e2b2bcedc236f00203401a01a00802004041002400001120800,
  0xa4a0848024200417c5844113c0804013a4842013a0802013b8a01813b6a4121328200813c5c00513a4a0041341400113050401136c36cc004e72cc00882222448822aa00c636cc00e472cc0088228844882200007c3edeed5e7ade009c3633eeaffaff11d6b6fccff4f2fc00ebbeccdcd87200100c201001000802004101002400001120800,
  0xa4a0848024200417c0804023a0842413a4802413a4842013a0802023b8a0182328200823a4a0041384800423242004130010000000100000000000000000000000100000001000000000000000000000cc944400cc584401049888000498cc00cc1c4400ccd044014010cc0040108800eeb6c400ee7a4c118cbaaa548cbaee00ee3e4c00eef2c4114032ee444032aa00feb6f6eefe7a7e11afbaaafeaebaee01fe3e7eeefef2f6116232efee6332ab00feb6f6eefe7a7e11afbfaaffbefbee55fe3e7eeefef2f6117237ffef6373bb54ffbef7effffa7fffafffaaffbeffeeffffbe7feffffaf7ff72ffffff63ffbbfe0b602202200802004111002400001120800,
  0xc0804013a0802013b8a01813282008134140011300000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000010000000000000000000a00001002000100120000009200001002102000821001001a002000120000cc0ec444fc424c0198129044a892180174067c6444c2f403201a28641012a002ccaececcfe6a4e03dcb2d2ccfeba9e03f6267cecc4e2fc033a3abcec1832f002fcbefeecfe7a7e13fdb2f2edfebabe03f6767cecf4f6fc133a7abded3936f10205602002000802004141002400001120800,
  0xa4a0848024200417c5844113c0804013a0842413a0802013c5c0051384800413242004134140011305040113cc2e4400cc6a44010022884400aa8800cca64400cce2440100aa884400228800ee3ee6cdee7a6e01fe32faddfebabe00eeb66ecdeef2e60132babecd3232fa00fe3ff6cdfe7b7e31ff37fbddfffbbf01feb77ecdfef3f61333bfbfdd3373fb220a301e01e00802004181002400001120800,
  0xa4a0848024200417c0804023a0842413a080201384800413242004130000000000000001000000000000000000000000000000010000000000000000000000000000000100000000000000000000000000000001000000000000000000000000000000010000000000000000000000000000000100000000000000004422cc004422cc0188220000882200004422cc004422cc0188220000882200004c26ce224c62ce0188720022aa328800c426ec22c462ec01aa328832883600004cb6ce224c7ace01dcfa5076feba9c00c43eec22c4f2ec01ba329c76983650007cb6deee5e7ade01dcfa72fefebabe01d63efceef4f2fc01ba329cfe9836500006702902900802004191002400001120800,
  0xc0804013a0802013414001130000000000000001000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000008a000200a28800106b0026504384e010220820000200200c0304c45c23000005cbed4a85e7adc018eb20aed8cbace01de36de88dcf2d600c03acccdc2320800034011011008020041c1002400001120800,
  0xc5844113c0804013c5c0051384800413414001130504011300000000000000000000000400000000000000000000000000000000000000000c144000405284000400100400108c008414400040700c0088000000103200004c3ce00e4a5acc018d1072ccc898cc01c4964aa4e0f0cc01c8ba8866323201007c3ef4eede5ade018d32faeedc98ee01d6b65eeefcf0fc01eaba9cee323201007d3ef6effe7adf21cd37fbeeffbbef15d7b67eeffef2fd03ebbfbfee3333417606502002000802004201002400001120800,
  0xc08040138480041300000000000000010000000000000000000000000000000100000004000000000296cc40446a020100aa00449caa4001203ccc4044e220016200144488322200feb6decc5e7a7e01afba72dcfebaee11fe3efcccf4f2f60162329cdc9832ab5002301501500802004211002400001120800]

private theorem passed1_4 : rows1_4.all verify = true := by decide +kernel

def words1 : List ℕ := rows1_0 ++ rows1_1 ++ rows1_2 ++ rows1_3 ++ rows1_4

theorem data1 : words1.all verify = true := by
  simp only [words1, List.all_append, Bool.and_true, passed1_0, passed1_1, passed1_2, passed1_3, passed1_4]
end

-- OctPriceData2
section
set_option maxHeartbeats 14000000
set_option maxRecDepth 4096

private def rows2_0 : List ℕ := [
  0xc0804013a480241341400113000000000000000100000000000000000000000000000000000000000000000000040408187840011030000e24381001402630028450000100128c0400000000fcae84ce1e787c01fdb20a4eacb8bc01e026fc4aced0e001303acecec000f100fcbed6ce5e7b7ec1fdb22aceaefabe81f636fecefef3fc033a3bcecec272f10203401a01a00802004241002400001120800,
  0xa4a0848024200417c5844113c0804023a4842013a080201328200813a4a0041384800413242004130004000000400000000000000000000000040000004000000000000000000000ccb6cc44cc7acc004432aa444432aa01cc3ecc44ccf2cc000032aa440032aa00feb6ce44fe7ace01dc32aa67dc32aa01fe3eec44fef2ec019832aa669832aa10feb6decdfe7ade03dc32abefdcbaef01fe3efccdfef2fc2198baeeef9832aa10fef7dfcdfe7fdf77ddffabffffffef77fe7ffdcdfef7fd77bbffefff99ffab7609502302300802004411002400001120800,
  0xc0804013a08020132820081300000000000000000000000000000000000000000000000100000000000000004c0ec0086c420c210830d04d0a381c00e4060c08c4c2c00182b01c4c8030d002fcbed44efe7adc318e3ef26daebabe21f636fe4ef4f2f613e2b29c6dc272d00203301401400802004441002400001120800,
  0xa4a0848024200417c0804013a0802013b8a01813a4a004138480041305040113feb6fe66fe7afe008c3222cc8cbaee00fe3efe66fef2fe00c8baccdcc832000007100e00e00802004501002400001120800,
  0xc0804013a0802013b8a018132820081300040000004000010000000000000000000000000000000100000000000000007e36d6ce5e7ade13fcb6f2edfefabe21debefecefef2f6033a3ebced3872f02004200e00e00802004541002400001120800,
  0xc0804013a080201384800413050401134ca688444c6a8801cc220000ccaa0000c42e8844c4e2880100aa0000002200007cb6deef5e7ade01fe32faddfefabe11d63efceff4f2fc0132bebedc3232fa1004201601600802004581002400001120800,
  0xc0804023a08020230000000000000000000000000000000000040000004000000000000000000000002000000020000000920001001a0000002c000000e000000012000100120000a4306c008430282186920a65841a4e00c03c0802e0f04c01c0124c45c2120802fc30fc00dc307c218e920a658c1ace01d43c5c02f4f0dc11c012cc45c2120802fc34fe88de707e318e922aedac1aee01d63c5c8af4f0dc11e012cccdc2120802fc36fecffe7a7e338eb62aedaefaee75f6be7ccef4f2fc13e23eceedc2720a76026023023008020045c1002400001120800,
  0xc0804013848004130504011300000000000000000000000004000000000000000000000000000000000000008e84c8c4547a6e018c3240ee9c00cc01ac0cc84c54f2e6018822982632320100eeb6d8cc5e7a7e018d32faeefed8ee11ee3ed8ccf4f2f601eabbbeae3332010003301901900802004601002400001120800,
  0xc0804013a48024137c36ee2cec7ad4217db20aceaeba9e01dcbe6cece4f2d601183acec6c232d10202100e00e00802004641002400001120800,
  0xc08040132820081341400113050401130000000000000000000000000800000000000000000000000000000000000000d0b44c08c4f2e40088baa84cc832f801ce0e4404cc42980022108c4810120000d6b66eeee4f2f601eababceec832fa01de3efcccfef2fc013232cc4d3236010204301801800002004801002400001120800,
  0xc080401328200813000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000001000000000000000100000000000000005c36c624465a4a01c030164480289001b884cc448208440180b00444a0b880007c3ee6ee5e7a7e01c83236e6ebbafa01feb6deccee78de21baba66c4babaaa1002401801800012004801002400001120800,
  0xc080401328200813414001130504011300000000000000000000000000000001000000000000000000000000000000000430e0400468000180328040800200010206c8400000c40100100004000808004e3ef6c64c786e018e32f0c68dba1c01a6b6fcc8f67adc03a69a00c4fc9acc007e3ef6ef7c7a7e03ae33fbef8dbbbe21feb6fdccfe7afc13feba41cdffbacd3204401b01b00022004801002400001120800,
  0xc0804013282008130000000000000001000000000000000100000000000000000000000000000000c492080890f2440108a88a68002286014c2c00004ce0cc2174100a0c46300000d4b67eeed4f2d6018cbafaeeaf32be01fe3edec8fef2de217632aacd7632661002301701700032004801002400001120800,
  0xc080401392801213242004134140011305040113000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000001000080000000000100000000000000000cb6d28010f24c0108b0ca60083088016c24c0c80ef0c4011c1002c40c108c006cb6f6c81ef24c018dbafae42c32a8016e3edecc6ef2c401dc3022cdee30cc007cf6f6ee5ef27e018dbefaffae32bf03fe3edecdfef6de13fe3222ddff76ee0005501e01e00082004801002400001120800,
  0xc080401324200413c63e7eeef47ae601af32face8cbabe01ceb67cccfe7afc2176ba88cd76ba441002101101100092004801002400001120800,
  0xc080401324200413414001130504011300000000000000000000000000000001000000000000000000000c0000000000d43604ecc47ae601c9321cccc038f201fc844c84ee080e0130ba8c4502b80200f43e7eeed67af621c972ffeeeafbfb21feb6deccfe7ade0333beeecd32ba2230043017017000a2004801002400001120800,
  0xc080401324200413000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000001000080000000000100000000000000004006040040e20800081004040812080100008c0000408021881004058802080050b664a644f26c014b9ab4e4c832b801ce06cc04cce2c4218a120445b83208105eb6f6ee7cf27e01ebfabeeec832fa01de3efc4ceef2fc21ba3244cdba72881002501a01a000b2004801002400001120800,
  0xc0804013f6c03613a080201328200813424002130302011310041a6014aa1a00a0a410c0a4aa1000f4041060f00a1000040410c1000a1004bc0efae0beba7a01e6eefee0eeaade01feee7aeafc0afa010e5ed0e5065af00406200f00f00802004401002140001140800,
  0xc0804013a0802013282008130000000000000001000000000000000000000000000000010000000000000000500e944050403401602e10456a6a1001d08e3044d0c090014a0e1044404a1000700efee67e6abea5eaae3eedee6ade01feaeb2e6f0caf2a9ce0eddeccaca3d0203301301300802004401002160001140800,
  0xc0804013f6c0361300000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000100000000000000010000000000000000000000000408000100000000000204010000000000000001000000000000000030149ee02c6a2601901e34e0466a4c01941430e005c800093e1e90e0c0c2c502b03efefa7e6a7e01da9e3ee0ee6aee01fe9ebaeafdcef6093e3ed0f0c6cecd0202501601600802004401002220001140800,
  0xc08040130000000000000001000000000000000100000000000000010000000000000000000420e0141a1401c00e4040041a04012004004005180009400ec0e010121502700efeeabe9bbe05eaaecee0de9bde05feae7aeafd38f209ce0ee0e032323d0201301001000802004401002260001140800,
  0xc08040130000004000100001000000400010000100000040001000010000004000100000050c5ae010900401c00630e0da9ac401240e10e050302009440ed0e0303a45027d0cfeeabe9a7e05e2a73ee0de9aee05feafbaeaf03af209ce0fd0e03a3acd0601301201200802004401002320001140800,
  0xc0804053a080204328200823000000000010000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000010000000100000000000000000000000000000000000000000000000000000501a10005c1a10004006a442440204005c9a1000501a1000040600400002a0007c1e72807c5a12004006ace244aacc00fc9e1080fc9a70088486c0e0800aa0047c1ef2e07c5a3200e006aee2e4aace00fc9e30e2fcbaf008a486c8e2a01aa8047c1efee27c7a7e00e04eeee3e4aaee1afc9e74e2fcbaf40ca49eece2a01aec1403702602600802004011002400001140800,
  0xc0804013a080201328200813414001130302011300000000000000000000000000000001000000000000000000000000000000000000004000100001000800400080000100000044001000000008004000000000520e7ce0525a2c01900e74c092aa1401020e2cec029a7c01b28e10c0b00a7000721efce4765a3c01b20efee1beaa9e01d69e3cecd2fafc01feae90e1f20af004763efeee7e7a7e25ba4ffee5bebbbe47fe9e7cedf6fafc2ffebfb1e1fa0bf14c05501e01e00802004041002400001140800,
  0xc0804013a0802013dc9ef6e4dc5ad601b0ae5ee3beaabe01fc3ed2e4fcfaf2095e0eb8e2500a580402101001000802004051002400001140800,
  0xc0804013a0802013b8a018134140011303020113300e70c0341ad000100e02e01082c200040ed0c400ba7000900ec0e0900200007c3efee47e5ade01b15e0ee1beeaee03fe9edcecfcfafc01feaee0e0f10a000e05201501500802004101002400001140800,
  0xc0804013a0802013b8a01813282008130000000000100001000000000000000100000000000000000000000000000000d49eb4e4d65a3401100ea8e814a8e801f63e30e0f4fab001540ee8e05008a804d69efee6de5a7e47bbbeaeebbfeaeeddfe3e76e6f6faf64b5f4eebeb5b0aabd404301401400802004111002400001140800,
  0xc0804013a0802013414001130302011300000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000100000000000000000000000000000000d00a10e0d41a0001600c34e160881401d41a00e0d0ba100000ac10e100083000d20e76ecd65a3601e00ebce1e6aa1c01f61e30e4f2fa700006be18e1000ab804d63efeecde5a7e05ea4efee1eeaabe01fe9e76ecf6faf6030ebebae10a8afa0c04502102100802004181002400001140800,
  0xc0804013a0802013000000000000000000000000000000000000000000000000000000000000000400061c00005a5c0180065460802a140030065000301a1001a0061062a00a50043c96dee23c5ade01e08e54e2ee2ab401fc26d8e4fcfad809ae0eb0e2a00a50047c9ffee67f5ade03e0ee5febeeabbf57ff3fdce7fcfafc09ae1eb0eba04b505402401b01b00802004191002400001140800,
  0xc080403341400123030201230000000000000000000000400000000000000000000000000000000000000000301c30e046428c0090027c404a08c401901e3060c070f000b00610600a0201003c3c36e2ce5a8c00b10e7ce04e8acc01b49e30e0c0fafc00f08e30e20a0a01007c3cb6e6de5ade01b10e7fe8efeacc05bc9e34e6d0fbfc10f4de30e28a0a010003401c01c00802004201002400001140800,
  0xc08040130000000000000000000000000000000100000000000000000000000000000000000200000000000100001040000000010000000000000000500410402000000490169cec0a5a7a0103aa54e0c4a22601141e90e070fa0009520e90e0a00a2a04d69efeec7e5a7e01bbee5ee0efaaee05fe3edcecfcfaf6095e0eb0e0a00aab1401401601600802004211002400001140800,
  0xc08040234140011303020113040e80e000488c004006904010084c013610306020788c000c0e00c0710a0000d69eb6e6785adc01eaaef6e2b4aaec057636f0e4f0fafc000e0eb2e2f10a010003201301300802004301002400001140800,
  0xc08040430000002000000000000000000000000000000000000000002000000000000000002a586012520400a0045460108a02010c1ed8e000524200a42610e01202a004583e5ae81a5a0600a00454e09eaae601dc1ed8ec10fa7608a4a610e05b0aa2047c3e7eec5e5a3601e00e55e0beaae705de1edcecf0faf608aeaeb0e05b0aa70601401d01d00802004311002400001140800,
  0xc0804013282008138280021303020113000000001010000000000040100040000000000010100000000e0000000a00009c0e74e4f0baf000b00ebae0f000fa01360ed4e4f0baf0000e0ee1e1000a0104fe9e76e6fcfaf601feafbaeaf10bfb15fe3edcecf6fafc010e4ee1e54a4a014e04301501500002004801002400001140800,
  0xc08040132820081382800213000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000100000000000400000000000000100001000000000000000000000000000142c1ae418184000540410a051a0a00514861ae412124000a00e00e0a0aaa004743efae4385a5a01540e10e051aab005d49efae4925a5a01a40e00e0a0aaa0047c3efee67e5a7a01f40ebae0fbaafa05d69efeecde5ada01a4af40e1a0aba1047c3efee67e5a7e01f40ebbeafffafbb5d69efeecde5ade01afef4be1aaabeb5403702602600012004801002400001140800,
  0xc0804013282008134140011300000000000000000000000000000001000000000000000000000000000000000000000000100000000080400000000100000000000000000000004000000000721ce060445a3000300490c205801801223200e000325800020e04e00c8a0000721ef4e45c7a3c01b20ed6e29d8a3c01f2b65ce0f472f801c28e04e1cc8ac4007e1efee67c7a7e01b27efeeabd8abe41f6bedcecfe7bfc03ca8e2de1ce8acc4203502102100022004801002400001140800,
  0xc0804013828002130000000000100000000000000000000100000000001000000000000000000000701c90e04cf83000b1aef0e0000a1405d01630e046f29000e00a00e00e0aa4007c9efee67efa7e01b1aefeeebf0abe05d63efeecdefade01eb0f0ee1ee0bee0402301701700082004801002400001140800,
  0xc08040138280021300000000000000000000000000000000000000000000000000000001000000009a180040d0183401000eb44010aa14013a12004070129401000ea0e140aa0400fa3e76e6fc5af601bb0efeeab4aabe05fa9edcecf65afc014aeea4e14faa440402301501500092004801002400001140800,
  0xc08040234140011300000000200000000000000000000001000000000000000004000041000000003c1c36a0f07832005c0c3ae0f008da01041ec26c807a50000c8cc0e1208a0200fc1e36e4fc7af600dd2e3ae0f08afa018c3edeecd67a5e000c8ec2e1228a4202023015015000a2004801002400001140800,
  0xc080404328200843828002430302014300000000000000000000000000000000000000000000000000000000000a00001018b2a018580400ee0000e0f00af0001012b8a0125204000a0ee0e0000a0000103ab2e07c5a7600ee0e00e0f00af000109ab8e0d65adc000e0ee0e0000a0000743ebee47c5a7600fe0e10eaf00afa00d49ebee4d65adc000e0ee0e0000a0000743ebee47e7afe04feeebaeaf40afa01d49ebee4dedafe040e0ef0e4001b400004502802800402004801002400001140800,
  0xc08040138280021300000000000000000000000000000001000000000000000000040000000000009c0e56e4909ad001540e1ae05a004a01360e5ce4303a7001040e40400aaa0004fe9e76e6f4faf601f40fbaeaffabfa55fe3edcecf4fafc01aeaf4be1aaaabb4402301601600412004801002400001140800,
  0xc08040132820081300000000000000000000000000000001000000000000000100000000000000000000002000000000000020000000000110000000001000010000000000000000e01a2060c4d83001300c346805881c015616306050920001020e2461068a8400f83e3664c6da3609b02e7c68358a3c01de16b2ecd2da5801ca0e24e1c68acc02fcbe76e6fedaf679b26efeeebddabe5dde1efeedd6dade11cb8e2de1ce8acd1202501b01b00422004801002400001140800,
  0xc080401382800213030201130000000000000001000000000000000000000000000000010000000000000000000000000010000100000000000000010000000000100001000000000000000080084020005a1001000af440000a140520024080005a1001000004e00a0a4000b83a54e2d05ab001b00ef4e0040a1405b29a54e8705ab001a00e04e14a0ae000fa3e54e2f45af001b1aefeea1e0ab405fa9e54e8f45af001a00e0ee14e0ae400fe3e76e6fc5bf601b1bffeeebeebbe05fe9edcecf65bfc01ea4f0fe1ef1bee0e03602102100482004801002400001140800,
  0xc3824113c08040138280021300000000000000000000000000000000000000000000000000000001000000000000800000100001100400400000000000002000001000010000004100000000501ca2e058983201bb0400e0b0a014005016a8e0523298014a0e00e144aa0400781ef2e05eb83e01bb0eeee0b4aabe01d21ef8e05eb29e014aafa4e144aa44047c9ffee67efa7e09bb0efeeab5aabe41d63ffeecdefade034aefa4e14fab444403502002000492004801002400001140800,
  0xc08040330000000000000000000000000000000000000000000000000000000100000000241e384034da2008550692e070827201841e0c64b49a6800248ec0e1228a020074befce63cda7409f5069ae8f182fa01b61edcecb6dafc00278ec2e1328a2242013014014004a2004801002400001140800,
  0xc0804023b68036132820082341400113030201230000000000000000000040000000000000000000000000000000000000000000701c90e034183600900ed4c0b48a1e00fc06c0e020fa90000e0ec0e0000a0000703edce67c5a7e00b00efce0beaa9e00fc36d8e4f6faf8000e0ec0e00a0a000005301501500802004801002400001140800,
  0xc0804013b6803613282008130000000000000000000000000000000100000000000200000000000000000000820870e0dcf81001310c54e0140abc01d40672e8d65a1800208c40e0002a2004fe9c76e6fcfaf60dbbaefeeab40abf15d69efeecde5ade01aeef4ae1aaebaa5403301501500812004801002400001140800,
  0xc3824113c0804013282008134140011300000000000000000000000000000001000000000000000000000000000000003c1e36e4229ab4011c0c3aea40287801103e1ce0123ac401c00e2c60ce8a4000fcbe76e6fedbf601fd8ebaeaf23bfa15f6bfdce4fe7afc01ca8f2de1ce8bcc5404301501500822004801002400001140800,
  0xc08040332820082300000000000000000000000000000004000000000000000000000000000000001018800400280000100c90e0008840050616828040920400400e8000602a40001a1eb8e4587a5401f72eb0e0e088700546169a8c40d21e00602e80e06a2a40005e1ebee47c7a7e05f72eb2e0f88af405de1ebeedd4dade02682e80e47e2a640e02401701700832004801002400001140800,
  0xc0804013b6803613414001130302011300000000000000010000000000000001000000000000000000000000000000001c3e36e0901a5001300c10e8c1a8f001123e36a4903a4000080e00614c0ac000bd3e76e4fc5af601fe0ebaeaf1aafa01923efeecdcfad603ea0e0ee1ee0afe1404301701700882004801002400001140800,
  0xc08040130000000000000001000000000000000002000000000000000000000100000004180c18c0229a6001d084aae051025a0152169ce03012b401408ea0e100aa04047c9efee47afa7e0df4aebaeafb0afa01fe9edcec765afc014aaea4e14eab440401301601600892004801002400001140800,
  0xc3824113c0804023414001130000000000000000000000000000000000000000000000000000004100000000720890647c1852003004d4c03c283c01148ec0c0147a1a002c8cc0e1208a220072bcf6e47cda7e00b28ed4e8bd2a3c05569edae4d47a5a002e8ec2e1288a2200033017017008a2004801002400001140800,
  0xc080405300000000000000000000000000000004000000000000000000000000000000002000000000000000000000000000000500000000000000000002404100000000a0004444804a8000900a564010081205b006502882929000802e4061002a0000e01e4464ac7af000b02e5660940ab605f0165068b6dad800802e4861802a8800f81e54e6ae7af400b02e7660978ab605f01e58ecb6daf800822e68e1802a8808f81e74e6fe7af400b02efee0978ab605f21e5cecf6daf8008a2e6ce18f2bc84c016026026008b2004801002400001140800,
  0xa4a0848024200417c0804013a080201328200813848004132420041307040313febefeeefefafe00fe26ae26fefaae01febefeeefefafe00989862639800621007100e00e00802004131002400001400800,
  0xc0804013b0863613a0802013b0a01013282008131210021303020113541e50a054f25000aea010a0aea01001541e50a054f250000200f0a10200f004fcbefcee7efa7e00eea4bea0eeafbe097ebe7eeefcfafc000a0ff0a90a00f00407201601600802004141002400001400800,
  0xc0804013a480241318100813b6b006131210021307060113e4bcfee6187a7c00ac282e827eaafc00fe3e4ece7cf83000c282c2821800300006100e00e00802004261002400001400800,
  0xa4a0848024200417c0804013a0842413a4802413a080201330281813382810133830081318100813a4a0041384800413000000000000000000000001000000010000000000000000000000000000000098be320098fa3201000400010040000198be320098fa3201000400000040000098be72eedcfa3611ee04eeefee40ee01dcbe36ee98fa7211ee04eeeeee40ee00fcbe76eedefafe55ee85eeefee6beeffdebefeeefcfa7655ee2feeeeeec1eefe0b401701700802004031002420001400800,
  0x3830282018100817c0804033a0802013382810131810081300000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000400000108630400a82800000020004000200000a868040108230000080000400c0000012aeb0449ac292010806206c080220009aae924412c2b0010884200408c0200012bef0c6dac292015e06746d5e427480dabe92c612c2f0015cacf4045cc0f4023abef0eedefabe017e067e6d7e6a7e81debebeee3afaf001fcacfc2dfcc0fc2a7ebef5eedffafe397e067e6d7eee7effdfbefeee7efaf539fdecfd6dfdeffdfe05702502500802004041002420001400800,
  0xc08040133020101330befaeedefabe017ea67ecd7e6a7e11debebeee30fafa01f60df6dcf6c1f61002101101100802004081002420001400800,
  0xa4a0848024200417c0804013a0842413a4802413a4842013a080201330201013a4a004138480041324200413878403130504011300000044000000000000000000000000000000440000000000000000000000000000004400000001000400440040000000000044000000010004004400400000f8ae32449eeafe01102e1044106a10019eaefe44f8ea32011084104410c01000f8ae32ee9eeafe01fe2ffe45fe6bfec59eaefeeef8ea3201fe84fe44fec0fe6ef8bf32ee9efbfe01fe2ffe6ffe6bfec59ebffeeef8fb3201fe85fec4fec1fe6ef9bf33fe9ffbffabfeeffe6ffeeffed59fbffffef9fb33abfeeffec5feeffe7e0c6020020008020040a1002420001400800,
  0xc0804013a080201330201013848004130000000000000001000000000000000000000000000000010000000000000000000000000000000100000000000000000000000000000001000100000001000032ae980032ea980166044c0166404c0032ae980032ea98014405c4004441c40072aeb8eebeeade017e847eef7e6a7e00beaedeee72eab801d42fd4eed4c1d40072beb8eebefade017eae7eff7eea7ebbbebedeee72fab801d4afd4ffd4ebd4ba045021021008020040b1002420001400800,
  0xc0804023a080201330201013f03c124010d25800e0004a05e0024a00103c5840f0d212008028022c80c00200f0be1a6cb4fa5e00ee06ee6dee2aeea8b4be5e6cf0fa1a00c6acc62dc6c0c602032014014008020040c1002420001400800]

private theorem passed2_0 : rows2_0.all verify = true := by decide +kernel

private def rows2_1 : List ℕ := [
  0xa4a0848024200417c0804013a0842413a4802413a4842013a0802013b0a0101328200813a4a00413848004132420041387840313000000000000000100000000000000000000000000000001000000000000000010aeaa4410eaaa01cc264444cc62440110aeaa4410eaaa01cc044444cc404400babeba66fefafe01dca76e66dc6a6e09febefe66bafaba01dc0ce766dcc1e790babfbaeefefbfe89feb76e67fe6a6e19febffeeebafbba89dc0cf766dcd1f790babfbbfefefbffddfff76f77ff6f6ffffebffffebafbbbdddd6ff777ddf7f7fe0c501c01c00802004111002420001400800,
  0xc0804013b0a01013282008138480041372be72eebefabe117e2feeff7e6aee11bebebeee72fa7211d484efefd4c1ef1004101001000802004131002420001400800,
  0xc0804013a0802013b0a01013282008130000000000000000000000000000000100000000000000000000000000000000901e1040b6d23401400d100c40221001b61e344090d210010200504002415000f0bef06ebedabe01ee2d1e0dee2a1e01bebebe6ef0daf001c606dd6cc6c1dd02f2bef0eebefabe19eead7e6dee7a7efbbebebeeef2faf019c626fd6dc6cbfdce04401901900802004141002420001400800,
  0xc0804013181008138480041305040113000000000000000010010000000000010000000000000000000000000000000010ae30ec9adadc015c0d14668862cc0114ae1646f8f81001e68426668840cc0030befaeebefade017e0d7e77ee6bee11debebeeefafa7001f7b6f766ccc1cd3204301701700802004201002420001400800,
  0xc08040131810081384800413878403130504011300040000701010000000000040004001000000001210d800000000004000400098be32cefefa9e019d05b7c46e6a6e019cbe366432faf801be043e6ec4c1c400f8bf32eefefa9e41ffbfffef6e6b6e919ebffeee32faf845febefeeec5c1c53a05301601600802004221002420001400800,
  0xc08040131810081384800413000000000000000000010000000000010000000000000000000000000000000020000044888a0200000100444040400106008c4400202000000000444040400032aa98ee98ba32003e2f3e44c86a621136ae9cee98ba320094849444c8c1621072beb8eedefabe8f7e2f7e44ee6beed1bebedeeeb8fa7221d584d545eec1ee7a03401701700802004231002420001400800,
  0xc0804013181008130000000000000000000100000000000100000000000000000000000000000000f00c1a4418683000802d008418423001b2b2dac6186830004004424618c03000f0be3aeedefab601aeadae867e6b7e81bebedeee1afaf001c606c6c6fcc1fc0202301601600802004241002420001400800,
  0xc080401318100813000010000080000004010404000000011000000000200000000000000000000038bef2ee9efafe016e256e4efe6afe01febe9eeef2fa3801ca8eca4ef4c1f40a02201001000802004261002420001400800,
  0x3830282018100817c080403330281813908010233020101338300813242004130000000010008000000000000000000000000000800010000000000000000000100a3084902090005004500000400001300a108490209000400040c48020800034be36c6906a9801540c54441048100136be34c6986a9001448444c48862880074beb6c692fa9a01540c544618691881b6be74c69afa9201cca6ccccc862c80074bebece9afafa01760c76467e697e81bebe74cefafa9a01eca6ecccee62ee1074bebeee9afafa117e0c7e667e7b7ef1bebe74eefafa9a11efa7efcdef6befd8f4bffeeefafafeff7e3e7e66ff7bfff7febff4eefefafaffefe7efdfef6beffe07703003000012004801002420001400800,
  0xc080401390801013302010132420041305040113000000000000000000000000000000010000000000000000000000000000000030b6fa6cd4f296017e847e2054c15409fab6306c96f2d4012a052ac40880080030bffaeedefabe017fb67f677ec17e2bfabf30eebefade01ee8deecdeed1eef605301601600082004801002420001400800,
  0xc080401390801013302010132420041390ac9846142a3a01d404d4447441740198ac90463a2a14018023800c442244109abefaee74fabe21f60cf666f66bf6c1fabe9aeebefa7421cca7cccdcc6acc1804201401400092004801002420001400800,
  0xc08040132820081324200413050401130000000000000000000000000000000100000000000000000000000000000000109c9046146ab0003a0d040208085401308cc444082a3001800000440022800030bebec65cfaf2017e0d54464e48f609fabed4cebefa3001e6a2ccccc462cc0030bebeeedefbfa017f0df7677f7af679fabedeeebefa3101eeafcdcdee6bcdba04401b01b00102004801002420001400800,
  0xc0804013282008132420041300000000000000000001000000000001000000000000000000000000000000000000000000080000000100000000000180000000000000000800004000000000122e2a4410ea1801c005446444c0108198be1040b6fa1800080022c408002a109abe3eec74faba01f6a77e66f6c07e81fabe54ecbefa9a01880466cc4cc06a109abefeee75fafa01f6b77e67f7d87ef3fabe74eebefa9a03ce0defddccc9eef403501c01c00112004801002420001400800,
  0xc0804013b09020139080101318100813242004130000000000000000000000000000000100000000000000000000000000000000902c5244000002010404040444284401522c9044020000010804080c002000009abefa6692eaf201d4a4d44474687401fabe9a66f2ea9201cc04cc4d2e232e009abefaee9afafa55f6a7f6667e6b7ef5fabe9aeefafa9a55cc0dcccdef7befb805401801800212004801002420001400800,
  0xc0804013b090201390801013181008130000000000000000000000000000000100000000000000000000000000000000903eb2c6b47ab401f604f646724872c1b23e90c6b47ab4010a2a0a4c4c484c00fcbebeeefcfabe01f685f6667e597ec7bebefceebefafc01ee2feecfcc49cc3204301701700222004801002420001400800,
  0xc0804013b09020139080101318100813000010000000000000000000000000001000000000000000000000000020000054bebc6c12b89a017c2d7c6246e04601bcbe546c9ab81201880088c5a222a20056bebeee56fabe117e2f7e66f6e2f6e9bebe56eebefa5611cc84cccdefe3efd004301901900232004801002420001400800,
  0xc0804013383008130504011300000000000000000000000000000001000000000000000000000000000000001000000000001001000000000000000100040004000000000000000000200000dcbaf246d66af80114847402466af401bcbc10ccb2e830010c0deacd0a22cc00debefaeedefafa01f6a67e667e6af629bebe30eebefa3001cd0deecdee6bcd3003401901900302004801002420001400800,
  0xc08040133830081324200413000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000001000000000000000100000001000000001420b86074ea0a01040c126034c042011a06180c38da1801042340450440021054befa6c74faba017e0cf666f4c07e01bebe9a4ebefa9a0127a7cccdc4c0621074befaee74fafa017e0cf666f7d87ef7bebe9aeebefa9a0befa7ccddccc1ef9e03501d01d00312004801002420001400800,
  0xa4a0848024200417c0804023a0842413a4802413a4842013a080201328200813a4a004138480041324200413878403134436884444728800443000444412000144368844447288000012004400300000dcbe8866dcfa880076306e6776126e01dcbe8866dcfa88003212e6663230e610dcbebaeedcfafe01fe306e67fe9a6e01dcbefeeedcfaba01ba9ae666ba30e610dcbebbeefefaff89fe306f67fe9a6f09febeffeedcfabb89ba9ae666ba30e690dcbfffeffefbffddfefd6f77fedf6fddfebfffefdcfbffddba9fe767baf9e7dc0b503003000802004011002520001400800,
  0xa4a0848024200417c0804023a0842413a0802013282008138480041354ba220076ba2200049888440498880076ba220054ba22004010884440108800d4be62cd7efaae01be98eeeebe98ee007ebeaecdd4fa62017210eeee7210ee0006201701700802004031002520001400800,
  0xc0804023a0802023282008130000000000000000000000000008000000000000000000000000000000000000062e0004869a04001202400912984001862e0404069a000000004c0c00104c02c63ee06cc69a040192327049929a7001c63e046cc69ae00190805c2c90105c02c6bef06ceedaae01be327a6dbe9a7a81eebeae6cc6daf001f0807c6cf0307c0ac7bff4eeeefabe01be7f7e6dbeda7ef7eebfbeeec7faf401f091fc7df032fcca03502502500802004041002520001400800,
  0xa4a0848024200417f8a05813c0804013a0842413a080201336241213282008138480041324200413878403130504011344ae880066ea880022004c0022004c0066ae880044ea88002200c4002200c400c4bef8ee6efa9e00feb86e44fe9a6e006ebe9eeec4faf8003212c4443230c400e6fef8ee6efe9e00feb8ee55fe9aee116efe9eeee6fef8003212cc553230cc100b301c01c00802004121002520001400800,
  0xf8a05813c08040132820081384800413000000000000000000100000001000000000000000000000001000000010000066be624466fa2601cc12cc44cc9acc0066be264466fa620188b8cc548830cc00ffbf72eeeefbbe55de12feefde9afe11eebfbeeefffb7255b8b8efffb830ef1004301701700802004131002520001400800,
  0xf8a05823c0804023a08020232820082300000000000000000000000800000000000000000000000000000020000000004cae804440d20001008044480092440140ae00444cd28001022a606402006000dcbee0c662d29e01de905e4cde9a5e4162be9ec6dcd2e001223ae0642230e000fcbef0ee7efabe01de907e6cde9a7ec17ebebeeefcfaf0013a3afc6c3a30fc02fcbef1ee7efabe83df927e6ddffa7ec77ebebeeefcfaf1833abafc6d3a78fcae04502b02b00802004141002520001400800,
  0xa4a0848024200417c0804013a4842013a0802013a4a0041384800413c4beb8ee6efade00be126e44be9a6e006ebedeeec4fab80072b8c4447230c40006100e00e008020041b1002520001400800,
  0xc0804013a0802013c6be3a6cecfade01be90ee6dbe18ee81ecbede6cc6fa3a01f03a4669f034460202100f00f008020041c1002520001400800,
  0xc0804013a48024133624121300000000000000000000000000000000000000000000000100000000000000000000000000100000000000040000000100000000000000010000000000000000d8be2a4ce4782c004c904ec6be9a720158bedee6c4687001383a46c2e0307000fdbe3aeeeefabe05de90eed6be9b7e817ebedeeec6faf0453a3bc6c6f035fd0203401b01b00802004241002520001400800,
  0xc0804013f5bef2ee6efae6019c186e4efe9afc01f6be9ee4cefa3001e0b2ce4e3830f50a01101001000802004261002520001400800,
  0xc080404392801223362412132820083324200423050401330000800000000000200000000000000000000000000000000000000000000000081888c4cc380800301806446a10220046968c4002d20000201000442020cc006a9a8ec4cc3ae800fa9a8644ea30e6006e9e8ec4e6fa200030108c442030cc00eebe8eccccfaea00fa9ae646fa30f6016ebe8ec6f6fa30003010cc4c2030cc00eebececdccfaeb13fabae656fa30f7036ebececef6fa30003030cc4c3030ce0006502b02b00002004801002520001400800,
  0xc08040139280121328200813242004130000000000000000000000000000000100000000000000000000000000000000c434264e6d001801723054442280780144bc244c669a0800129204c402922800ccbebeeeeffbfa07fa307e66fa9a7e81f6be74ee7efa9a41da9aeecd9a9bee1804301701700012004801002520001400800,
  0xc0804013282008132420041305040113000000000000000000000000000000010000000000000000000000000000000000326a4000200200821240400c80440106100000000844010020084004a0000086b6fae6ccfa3e01a2125e469eb04401663e12c616faec01a4b0ccc47cb84c00eebffaeecdfabe09bf127e66beb87ec1f6be52ee7efafc01fcbacdcdfcb8cd3204401d01d00022004801002520001400800,
  0xc0804013282008132420041300000000000000000000000000000001000000000000000000000000000000008caa8848a1faae010c98e0661012460974b8a00c64fa04014610e04c46124610ccbefaeeeffabe01bef8f666be12f66b7fbeb8eef6fa56055613eecd5612ef1003301501500032004801002520001400800,
  0xc0804013242004136fbfda6eccfabe01ae30f666be9af6c17ebe9aeef6fa7401749acccd749acc1002100f00f00092004801002520001400800,
  0xc0804043242004330000000000000000000000000000000100000000000000000000000000000000a01006048812000000000644801228012494044444da00008010044488120800a2b62644ccf2ea00e0b87e66e8127e0166be144674fa000088104cc48812cc00e7bfae6cccfafa00f2f87e66ea127e496ebe5466f6fa9800a812ccc5a812cc1002401c01c000b2004801002520001400800,
  0xc0804033a0802023282008130000000004000000000000000000000004000000000000000000000000000000d0bca440d4ba44004c0c1c684caa1c80d4bc4440d0baa4000020ba4a0000ba04f0bca66ad4fac6006e0c3e6b6eaa3e80d4bcc66af0faa600a6a6ba4aa610ba0403301801800802004011002540001400800,
  0xc0804013a080201328200813030201130000000000000000000000400000000000000000000000000000000000000000000c9046089210000206246002a22401080c104600929000082c60400800600052aef86e0afa9c009206746192aa74810aae9c6e52faf800dcac7060dc007000dabefceedefabe01be467e61bebb7ecddebebeeedafafc01fcac70e1fc00704e04401f01f00802004041002540001400800,
  0xc0804013a08020132820081300000000000000000000000000000000000000000000000000000000000000040004000000380000000400080020000000040000003800000004004000000004f0a414c07c7830012ca40aca2ca80a217ca430c0f07814015204d2485200d204f0ae56cc7cfaba01beac8acbbeaa8a217caebaccf0fa56015606daca5600da44f0bf56ee7efbbe41beeddecbbebadee97ebfbeeef0fb56415607fbcb56a0fbc403501f01f00802004051002540001400800,
  0xf8a05813c0804013a08020132820081303020113d0060c4000ba2600100c1840102a180000062640d0ba0c001000100010001000f0be0ceedefaee00be0cdec1beaade01debeeeeef0fa0c00f6e6f0e0f600f00e05201401400802004101002540001400800,
  0xf8a05813c0804013a080201328200813000000000000000000040000000000000000000000000000000000000000000030a4824014b2c001148402081488020114a4c04030b28201100c504010005000f8bc82e25efac00116a63a6a16aa3a815ebcc0e2f8fa82015c0cf26b5c00f204fabea6ee7efaee51beb67e6bbeaa7ead7ebeeeeefafaa6515c4cfb6f5c00fb7404401c01c00802004111002540001400800,
  0xc0804013a0802013030201130004000000000000000000000000000100040000000000000000000000000000708490c83eb810006c0416c16caa16213e8410c870b8900008a472c108007200fabef6ee7efa9601ee4c7ec1eeaa7e217ebe96eefafaf6010ca6fac10c00fa4603301801800802004181002540001400800,
  0xc0804023a0802023000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000004d02c5440003010008204104282aa1000002c1040d0305400a204d04aa200d004d02e5c629eba38018224144a82aa14819e2e3862d0ba5c01a204f04ba200f004d03e5c6edefa3c01e6e6de4be6aade81de3e3c6ed0fa5c01a60cf06ba600f004f0bf5ceedefbbe51eeefde6beebadec5debfbeeef0fb5c51a61cf06ba600f02402702602600802004191002540001400800,
  0xc0804053030201331034504006a00000000416404000000004841040c21200001084006a0000d00011b4f0400ef84e00980c366ac88a8c0094941042fafa080092a4306a0400f10091b4f0420efa4e009c0c366aecaacc2094949642fafa0800f2a6306a0400f100d1b7f06e4efa6e019e0c7e6aeeaadc299fb4976ffafa0c00f6a6326a0c21f10802402202200802004201002540001400800,
  0xc080405300000000000000000000000000000000000000000000000000000000000000041000108000202000008600c0008202001000980800000000100410c000000004510650c45430280012a614c046aa06001a04b8cad0b82000580c50c020007204592e5cc456f26a0032a696c066aa4e801e2eb8cef0ba2200580cd0c0a400f304793e5cee56fa6a0032a69ec0eeaa6e811e2ebacef0baa2005c0cd0c0a400fb0401502202200802004211002540001400800,
  0xc08040130302011300000000000000000000000000000001000000000000000000000000000000001004104000d0000006040000108a80210a0410009010000000040042d000c0007824304200d2ce000684084a90aa8e213eb410e8f1fa0c0008047042d000d100fabef6eedcdaee01e6a67e6abeaade217ebebeeef1fa0c010c4cfa6af600f10402401a01a00802004301002540001400800,
  0xc080405300000000000000000000000000000000000000000000000000000000000000040000004000000000000800000000000004000080100000000000000000000004d00458c8001a0200200c14c000aa0e80060412c01130200000a690c010002004f00e58ce583a2a00e80cd4c018aa2e800eb412c07b3a2000a6a6d0c050002804f01e5cce5e7a6e00e80cd4c038aa3e808ebe16e67bfaa000a6a6f0c050007b04f09e5cee5e7e6e00fe0dd6d37aaa7f838ebe9ee67bfaa400a6a6f1c054007b0401602402400802004311002540001400800,
  0xc0804023b68036132820082303020123d084f0000292100018080042088a360006360060527a0000000410c00400f000f09ef2e69efabe00be0c766abeaa7e005ebee4ee7afa04000c4cf0c00c00f00004201401400802004801002540001400800,
  0xc0804023b68036132820081300000000000000000000000000000000000000000000000000000000000000045904584ad4da320010a40c4816003c00d8044c4a707a2200a0a6d0c002aa180459a45ccef4fab200b2a6fc6ab6003e00dc2e4cce70fa2e00aaa6d8c0a6aa1a0403301601600812004801002540001400800,
  0xc080403328200823000000000000000000000000000000040000000000000000000000400080000098840a4200b000005004286a44224804303e08405a2204004084304040880000bc9e3e42d2b2140050843a6ad622ea05703e2a467aba4c00c08430c040883400fd9e3ec6d2bbf400f4847a6ad622eb05f0be2ece7ebacc80cc847cc24c88bc4202401b01b00822004801002540001400800,
  0xc080401328200813878205130000000000000000000000000000000100000000000000000000000000000000120494e460b01c01720c124018881201400e84e4989a0401420e94c04822000097b6b6ecf0fafe01fe2e7a6afa887a8578be8cecfefa6e016e2ed7c16a22d60803301501500832004801002540001400800,
  0xc0804043b6803613000000000000000000000000000000000000000000000000000000010000000400000000100000001000020000000800000000000020000000000001008000049004a04e10ba52005ca4124258005a001006a4c018ba040048a6304148a21404b004b2cedbba5e005ca63a4a58007a003026a6c69aba4c004ca6344148aa3424f416b6cedbfadec07fe77a4afc007a21babea6ee9bfa4c804da6b4c168aaf42402501c01c00892004801002540001400800,
  0xc0804033000000000000000000000000000000040000000000000000000000010000000050845040949812001284146a18223c053c2c4040203a0000028442c128884200d0bed6e2dcfa1e003a847e6abc227c057ebcc4eab0fa0e002e84d2c12c88d200013014014008a2004801002540001400800,
  0xc080401368482013362412134840081318100813858104132420041312100213818001130302011376bedcee76fadc00fe36feccdc50dc00babee0eebafae0000e0a0e00e0a0e0000a101001000242004001002800001400800,
  0xc08040134840081318100813242004131210021307050213000000000000000010000000000000000000000000000000200000000000000014b05eaca000420054945c4cf47a76003abe426e227a4200a4a0a40002024200febefeeefefafe00dc9cdcccfefafe01babe5aeebafa4a11a4a4a4114a0b4b6406301801800252004001002800001400800,
  0xc080401348400813181008132420041306050323001000000000000000000000100006000006000000000000000000000000000076befee876baa600dc14dcccde72fe00eebe86eed6fa8600682868008082860005200e00e00272004001002800001400800,
  0xc08040133828101324200413060503139ebed4eefeb2dc00d614feccdc72dc00b2be60eebafa6800862886006882680004100f00f002f2004001002800001400800,
  0x3830282018100817c080402330281813382810133020101348400813242004130000000088180000000000000000000000000000100000000000008000000000d496a0a098f8440056162000541000015016088010d80800000000a284800000debef6e6dcf876015616226474580c0150b6aac494d80800460280a2c4804810debef6eedcfa7601561e7e667c787e8152beaae694f8ec01c622eeaacc88cc10debef6eefcfa76017e1e7e667c787eb572bebaee9cfaef01ef22efabee88ef10debeffeefcfa7efd7ebe7f667ef87ef772bfbaeedcfafffbefb3efffefe9effe07602e02e00022004011002800001400800,
  0x3830282018100817c0804033302818133020101348400823282008131810081324200423121002234000400040000000001400000000000040140004001000000000000000000000549c440450302000549440044090000054b4004c005008000080008000000000549c560edc32e000549c460652bac00154b4a04e0272880140a002aa0202801454be762efe32f401d49c5e467efae00154beaa4e0a7a8801c0a06aaa62028814dcbe76eefefafe01fe9c7e66fefafc01f5beaeee1afaeb01eaa0ebab6b0be914dcbe76eefefafe15fe9cfe66fefafe37f5bebeee1efaff55eaa0ebabeb0beb1efcbeffeefffafffffefcfeeefefafefffdfffeeefefaffffffbdebbbebafebfe09702902900052004011002800001400800,
  0xc080401330201013060402138000000000100000000000000010000000000000001000000000000000000000fcbad6aad6fa7e015e942a443cd05c095096abe628f288014ea2aaa26c00cc00fcbef7eedefa7e097e977e667ef17e9d51beabefbefbee51eeabefbbee15ee5c03301501500082004011002800001400800,
  0xc080403330201023242004230400000000080000000000000000000000080000001000000000000000008000dc3a66805cf84400e41e64067658e600141eccc44258aa00a80088a00208aa10dcba76e2defa7400f61ee666f678e600143ecfee52f8aa94a80688a2a208aa10033017017000a2004011002800001400800,
  0xc0804013302010138783041324200413121002130000000000000000000000000000000000000000000000010000000000000000d0325400dcd82001e0320a6010500001101600e040d0880104020c0204808c00dc3a5460fef86601fe32fa665450a80190beeaee50f88801a60a0eaa04808c04dcbe76eefefafe01fe36fe66fe51fe01b1bffbee57fbee05ae0aaeea2ea1af9405401e01e000c2004011002800001400800,
  0xc08040133020101324200413121002130000000000000000000000000000000000000000400000010000000000000010d8b88002547244016298200074da6201009c884c4010a0010600848084000c10debef8ead47a5601769c704276fa7601029cc9ced45aaa012e80aca8ac00ae14febefeeedcfa7621769c766676fa76011abffbeff5faee01afa0afabae0aaf5604401e01e000d2004011002800001400800,
  0xc080401348400813282008130604021300080000000000000000000000000000001000000000800140000000000000007cbe66225c9ad4017c3c66661a5ab20950becc4c10daa201640080aa46aa8010fcbe7eeedefaf6017e3cf6667e5af60951bfeeeebefaab01ee01ababeeaaabd404301801800102004011002800001400800]

private theorem passed2_1 : rows2_1.all verify = true := by decide +kernel

private def rows2_2 : List ℕ := [
  0xc08040134840081328200813242004139cb21408d6d24400f690204476d20001109c08881052400108884c0820004c10fcbef6eedefa7e01f6b47e66f6d26e839cbeaaee72faef11aa88efabaa22ee1004201801800122004011002800001400800,
  0xc0804013484008132820081387830413242004131000000000000000000000000000000010000000141000010000000000000000d4be422eee725400fe9c420644fa6201909c884a145aea01a480c8aa0400e004dcbefeeefefa7601fe9c7666fefa7601b0bfeeee5efbeb01aea0ebaaae0aea1405301a01a00142004011002800001400800,
  0xc080401348400813282008132420041300000000000000000000000000000000000000000000000000000000000000041810400044c800001232602400500800000c004014d000000000000000000014deba6424dcf842003632ea664450ca01109e0ae494f888010e08c0aa84808814febe76e6dcfafe017636ee667651fe011abeaeeef4faeb01ae0aeaaaafa1ea1404401a01a00152004011002800001400800,
  0xc080401338201813060402130000000000000000000000002000000000040000000000010000000000000000d6b61008fcb24401663c3a44765a4c0196bcab6e50d848018000c4aa80aa4c54debef6eefcfa7e01f63c7e66f65a7e09bebfabee51faee01aa00eeababaaefd403301901900182004011002800001400800,
  0xc08040133820181324200413441c22001c1a54000094224210d2b201109c444c10f2a001448000284c000000debe7eeefcfaf6017eb4f6667ed2f6c972beffee9cfaaa01eec8aaabee22aa90032015015001a2004011002800001400800,
  0xc0804013382018138783041300000000000000000000000000000000000000000000000100000000000000000080000000000000000400000000000010000000004000010000000000000000ee9c5446d4fa0601629cb64676da8c0154bc2a0eb07a8801408024aae2000c00febe766edcfafe01769cfe6676fafe015cbfebeeb1fabe11ebb0aeebea0a8e54034018018001c2004011002800001400800,
  0xc080402338201813242004230000000000000000000000000000000040000000000004000000000000000000c8327600d8f86600cc3622647a50320054ae888400d88400480a8a2248808404cc3efeaedafa7600ec363666fe50360054be8aa401faae01c80a8eaac8a0a414033017017001d2004011002800001400800,
  0xc08040236848201348400813181008132420041312100213060402130000000000002000000200000000080000000000100000010000040000000000483e4626581a34016096642452181c0150bc08c470d0000144a84c8020800000debe76eedefa7e01f696f6665e5a7e8150bc88e6f0da284144a8cca3a08b2800debe7eeedefa7e01f696f6667e5a7e83fabeaaeefbfaaa41eeaaefafaabbaa14debe7eeedefa7f7df696f6e67eda7fffffffebeffffbbbd5ffbfffffebffafd407502102100212004011002800001400800,
  0xc080401368482013484008131810081324200413000000000000000000000000000000010000000000000000000000000000000000000000000000000020000000200001000000000000000000000000000000005c181240645a1001a4b400006670020110b40e0600120c018280028244004000fcbe524e7cfa5001f6b4626676786a0194becec614fa4c0182880a8b64884c10fcbe7eeefcfa7c01f6b4f6667e787e939cbeefee9cfaee01aa88aaabef89ee10fcbe7feefcfa7f59f6b6f6e67e787efb9dbfffee9dfbee15badcaaabefd9efdc05602502500222004011002800001400800,
  0xc0804013684820134840081318100813242004130008400000000000081200002002000000100000000000000000000000000000dc9a6460dcf844015e1e424676d2a209349ee4ec04f8c401a802a8a84c20c400debef6eedefaf6017e1e7e66f6d2f6a936beeeee34faee15aa22aaabee23ef1005301901900232004011002800001400800,
  0xc080402368482013484008131810081324200413121002130000000000000000000000000000000010000000000000000400000000000000143650044410400014145004c4b24000101e8044005040000400008a0000400076b6f0a4c490c00174367024eebae001189eeac408d8c8010e0a80abc809c014f6bef4a4f4bae00176367464fefae0011abeeaee18d8c8418e0a8cabc809c814febef6e6fefafc0176367464fefafe011abeeaee18daea41ae0aaeabca09e854febefeeefefafe1576367666fefafe151abeeaee1bfaea55ae1eafabea0bea54febffeeefefafef576377666fefafef71bffffef5bfbefddaf5eefbfff1ffbde06703403400252004011002800001400800,
  0xc0804013181008130000000000000000000000000000000100000000000000000000000000000000d4bed682d8dad40176142666fad8a20174be8286547880016028022304298400dcbefeeedcfafe0176147666fed8fe537cbeafee7cfaae01ea38eaabaf29af5402301901900262004011002800001400800,
  0xc0804013684820134840081318100813878304132420041300000000000000000000000000000000000000000010000100000000000000004c98046858f8340062be2c6050501400049c8804149a08014080880000808c40dcbc646c7efa7401febeee6654727401d49c8c6e56faac01c880c8ab8e82ae40fcbe76eefefa7601febefe6676727621d6beafeed6faae01ca82eaabae82ae54febe76eefffb76d9febefe6e767376fbd7bfefefd7fbbf5dea93ebfbffc3afdc06502602600272004011002800001400800,
  0xc08040133828101324200413121002130604021300000000000000000000000000000000000000000000000100000000000000001000000000004001020000002000000100000000000000010000000000000000fc927000d41244011e12020066582201149ea88a04128c01280a000b44024000fcbaf4eafcdad4017e121a407658e201149eaeee14dace01288aa8abcc0ac400fcbef4eefcfaf6017e967e66f65af68314beeeee14daee01aaaaababee8bce50fdbff7eefcfaf6517eb77e66f67bf6df15bfeeef54fbeeddefaeabfbffebef5c05602602600292004011002800001400800,
  0xc080401338281013242004130000000000000000000400000000000000000000000000010000040100000000dcb43602deb23601769426647418a401503c804c52788a014488440b02888a10debef6eedefaf6017eb47e66f678f6a172beaaee72faaa11ef88efabaa89aa14033019019002a2004011002800001400800,
  0xc080401338281013242004130000000000000000000400000000000000000000000000010000000000000000d81e4424fc326c01721c020652901a01d09600e4d8d0a8014402cca12023a810fcbe7eeefcfa7e01f61ef6665ed27e0bd89eaaeed8faaa01ee22efabaa23aa14033018018002b2004011002800001400800,
  0xc08040133828101387830413242004131210021300000000000000000000000000000001000000000000000100000000000000005ab0440058f04401529822407a50aa0144be0a0a14f008014080e0a1002080047ebefeeadefadc01569c76667e50fe015ebeaaee5cfa8e016aa0eaa38ca1ac14febeffeefefafe01769c7666fed1feff5fbfaeef5efbae19fbb1ebbfafe5afd405401c01c002c2004011002800001400800,
  0xc080401338281013242004130000000000000000000000000000000000000000000000010000000000000000c008000050000400001000001000000140100000140000010000000100000010dcba46aad49a7601e036aa6274fa1401449c88a45458a4014002880b20008e10dcbe76eadcda7601fe36fa6676fa7601d4beaceef4daae01e80acaabae08ae14dcbe76eedcfa7699fe3efe6676fb7673f5bfeeeff5fabef5eb4eebbfee0baf5c03501e01e002d2004011002800001400800,
  0xc080401338281013242004130000000000000000000000000000000000000000000000010000000100000000f6be5484f6f87601d614ea2656d8460110bec2c410d8ca0104280ca9c2096850febe76eefefa7601fe14fe6676d8762792beeaee92fbea05af3cafbbee29ee5c033015015002e2004011002800001400800,
  0xc0804013382810138783041324200413000000000000000000000000000000000000000000000001000000000000000000000000000200000000000000000000100000040000000104000000000000005c8650224c324001548610046c320001101468441050c80104000083080080005c9e76265cf2cc0174be50447e72aa01109ce86c1872e8012e8082a3c8038040dcbefeeedcfafe0176be7644fe72ee0138beeaee18faea01ae828eabea83ca50dcbefeeedcfafe0576be7666fe73fe8d39befeee79fbee55af93afebeb83ebdc046027027002f2004011002800001400800,
  0x3830282018100817c08040333020101348400813818001330000000000005400008000200008000000000000000000000080002000080000c21632460e525400c09430640c580001821622460a525400c08030200c080000c2be32ee0efafc00fc94fc64fc585401c2be32ee0efafd00e880b820ac080000d6be76ee5efaff00fcbcfcecfcf854a9c2be32ee0efaff54fce8fcb8fcac54a805401c01c00062004041002800001400800,
  0x3830282018100817c0804033302818133820181338281013302010234840081300100000001000000000000000000001000000000000100000000000000000000a1c882880d04400020e286c00401001080888a0828054000000a0a0028210001e1eb8ecd0da44014e1e6c6c46505481489eb8ec86d254000200a0a0828210089e9eb8ecf2da64015e1e6c6c5e7254916a9eb8ec8eda74018222a0a082825408de9efcecf6fa6e017e1e7c6c7e725e916abeb8ec8edaf701f622f4a0f682d708debefceef6fa6e557e3e7e6c7e727ef56abeb8ee8efaf701f723f7e4f7a3f738febefceffefafeff7e3f7f6f7efb7efffebefceefefafffff7bff7e7f7f3f7fe07702b02b00072004041002800001400800,
  0xc080401330201013debe5eeef6fafc01fc36fc6cfc5afc81aabefbee4efab401b40bb4a1b4aab40402101101100092004041002800001400800,
  0xc080401330201013363006131210021300000000000000000000000000000001000000000000000000000000000000006a0aa2ee060a5401581628441c5a7c0102822beea2821001c082a0008402f400fe9efeeed6fa7c017c967c6c7cfa7c014abebbeeaedaf501f5aaf4a0f50af454043017017000d2004041002800001400800,
  0xc080402330201023818001230000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000800020000080000000082000081001000010200110800000100830000c06544ec0ca30004e844c644e486e010c9e45c6c0522001928090209208b2005eae54ced6ca74007eb45e6c7ed87e010e9e55cec2fa3001b28992a0b229b200debefceefefa7e017eb47e6c7ed87e45aebefdeecafab211b28db2e5b269b244036021021000e2004041002800001400800,
  0xc0804013302010131000000010000000000200000000000000001100000000001000000010021000540e466456c21800c40e446c4c42ec01061e576440d28001900210a01882b800f6be5eeedef2fc01ec1efc6cec72fc818e3ed7ee6afaa811b823b8a1b883b808023017017000f2004041002800001400800,
  0xc0804013484008132820081381800113030201130000000000000001000200040000000000000004000040008000000000000000d6962cec0ec2f00176166c6c4a5afc0102be3ece8ed2f001b60a7080888ad000f6be7eeedefafc017e36fcec7e5afc0b0ebebfeeeefaf101be0ff0e1beaaf04405301901900102004041002800001400800,
  0xc080402348400813282008130000000000000000000000000000000000000000000000000000000000000004128e286866d25200988c48645cf00001aa8a100446d2520090a030a0040052049e9e3c6ef6f25a00dc9c7e6cfcf04281aa9eb46e46fa7b00b4a0faa034025a0403301401400112004041002800001400800,
  0xc08040134840081328200813878106138180011303020113000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000100000000000000000004444400401000000044440000740000040000004000010000000000003000821e7c4e0ada300182166c6c0afa7c01c29ef4c60ed23001d2aaa0a01e02b000d6befeeefefa7c01fe967c6cfefa7d81eabeffef0efab001feaab0a0fe0ab04cd6bffeeefefbfd11fe977c6cfefb7dc7eabeffef0efafd01ffaeb0a1ff4ab15e06602302300142004041002800001400800,
  0xc080403348400813282008230000000000000000000000000000000000000000000000000000000000000044181a002010920a00583c446c14500a00400e542084c28200400000a084a082445ebe6c2ad6da3a00783c6e6c14500a004a9ef4a286faa2005400a2a0f4a09244febe6ceed6faba007c3c7eec5c585e774abef4eeaefaab00d580a2a8f5a0926603401a01a00152004041002800001400800,
  0xc080401348400813282008138180011300000000000000010004002000400000000000000000000000000020000000000e1e1028c0d04401541e30285e5200010c1c00e4c2d21000820274a0008244008e1e38ecc2f2cc015e1e386c5e5218010e3ea0eccad2dc019202f4a09282c400debe7eeff6faec017e1efc6c7e72fc232ebeb2eecafafd11b263fce5b287fc3204402002000162004041002800001400800,
  0xc08040234840081328200813e01610220652020044941a6464d8008106160066685257002088922000080008f6befceededa6600fc947e6cfcd856818e9eb8ee6afa7700b888f6a0b808561803201601600172004041002800001400800,
  0xc08040133820181381800113400c9046f2880c004812546cb05a3201c01e90e400920e0140029000b08a0000debefceef6fa7e01fc367e6dfc5a7e03eebff1ee0afabf01f10fbee1f1aabe0e03201401400182004041002800001400800,
  0xc0804023382018130000000000000000000000000800000000000000000000000000002000000000422a50420a723400428c186c0af09c00460e73440afa340052a000a01a00a40446be56ce9ef2fc006e9c5c6c1ef0dc8146befbce8afab400faa034a0da00b44402301601600192004041002800001400800,
  0xc080401338201813878106130302011300000000000000000000000000000000000000000000000000001000000000006e1e004ec65200017c16384c54da00010e1600c6e2d20001008af480a0020000fe1e10eed6da7e017c96fc6c7cfa2a010e9f10eeead3f601b0aafca1b00af644febe7ceed6fafe017c96ff6c7cfafe830ebff5eeeafbff01b1aaffa1b10afe4e04401f01f001c2004041002800001400800,
  0xc0804033382018230000000000000000001000000010000000000000000000000000000000000000820e380002424400063c106c4a5044000216a0440ad25400820010a002a04444823eba440af27400ce3c186c4e506c00863eab444af27400920090a09aa0e44486bebaeecafa7c01de3c186c5e506c648ebebbee4afaf4009200d4a09aa0f46402401e01e001d2004041002800001400800,
  0xc080401338201813818001130000000000000000000000000000000100000000000000000000000000000000c00eccec0eca1a01381e446cb0527401c29eddec0cd282017c0200a0f4823000f6befceedefa7e01fc1e7e6cfc727e03cabefdee2efab201fc62b2a1fc86b212033018018001e2004041002800001400800,
  0xc08040633820183300006600000020001280446412880000401066000410200052880020160800000216664e20d2b0001294446c1ad84c01601e768206522800d28800a016089000069e66ce60f2fc005a94646c1ed8ec01603e76ce06daa800d68830a0d608b8000ebe67cee0fafc015a94646c1ed8ec0168be77ce86fab801d68830a0d608b800eebf67ceeefbfc035e94746d5ed8eca1eabe77ceaefab803d6d830e4d61cb92802502d02d001f2004041002800001400800,
  0xc08040136848201348400813181008130000000000000000000000000000000100000000000000000000000000000000409e966852ca96015c140c6c7ad2680166be046c26f20400f828b08112030000d6befeeed6fafe017c147c6cfed2fedf6ebeb7ee6efab701f8b8f8a9b723967c04301401400232004041002800001400800,
  0xc0804013818001130000000000000000000000000000000100000000000000000000000000000000961e84c648d24c011e1e404c98d870012636b4c604d24c00922230a094207000debefceedefafc017e1e7e6cfcd8fc432ebefdee2efafc41b223b2a1fd29fc0202301901900262004041002800001400800,
  0xc08040136848201318100813000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000001000000000000000000800000000000001698684a065240013c14086c024208018898126c82e246008888180090825000f69e7a6e36f27601fcb47c6c6e724e018e9c76ee86fa5601b88898a1f683d408f6be7eeef6fa7e01fcb4fc6c7e737edb8ebef7ee8efaf741b889b8a1f7c3f6de03502002000272004041002800001400800,
  0xc0804013382810130000000000000000000000000000000100000000000000000000000100000000420e244a5602a4010a18084858507801428e204a460214010280300100aa100076befceef6dafc015a9c7e6cfc58fc814ebeb4ee4ed2b401faa0faa194abb40402301601600292004041002800001400800,
  0xc0804013382810130000000000000000000000000000000000000000000000000000000000800000140e70cc06c842015c0e502ce65806012a1e72c4221a72011c801001c088c040d6befeeed6faee017cbe7c6cfe78f6012abef2ee2afaf201bd809ca1f089f040023018018002a2004041002800001400800,
  0xc0804033382810130000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000040000000000004006ae0024ae0268008a14582404d21400829ed00682825800062014a1a0027040aebe78eceef27c00de147c6c5cd25400829ed8e68ad27800962816a1f022f048024015015002b2004041002800001400800,
  0xc0804023382810231210021300000000000000000000000000000000000000000000000000000000000000400010000000000000001800000008000100140000000000000000000100000040021e100a4402500000182008001a000182160000820244000200000190023040821e106ac60a540092183828087a4801821e846ea6024401820000a1d00af040969e50eed6ca7c019a3c7c6c4c7a7c01a2beb4eea64264018a00aaa1f00af044d6be7ceed6fa7c01fe3cfe6c7cfa7c01aebef4eea6daf401ba00baa1f40af444d6bffceed7fb7c8bfebfff6d7cfb7c7daebff6eeeefaf5e7bb91bba5f40bf4ce037028028002d2004041002800001400800,
  0xc0804023382810238180012300000000000000000000000000000000000000000000000000000001000000000000000000800000000000000008000040000004008000000000002100000000002e1624e2c83600800e1c0440084400c21e0004c2983201400014a120082000c4be56ece6f87601d41edc6c4ed85e00c2be108cc2d8b201f422f4a1b208b000f6be7eeefefa7e41fc1efc6c7edc7e8bcabeb2eecafab241fc63fca1ba29b24603501f01f002e2004041002800001400800,
  0xc0804043382810230000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000010000000002880000080200000010002004200000480010000840900000801001000200000a8c84464a42a80006b42664146234004a8e10064872b8000480b421180210004a8ed46edee2bc0046b476645c7274014a9e906e4a72b800d688f4a19802b0084e8ef46edee2fc025eb476647c7274896a9eb06e6af2b882d688f6a1b882b08c026020020002f2004041002800001400800,
  0xc0804013302010130000000008000000000000400000000200080000000000010000000000800000e00ef0ecce427e012a1c5c405ed076038a9e49ec40d21001b009b0a194a2b400f6befceedefa7e017e9c7e6c7ef07e43aabefbee4efab401b50bb4a1b4abb40402301801800892004041002800001400800,
  0xc08040333020102300000400004000002002000400000000000411c0000000000080100000008002648a1cecc6c25400740e7c4c88723c000e1e5dc6ca723000b28810a09228b202f68e7ceedefafc88fc0e7c4ccc72fc8e2ebe7de6caf2b803b2c8b0a0922ab212023015015008e2004041002800001400800,
  0xc080401348400813282008130000000000000000000000000000000000000000000000000000000000000004120200084c82000110065040041a4001820200000c52c000102010a00000000456be584eceda80013636584c7e5a5803aa3e30ce4edaf80094a0f2a18400b004f6be7eeedefaf4017e36fc6c7e7afc07aabef4ee4efafb01b4a0fba9b400fa8403401d01d00912004041002800001400800,
  0xc080401348400813282008130000000000000000000000000000000000000000000004000000000000000000b4165060ca9a00001014086c88d00c010e02004cc29254000222300000824402f63e7468ceda00019c347c6c9cd84c812e3e12eec2da5401b2227c20b2824402f6befceedefa7e01fcb47e6cfcd96e8d2ebeb2eecadafd05b223fca9b292fc4603401f01f00962004041002800001400800,
  0xc080401338201813030201130000000000000000000000000000000100000000000000010000000000000000421c06c49a723001408c0c6c7ad08401c61e70e402120601400832009082a000c63e0ecede7270016e9c7c6c7ef08c01ee9e70ee0ad29e01400ab681d0a2b004f6be7eeedffafc037e9cfc6c7ef0fcc1eebff1ee0afabe01f10abea1f1aabe0e03402302300982004041002800001400800,
  0xc08040133820181300000000000000000000000000000000000000000000000000000000000000044028044010c80c0040162008005274010012800082da140188a000a092000404ceaed4ee52da5e014836746c785a76034ebef94eaadab401caa090a0b2001404debef4eef6fa7e01fc367e6cfc7a7e0f4ebefbeeaafab401fbe0b4a1fa41b42402401e01e00992004041002800001400800,
  0xc08040133820181303020113460ab844c6d24000163c104ca8504001061e006ac09214019002b0a080024004d6befeeefefa7c01fe3c7c6cfe507c090ebe31eeeafafe05b1abfea5b00bfe56032015015009c2004041002800001400800,
  0xc0804013382018130a22200e04c2f4014814046c0e8810010016542802d080015822000010821000cebe7eeef6dafc017eb4fc6d7ed8fcc1cabefdee2efab201fca2b2a1fc86b216022014014009e2004041002800001400800,
  0xc080401368482013181008130000000000000001000000000000000000000000000000000000000000000000c69e3ac6c4d25001f834506c0e524c012e9edcc604d24c0092201280fc285000f6be7eeef6fa7e01fcb6fc6d7e735ec92ebefcee2efadc01b2a3b2a1fc29fc0a03301901900a62004041002800001400800,
  0xc0804013382810131210021300000000000000000000000008000001000000000000000000000001008000004a9e58ea5ed05e01402460640e502e034abe80ea46d294019aa0b8a110a29000debe7eeedefa7e01fc36fc6c7e707e834ebeb4ee4efab401faa0faa194aab41403301901900a92004041002800001400800,
  0xc0804033382810230000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000008000000000000000802000208010000000042400824400000210000a12400000821020008040422e9e30ccbeca7c00ae147c6c44d24400029e52ec2a9272008c821421b080f042eebe78eefeca7c00fe147c6c6cd244000abed2ee2ad272009c829421f08af04202501a01a00aa2004041002800001400800,
  0xc080401338281013030201131202000000000001820800440000000002001040024000008000000002000000d6be58eed6f274019e3c3a6c5cfa7c010ebefee406f27c0180a0a001be80b840d6be7ceed6fa7c01fe3cfe6d7cfb7c110ebffeee0efafe45b1aab0e1ffa1fec603301801800ac2004041002800001400800,
  0xc08040433828102300000000000000000000000000000000400000000000000000000000000000000a108c000a4a8c004e34442c4070200042321066c240b00040229421000880020e3c9c0e1eca9c004e344c2ce072f400c23eb06ecadab200c422d421922890024ebedceedeeadc004e344cacfc72f4a0ca3eb0eecafbb201d432fc319228921202401d01d00ae2004041002800001400800,
  0xc08040333828102300000000000000000000000000000000000000000000000000000001000000000000000000002000000c00200000000040000000000010000000040100002000421e66ec62e26600c41e44681e581c024a9e10846ad23800d68096a13082b008e6be66eef6fa7e00d41efc6c1e585e1a6a9eb0ec6af2b801d688f6a1b082b02802401601600af2004041002800001400800,
  0x10000000000400401000400000002000100000000000000006ebede6ef6fafc01deb4fc66ded2fc81efbe72eeaafa9c0172889cab72229c1000201001000122004091002800001400800]

private theorem passed2_2 : rows2_2.all verify = true := by decide +kernel

private def rows2_3 : List ℕ := [
  0xc0804023242004132002284000500400c006840088180401c0260040a80804010022142200001400e63efce67afade01c40ede66dc78de09e7be50e2aafa3601c82216a2d888360002201101100132004091002800001400800,
  0xc080401324200413e226cc8064f2ba000c36de64d4505e00c9be54e0ac7a0a00d40a18aad4a01a0402100c00c00152004091002800001400800,
  0xc0804013242004130000000000000000000000000000000000000000000000000000000000000040028cb820268248018614106476424c0188be002082e21001800054a200024c40febefe6e76facc01fe14dc66fe72dc01afbe93eeeafa5d0192297cab92867c5002301301300162004091002800001400800,
  0xc080401376bedcee76fadc01fe36fe66dcfadc01aebef4eeaefaf4011a0a1aabf40bf414011010010002d2004091002800001400800,
  0xc080403324200423000022000200a20000104400880080008020000482200000102054280021004064beee0466a8a600cc144c26ccc8dc00eabe1006caea1000542854ab9229925066befe2666eafe01dc14dc66dec8de01eabe10aeeafa9201542855ab92299270023017017002e2004091002800001400800,
  0xc08040330000000000000000000000200000000000000000040000000000000000000000549844a834f00200029c526c30f0d280531e4444347a8a004ea0aaa14c008a0456ba76ae7cfade01329cd66cf6f0da807b3e466cb4faaa004eb0aaa54e40aa04013016016001120040c1002800001400800,
  0xc08040430000000000000000000000000000000000100000000000000000000000000000321812002000440082148228b47802001436820c70c04000022846a100084640f63cd28078b046009614926cb478d600143e8aec78d2460002284ea102884e40febcdeee7cfa5640be94966cfef8d68037bf8aecf8fa46010228eee18a886ec801401b01b001320040c1002800001400800,
  0xc08040333a38008054b05a00803c9a6c04500a00901e060014f04000820042a18ea042443e3e52ec74fa7a00963cfe6c9450fa00b33e8eecf4fa4a00ae004aa1aea04244012015015001520040c1002800001400800,
  0xc08040338180012300000000000000000000000000000000000000000000000000000001000000000000002000000000000000000010000010000000200000004000002100020400549ed02830921e00001e9e2cf072de00f536c06c30f20c00c8200ea1c8020e00fcbef6ec72fa1e00401ede6cf672de00f5bec86cb2fa0c01c8222ea1c8822e00024018018001620040c1002800001400800,
  0xc08040530000040000004000009000401000040031000000000000004000000140080000622616281052d40000b492649a9806807530084618f0060042888e214a08840066b69e6ed8faf40050b4b664dad8b68077bc486eb8f0860062888e216a08860866bede6efcfaf40252b4b66ddad8b68077be6a6eb8fa8e0063a88ee56a588e0801401f01f001720040c1002800001400800,
  0xc080402381800123000000000000000000000000000000000000000000000000000000010001000036aa74a8348062001e1c162cd618c20032bec2c412f8c2000e200c2148294a0076bef4ec76f8f601de1ede6cd6d8d600b2bed2ecf2f8c2010e224ea1cc29ca00023016016002e20040c1002800001400800,
  0xc080404310840804000240005030002404200200101048641070480006800481200342009c941e26bc825c00d234522cc432ca80903c486cb0724a0006800ea1688342009cbede2efcf25e00f6b4f62cd672ce80b8be6a6cb8f26a058e880ea16a836a0801301b01b002f20040c1002800001400800,
  0xc080403300000000000000000010000000000000001000000000000000000001000000407c1c36a0781044002814922c6878c2001c9e02a6f07ac0000882c6a10002ce407cbebeea7cbac601fe14d66cfe78d6003d9e02e6f1fac6002882cee12822cec2013014014009220040c1002800001400800,
  0xc0804033000000000000000000000000000000000000000000000000000000010000040058320e2c58d23400c0b4866ccad826805536884c12d02c0048220e214a8226007cb69eecf8daf401d8b4f66cdad8f680f5b6c86eb2fa2e014a262ea1ca822e00013017017009620040c1002800001400800,
  0xc080403300000000000000000000000000000000000000000000000000000001000000006098d26054f20c00001e966c26709e00f59c00e6b070060040880ea16a008c00f89af6e47efade05f61ede6cf672de02f5bc62eeb9f88e016a988ea16a698e08013017017009720040c1002800001400800,
  0xc0804033000000000000000000000000000000000000000000000000000000010001000094201802dc2048009434542c8430c2001234426410d0c20006200e2148294800dcbe5eeedcfa5a00f634f62cde30ce80b2fecaeeb2faca400e600e61c869c84201301301300ae20040c1002800001400800,
  0xc080401336241213484008238180012300000000000000000800800020000000200008008000000000000000000000007ebedeeef6fafc00dc1ef4c67c725400b0be2ceec8fa54002e22ca0ab282fc0004200e00e00362004241002800001400800,
  0xc080402348400823a0b4920214702000f0b4128228d00080a02006466828440004084a0a28286408f4b6d6dedef86701f6b4dec67cd845a0b0bc8ece6a7a54108e884a0a3828763802201201200372004241002800001400800,
  0xc0804013362412130000000000000001000000000000000000000000000000000000000000000000000000000000000100000000000000010000000000000001000000000000000062a0c60a1022b40110b4668204d07001542662c60068300100080e0a7628380076b6c6ce16fafc01dab466c65ed8fc81d7be62ce8e7ab80142880e0a7728b8087ebedeeef7fafc09dfb5f6c67ed9fcc5f7bf6aee8efbb8c56ad88e4ff73cb81802501b01b003f2004241002800001400800,
  0xc0804013000000000000000000800000000000010000000000000001000000000000100066b0ceee9648140164b442c6d8d0708175b4624e0efa100102886a0a182877087ebedeeef6fafc01f6b4dec6fcd87e83f7be6aee8efab8018e896b4ab829f71c01301801800772004241002800001400800,
  0xe0c0a08060402017c0a06013e0806013e0a04013c0804013e0c02013a08020136040201384800413000000000000000000000000010000000000000000000000000000000000010090005000500030003000900001000010100030001000900010005000e000011098ae564054ce3a20326e9c800f0e00f0184e36a0142e9ac0128e5c60eeee0110b8ee7e4ed4eebe2e72eede8eefeeeefedeeef6a17eeefac1beeefc61eeee0110b9ef7e5fd5efbe3f73efde9fffeefefedeeef7b17eeefbd1beeefd71feef111009502202200801004400302200201100800,
  0x10000000000000000000000000000000100001000000010001000000010001001100000001000000100001000000000010000b4efdeee7e257e4f7feebeeede4fde8edeefb4eefacbfaa1beee7feef1a1f16000301101100801004400302040201200800,
  0x9490848014100417e0c0a08060402017c0a06013e0806013e0a04013c0804013e0c02013a0802013604020139084141394801413948410139080101394900413848004131410041310001000000000001000100000000000100010000000000010001000000000009800980054015400324432445401540098009800540154003244324454015400b8ab9aaa7685762f32eebaeedcabdcaa9aabb8aa766b76c1baee32eedc01dc00b8efdeef7ec57e6f72eebeeedeefdeeedeefb8eff66ff6c5beee72eefc01fc00bbefffef7eff7efffbefbfeedeffdefeffefbbeff6fff6ffbfeffbeefcbbfcba10502002000801004400302080201200800,
  0x1000000000000000000000000000000010000000000000000000000000000000100000000000000000000000000000001000010001000100010000000000000010000100010001000100000000000000100001000100010001000000000000001000010001000100010000000000000010000d8ee7eeebe24be4ee2eeeeeeee4fee8e7eeed8eef6caf6a0eeeee2ee0ca10c6000500e00e008010044003020c0201200800,
  0xe0c0a08060402017c0a06013e0a04013c08040132820081384800413000000000000000010000000100000100000000000000000000001000000011010001000100010001000000010000010100010001000100010000100100001109828140272283a023242ee2c5c42003c900454c05604b8c03080c3009c800110b8ea562e7e28ba2e726eeeefde422cfe9cc6d4ec76c6fad0b2acefc2dcac0110b8ee7fff7e28bf3f72eeeeefde42eefedeeed5fff6c6fbd1beeeefeefcac0110b8ee7fff7eebbf3f72eeeeefde6feeffdeeed5fff6c6fbfdbeeeefeffcad01d206602702700801004400302100201200800,
  0x9490848014100417e0c0a08060402017c0a06013e0806013e0a04013c0804013e0c02013a08020136040201390841413948014139484101390801013181008139490041384800413141004130000000000000000000000000001000000000000000000000000000000000000100010001000100010001000000100001000100010001000100010000001000010aa10aa3a083a08ba00ba00aa23aa2210aa10aab280b280ba00ba008901890054ee54ee7e097e4cfeeefeeeee63ee2654ee54eef6c5f680feeefeeecd05cd40f5ef5fee7e4d7e6effefffeefe67feee5feff5eef6e7f6c4ffefffeeddcddd44ffefffee7fff7fffffefffeefefffefeffefffeef7fff7ffffefffeeddffddfe11601a01a00801004400302220201200800,
  0xe0a040136040201390801013181008130000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000580c580c5024500ee2a6e2a650055084580c580c100a1020e2a6e2a610801000d80c7a0c7e247ecee2a6eaa6df6fdf8e7a0cd80cfacafaa0eaa6e2a6f1abf16004601501500801004400302240201200800,
  0xc0a06013604020138480041310000000000000000000000000000000000000000000100000000000000000005400100074281202c50010005c42002c54009000540418c06400120054800100d4ec90c67e283a2ee7c2b2ac5e4228ef562eb8ea76c6bac0eeee326edcac0100d4ee9fef7e28ba2eefeebaefde52aefffefeb8eeffc6fac0eeeef2effcbc091003402302300801004400302300201200800,
  0xe0c0a08060402017c0a06013e0806013e0a04013c0804013e0c02013a0802013604020132820081318100813141004130000000000000000000000000000000000000000000000000000000000010000100010001000100000000000100010001000100010001000040401000001000010041800340032005000500010001000100412009400980044444544000100009c44984c7624760a54e450eab040ba4036443246dc04dc8ae444ef4400a100aadcec98ee7e6c7e0ad4ee7eeefac1fa6a36e672eede06decafee4ffeea1bbabbafcee9aee7e6d7e2bd4ee7eeefad1fa7b36eefaeede87decbfeeeffeeabbbabbafdffdfff7eff7efffeeefeeefffffbff77ffffffdeffdefffeefffefabbfabba0b702902900011004800302400201200800,
  0xe0c0a08060402017c0a06013e0806013e0a04013c0804023e0c02013a080201360402013141004230000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000010000000000000090009800100016005000540010001a003000320010001c0001000e0000000e009866986016c016a054aa54a01a601ac032cc32c01ca01c600fee0ee00e010e00b8e6dee676ce7ea0d4ea7eeaba6ebec072ecbeecdcaede60efeeeeeeee01ee00b8eedfef7eff7fffd4ee7fefbeffbfff72eebfefdeffdfffefeeeeeffeeffee009601d01d00081004800302400201200800,
  0xe0c0a08060402017c0a06013e0a04013c0804013141004130000000000000000000000000000000000000000000000000100000000000000100010000000000010001000100010001000100000000000010000000001000a984698427600760a10441044b000b00a324c3248dc00dc0aef4ae44a00ab04aa9aeefdeff66ef64b7eeed4efbec4bf6afaee37effc4efccbefeeeeef44bb44ba05401701700091004800302400201200800,
  0xf0e0d0c0b0a09080706050403020101f1810081300000000000000000000000000000000000000000000000000000000010001003a3a3a3b8e8e8e8fd8d8d8d96c6c6c6d56565657e2e2e2e3b4b4b4b501000100baff7e3bceffbe8ff8ffded97cffee6d5efff657e6fffae3b6fffcb5ffff0100fefffefffefffefffefffefffefffefffefffefffefffefffefffefffffffffe02401901900800304400402200201100800,
  0xe0c0a08060402017c0a06013e0806013e0a04013c0804013e0c02013a0802013604020132120011300020000000200800000008001000000000000000000008000000080000001000202000002420080804080800100000000400200800082800000008000400100027e1c1c824eacacf07c8c9c814ccc2ccc5eb2308c6ec2809c5e80b22c6e01023b7f7edcc77fbeacf07cde9cfd7ceeecde7ef7b1ee7efbc1be7efcf27e7e0182bf7ffffdcf7fbfbdfe7fdfbdff7eeffddf7effb1ef7efff1bf7efef3ff7e8fb209501901900801004400402200201100800,
  0xe0c0a08060402017c0a06013e0806013e0a04013c0804013e0c02013a080201360402013f7e0171300000000000000000000000001000000000000000000000000000000000001000002008000020080000000800100000002020200020202800000008000000180125282808242a68082509280a340060096562a008a468280ac54908000448980127e9efcae56b6acda54d6bcf77c6e6cf6567e38ce7ed2e8bc7cb4f8145489a83bfedefcee56bfadda56ffbdff7e6e6cf6567f39ef7ed2e8bf7ef6f856d6aba8fbfffefcef7efffdfb7efffdff7eeffdfe7ffffdef7ffbfdff7ffffdfffeebfc09601e01e00801004400402200201110800,
  0xe0c0a08060402017c0a06013e0806013e0a04013c0804013e0c02013a080201360402013f7e0171321200113000000000000000000000000000000000002000000020000000000000000000000000000000000000000008001000000000200000002008000000000000001001a085e100e04fba0f8401e905d4c0a2052463a30cb4a12801a0cd0b0320049003ebafed48e26ffecfc709edcfd6c2ee4d6763afceb6ab6c4be3ef0f432a2cdccfefaffdd8f76ffedfc729fddfd7eeeecd777bafceb7af7cdff7ef0feb2f2cdcefffefffdaf7efffdfeffbffdff7feffdf77fbffdeffff7fdff7ef6feb7feeffe0a601f01f00801004400402200201120800,
  0xe0c0a08060402017c0a06013e0806013e0a04013c0804013e0c02013a08020136040201300000000000000000000000001000000000000000000000000000000000001000000000000000000000000000100000000000000000000000000000000000100000000000000000000000000010000000000000000000000000000000000010002120244820282e0805080a401400000025a0220824a8284801880c000080164321a1e64861aaae49258bee4a7588a649e5ab264aa5a86e4bc1890e408182564be7ade7da65efeedd658befdff7cae6dfe5eb275ea7a9ee5be7cfaf59a58e764fe7bfeffbedffeeffedbbefdff7efeedfe5fbef7fefbfee7fefffef5be5bffe408701901900801004400402200201130800,
  0xe0c0a08060402017c0a06013e0806013e0a04013c0804013b8902813e0c02013a080201360402013b8a0181390801013282008131810081300400000000000000000000000000080004000000042000000000000000000000040404000000000200008008040808840400040424242000800200000000020266eceec2e662e1cad6eaeacce5dce8cce6e26ecea4bea20ae6eadaca121a1a0367edffcfe76feddfd7ebefcdeddde9cdf7e36fcfb5bfb33be7efdfcf333f3f0be7efffcfefefeffff7ebefcdeffdedcff7ebefcfb7bfbbfbe7efffcf3fff3f20d501a01a00801004400402040201200800,
  0xe0c0a08060402017c0a06013e0a04013c0804013e0c0201360402013908010130000000000000000000000000001000000000000000200800000000000010000120000000002008090000000004100000000120000420080000090000001000012689a28160216a8b0689228c06dc02c9a681228424242c09268b028948194023a7edefc364636adf07ebefcda6dda2cde7e3afcf26af2c1be7ef0fc9c819c023b7edefc7e6f7eedf07ebffcde6fdeacde7e3bfcf66ff6c5bf7ef0fcfc81fc02bb7edffdfeeffeeff37ebffddf7fdfbddf7ebbfdf7eff7efbf7ef3fdfeebfeaa07602402400801004400402080201200800,
  0xe0c0a08060402017c0a06013e0806013e0a04013c0804013e0c020136040201390801013000000000000000000000000000000000000000000400000000000000000000080000200000000000000004000010000020080000040001000000040001100008212ca10a692a600c05026d08e098e90ca128210a652a6102650c0d00c310c92ca7eeafcbeb6be1cf07e7efcee5dee9cea7ecafcf65af6307e7ef0fc0c310cf2cf7feefdbebfbefdf27efffdefdfeffdee7fcffdff7fffbbff7ef2fdae33aefe08501a01a008010044004020c0201200800,
  0xe0c0a08060402017c0a06013e0806013e0a04013c0804013e0c02013a08020136040201328200813020000000000000000000000004000000000000000000000000000000000000012428000028202008050202088400000040082001042a28000008100800001023a5a80a00a92a2a4d05c2a20de502e289e5682e09256f2809608c1809c1c01023a7eeea41abaaeacf07e3e6cde50ee6cde5ec2fcd656f2c0be5ef5e0fc3c01023b7feeecbebabeadf27e7efcde52ee6cde7ec6fcf656fac1be7efdfcfc7c0382bf7feffdbfffbfadf27ffefcdffbeeedde7ecffdfe7effebff7ffffcfe7fe3c209602b02b00801004400402100201200800,
  0xc0a06013e0806013e0a04013c0804013e0c02013a08020136040201390801013181008130000000000000000000000000000000000000000004000000000000000000000000000000002000800000000000100200000000000400000000000000000008010000000020a020800281028802180a000001000424242001028002880008080925296901e4a1e2c14781038a263a2a896529290d666d6801078143881098180967ed6bc3eca3e2cfc7e3ebcee63eeacd67e96bcf666f6803e7efcbccd0dcd82f67edefc3fcf3f3dfc7e7efceee3eeacde7ef6fcf77ff7877e7efcfccd6dcdc2f77edefcffeffffffe7efffcefebefadde7ef7fcf77ff7afff7efefccfefcfea09702602600801004400402220201200800,
  0xe0c0a08060402017c0a06013e0806013e0a04013c0804013e0c02013a0802013604020139080101318100813000000000000000000040004000000000000000000400000000400040000000082028a802010200400042404804580908a0282800a420a1024040004011101008242ea803ed63e14c0462e849c559c94ea4282806a426a102e46c084a111a182ca66eea43ef63e1ce05e7e9cdc5fdc9cee66caa47a5a7ab07e5ee09cb131b1b2ca7eeefc3ef63e1cf27efefcdedfde9cee7ecafcfb5bfbb3fe7ef2fcb131b1b2ef7eeefc7efe7efcfe7efffcdedfde9cee7eeffcfb7ffbbbff7efefcf173f1b6effffffffffffffdff7ffffdfedffedcffffeffffb7ffbbfff7ffffdfb77fbf60a702402400801004400402240201200800,
  0xe0c0a08060402017c0a06013e0806013e0a04013c0804013e0c02013a0802013604020139080101318100813000000000000000000000000004000000000000000000000000000000000000002000000000000008000000000400000000002000000000000008000000000000240820082008200804082004051400882400200824082308240800001000100066ec62c92129280c040828058535898c66e062cb252b2b08240c08011411110066eeeecbe72be9dfc7abef8de53de9cee6e06ecf656f6f0be7afcf83ddd3d32af7eeefcbf7bbf9dfe7ebffcde5bdedcee7eaffcf676f6f0bf7efefc3dfd3d32ef7feffffffbfffffffffffdfe7ffedcef7feffffe7ffef5fffffffdbffdbf3a0a701b01b00801004400402260201200800,
  0xe0c0a08060402017c0a06013e0806013e0a04013c0804013e0c02013a080201360402013000000000000000001000000000000000000000000000000000000000000010002000000000200000100000000000000000000000000808000008000000001000202800002020080010080804440082002020220024280802208808000100100c25e8ca422928aa4c54090a0d6508c2c860a3a607656dac02e0ed0f0f41c0102c67edef436baaeacf55cbef4de52ee6cee4e3a7cf656fac07e7ef0fcfc3c0102c67edefc3ebbbeadff7cbefcfe52eeecee7ebb7df65efac17e7ef0fcfc7e81c2ef7ffefcbfffbffdff7efffdfffbeeedff7fbffff67effeb7f7efafdfe7f8bc608702602600801004400402300201200800,
  0xe0c0a08060402017c0a06013e0806013e0a04013c0804013b8902813e0c02013a080201360402013b8a01813908010132820081318100813000000000000000000000000004000000000000000000000000000000000000000400000004000080000000000410000004000000000000000000000000000000a480808084a0808014090000445048408480a082202222090400100010101007a7e9efc7e7a7e1dd77ebebcee47eeec9e7e7afcf656f6f0be7ed7bcab2bab80fa7e9ffdfe7afe9dd77efefcee47eeec9f7efafdf67ff6f1fe7ed7fcabfbab80fb7ffffdfffbfffddffefefcefcfeffdff7ffbfdfffffffbfefedffcbfffbfdc0d601701700801004010402400201200800,
  0xe0c0a08060402017c0a06013e0806013c0804013e0c0201390801013414001130000000000000000000000000001000000000000000000000000000000010000020000000040000000008000000100000000020000000000800000000001000002000a8010d0108882408200204120040a0002800000009082408200020102001a589ed836d0369c8664c6e43a613a2c9e581ad8b214b2b2c66486e4b201b2003a7cdefc3ed03e9dc67ecefcbe6dbeacde7c3afcf67cf6f2ce7ec6fcba81ba823a7fdefc7ef87e9dc77eeffcbe6dbeecde7f3afcf67ef6f2ef7ec7fcfac1fa82fb7fdefdfefffefdef7feffdbf7fbffdde7ffbfdff7fffffef7feffdffedffa207702502500801004080402400201200800,
  0xe0c0a08060402017c0a06013e0806013e0a04013c0804013e0c020136040201390801013000000000000000000000000000200000000000000000000000000000000000080008000008000000000000000030000800080000002000000000000000300008002800080c28000000220000003000080028000900290002002000000030000b072f2308ac28a148c4e6e0c924392a0f272b030dc16dc006e4e8c0c50235080b07ef63cdadada14ec7e6ebc9e479ea8f67eb03cfc56fc706e7eecbc502b5080b27efefcdefade1dec7e6efcbe47beecfe7eb2fcfc56fc716e7eecfcd26bd280b77efefddefededdef7eeffdbfefbfecfe7eb7fdff76fffdef7eeffddb6bdbbe08702902900801004090402400201200800,
  0xe0c0a08060402017c0a06013e0806013e0a04013c0804013e0c02013a080201360402013282008134140011300000000000000000000000000000000000000000040000000000100000001001232000010028000020000002202000042008080424200808002010082420100327ab0903232889c826630a0be06842cce46f0b4c24694a2ce4a8908c24a01003a7ebcbc3ebadc9c86fe3efcbe46ee6cce5ef0fcf656bcf2ce6efdacfa6a0102ba7ebffcfefadf9dc7fe7ffcbf6fefecde7ef0fdf756fcf2ee7efdfcfa6b0902bf7ebffdfeffdffdeffffffcff7fefffdf7ff6fdf77ffcf3ef7efdfdfbffaffe0a602302300801004100402400201200800,
  0xe0c0a08060402017c0a06013e0806013e0a04013c0804013e0c020132820081300000000000002000000000000000000000000000000000000000200000002000000020000100208000002000000008000000200000002000040838000c0838090128e9c92101a1c0c00a2802624cea41e4072002c4c32300242838000c08380b0529edc9e107e1cac2ea6eca62ceee49e7e72f0ac6cb2706a42d7c050c08b80b07e9efcde50fe9dac7efefcbe2eeeecfe7e7afcfc7ef6706e7ed7fc50c1ab80bb7f9efdfe7bfeddef7efefdbf7feefdfe7efafdfe7ef6fd6f7ff7fc57c3ab8207602902900801004110402400201200800,
  0xe0c0a08060402017c0a06013e0806013e0a04013c0804013e0c02013a080201360402013908010131810081300000000000000000000000000010000000000000002008000000000000000008000800000020010000000000043000080008000021202800000000001000100905090900a5a0a1c08426800c247c20090509090221622906842080083038300b05efe9c7eda7e1cac7e6e3cee47eec4fe5eb09cf656f6b06e7eac3cab03ab80b47efefc7efa7e1ced7eeffdee47eeecfe7eb4fcf676f6f0ef7eedfdab7bab90fffefefdfffeff7fef7ffffdeedfeefdfefefffdff7effffff7feffdabfbab9e0a601b01b00801004210402400201200800,
  0xe0c0a08060402017c0a06013e0806013e0a04013c0804013e0c0201360402013908010131810081341400113000000000000000000000000000000800000000000000000000000000000000002000000000000000200000080008080000002000000000000000200804080008200028000000008820002008001808c02008280084c080002008200c040c000c21e9a9c3a323a1cc26e26ecb40db4ac9a1ec29c5c5c5c10266ec2ecc041c080fa5ebedc7e727e5df26e7eecbe0dbeacbe5efadcfc5cfcb27e6ef2ecc161c1c0fa7ebefd7ff27ffdf67efefcbe0fbebcbe7efafdfc5dfcbbfe7ef6fcf1e1f1c2ff7ffffdfffefffdff7fffffbeffbefdff7ffffdff7fffffff7ffffff7eff7ce0a702502500801004240402400201200800,
  0xe0c0a08060402017c0a06013e0806013e0a04013c0804013e0c02013a08020136040201390801013181008130000000080008000000000000002000000000000000000000000000001020100000000008002808000400000022202a0000000000242020000400000034203001062842082028280844080000e230ea884621020824282a08040840003430300707e9ebc960a9689dc6c9cac3e273eac9e7e70bcd662d6a09c6cdcac4bc34b00f07e9ebcdedade9ddc7efebc3e6f3eac9e7ef0bcf676f6b0fe7edcbc5bcb5b40fd7e9efddfffdfddfe7efefc3e6f3eac9e7efdfdf676f6f7fe7efefc5beb5b68ff7ffffddfffdffdfffefffdfe7ffeaeff7ffffdf7fef7fffffefffd5beb5b6a0a702002000801004250402400201200800,
  0xe0c0a08060402017c0a06013e0806013e0a04013c0804013e0c02013a080201360402013414001130000000000000000010000000002000000000000000200000000008000000100c000000010028080010080008c02000000001210004280800000808082020100f074c2043e32d09ccd488a88be06e22cbc523238c646b0a03e6682b4ca4a0100f07ededc3ebada9cdd7cceacbe06e66cbe7e327cf656f0f07e7e82fcfa6a0100f67edefdbebade9dfd7eeefdbf6feeedbe7ebafcf756fcf27e7ec7fdfa6a0102fe7ffffdffffdffdff7efffdbf7feffdff7ebbfdff7ffef7ff7ef7fdfffffbfe09602102100801004300402400201200800,
  0xe0c0a08060402017c0a06013e0806013e0a04013c0804013e0c02013a080201360402013000000000000000001000000000000000000000000000000000000000000010000000000000000000100000000000000000000000000000000000000000001801202008092102208830222400024208412028080000c220002002080004083801242a6c09a102e1c930262409224a6e41e1ea090984c22709242a480504083805a72eefcde103e1c97426a449a2ceeec9e7eb0d8dc7c26709e6eacec50c0ab807a7efefcde187e9dd77e6efcbe2ceeec9e7eb0fcfc7cf671fe7eecfc50c0ab80ff7efefddeffffffff7eeffdbe7feefd9f7ffffdfe7ffffffe7eeffddfffabfe08702402400801004310402400201200800,
  0xe0c0a08060402017c0a06013e0806013e0a04013c0804013e0c02013a08020132820081318100813000000000000000000000000004000000000000000000000000000000000000000000200000202000000000000400000000000000000808000000000010100008242020002420200044480800040c0803404809084149a800040030001010000b6461a1826761a188666aec4e242d2e8b474b2bc9e149e9880666be82301ab28be7e1a7c3efe7e18c666eefcf242fae9b476fabc9e169ed8fc66fffca329aba8fe7e9a7d7efe7e39c67eeefcfb57faf9b67efafc9ed6ded9fc7efffcab69aba8ff7fffff7fff7fffff7feefdfffffbf9b7fefefddeffdeddfe7efffcafefebfc09702502500011004800402400201200800,
  0xc0a06013e0806013e0a04013c0804013e0c02013a0802013604020132820081318100813414001130000000000000000000080000000000000000000000000000000000000000000000000000000000000028080820080800000000000000000000000000000000002404000000200000242c28082028280800000000050102000000100000100008252d2701e42301c0242c2f08e06b68cd258b090d870b0b0e6441124054505009a7efefc7e5a3e7c2272c2f0be26be8cf27ebefcfc70fcbefe6e3dfccd4fcd0e9a7efffc7ede7ffc66fecffebe6ebf8ef37ebefcfc70fcbffe7e7ffccf4fcd4efe7ffffdfffefffff7ffffffbf7fbfbffb7ffefdfefafdffff7ffffccf6fefde0a701f01f00021004800402400201200800,
  0xc0a06013e0806013e0a04013c0804013e0c02013a0802013604020132820081318100813000000000000000000000000000000000000000000400000000000000000000000000000000000000000800000000080000000000040020080000000010100001a5200001212820082088280880286a0004082000240428098480100014100001a5a56b09252b2d48a4a828cae0eaea4a85a96f4da48d694b8583d7c01e16524ba7a5efcb272f6d58e5ee6ecbe0eaea5f87ab6fcda5ade94fc7a7f7c23e56764ba7edefdff7af6d5cfffe6fdbfefbea5fa7ebefcde5adeddfe7e7f7c67ef6764fa7ffefffffbf7fdeffffffdbfefbfbdfffffefdfffffefffe7efffc6fff67e409701f01f00031004800402400201200800,
  0xe0c0a08060402017c0a06013e0806013e0a04013c0804013e0c02013a08020134140011300000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000080000000000000000000000000010000000000000010020000008200004200808000000000000080010000000001000002409e40025602308220c280806282c0f018b08c88308ab0412420ac840186001a72defc0e567e30c676eebc8e6abec0f07cbedcce3cdeb0417c3eecce01ee003a7edefc7e7e7eb1c77eeefcbe6bbec1f07ebffcde3edef2fd7e7efcee81ee82bf7fdefdff7ffeffef7feffdbfffbff7fe7ebffdde7edeffff7efefdeef7ee8208702202200081004800402400201200800,
  0xe0c0a08060402017c0a06013c0804013000000000000000000000000000000000000000000000000010000000001000000000000000000000000000000000000800000008000000001000000000100001a0616309202a61882028688924286a892629488d014e4904b440008442904281a7e3ef8f6dab618ee6ec6b8be42b6e8f26eb4f8fc14f4d87b66e06844294428da7e7ffdf6fef61bee7ec7fdbe4ebfe9fa7eb6fdfc36fdd9ff7efefdce6b67f803501f01f00091004800402400201200800,
  0xe0c0a08060402017c0a06013e0806013e0a04013c0804013e0c02013a080201341400113000000000000000000000000000000000000000000000000000000000001000000000000000002008000000080008200000080800000020001000000000102083e460ab0f202d638864e82acfa02ea84bc44f0f09240928c3d40ece0224d020cfe7e1afcf69af6bcce6ea6fcfa26fa8cbc7ef2fcde70debc3d7afef8224d224cff7fbefdf7fbf6fdef7fe6fdfb6ffbafbe7ffbfdfffedfff7d7efefdfa6feade08501e01e000a1004800402400201200800,
  0xe0c0a08060402017c0a06013e0806013e0a04013c0804013e0c02013a080201360402013000000000000000000000000000000000000000000000000010000000001000000000000000000000000000000000000000000000000000001000000000100000000020000020800820200000200008080000000800008000100000000010004421a1a146a021a0482428224c206ca8482108894a85098902302280080c50024565e3a347e327a44e27a8af4ea06fa84965ea8b4fc50b8946f4a788480e58824de7ebafcfe727e54e67ecefcfa0efaa5b67ef8fcfc5afc947f7e7cfc88e788e4fe7efafdfe7efff7e77eeffdfeeffbf5ff7ffbfdff7fffb57f7efffdeaff9bf408701f01f000b1004800402400201200800,
  0xe0c0a08060402017c0a06013e0806013e0a04013c080401328200813181008130000000000000000000000000000000000000000000000000000010000000000000000000000000000000000040404040000000000000000000001000000000092525250b212f2708646c6c4860686849050d2d09a10dad828686968292928289a7e7efcf612f674ae6ec6ecbe2ebe85b47efafcde14ded8fc7c7f7ca9292a28fe7efefff6f6f6f7ef7feefdbf3ffefdfefefefddedededffe7efffcab2febec07501d01d00811004800402400201200800]

private theorem passed2_3 : rows2_3.all verify = true := by decide +kernel

private def rows2_4 : List ℕ := [
  0xe0c0a08060402017c0a06013e0806013e0a04013c0804013e0c02013a08020136040201328200813181008134140011300000000000000000202000002428000000000800000800000000000000000000e02000086468400020200008242808080008080807080b000400100014100009e5e1a9cd65694108e6e02acea4aea80b070bcb0b070b0bcf24e3d8c0d418d0ebe7e1abcf676f694ce7ea6bcfa4afae0f37ebefcfc70fcbefe7e3ffccd4fcd0efe7e9efcf676f694ef7fa7fdfb6bfae9f37fbefdfe72fcbffe7efffccf4fcdceff7fbffdfffffff7ff7ffffffbfffbfbffffbefdfefffcbfff7efffccf4fcfce0b602202200821004800402400201200800,
  0xe0c0a08060402017c0a06013e0806013e0a04013c0804013e0c02013a080201360402013d7c0171341400113000000000000000080000200000000000000000000000000000000000001000008000200020002008000020000020080a00000008000800001400000000140001c563a5422b2621cc62886289207d2acb0543cd4881cc8b215683c68c601c600de7e3afcf6baf69cef7e86fcbb47faadf07ebefcde3edeb23d7e3cfcee81ee02de7ebafcf7faf6dcef7fc6fdfb47faedf27ebefcdf7edef2fd7e3efceec3ee82fe7fbffff7fbf6fdef7feffdfb7ffbfdfeffbffddf7fdefbff7ffefcefffee960a602202200881004800402400201200800,
  0xe0c0a08060402017c0a06013e0a04013c080401300000000000000000000000000000000000000000000000001000000000100000000000000000000000000000000000000000000000000000100000000010000000000000000000000000000000000000000000000000000010000000001000000000200000000000000000000000000800000000000000001000000000100005202920046120610c6028680c2068284d2009080c41084906b00a80044290428527e92fc7e127e54c67a86f8fa2efa84d27e90fcfc14fcd06b46e8c444294428fe7e9afd7e167effc67eeefdfaaefa87fa7eb6fdfc96fcfd7f7efcfd4439443804701e01e00891004800402400201200800,
  0xe0c0a08060402017c0a06013e0806013e0a04013c0804013e0c02013a08020134140011300000000000000000000000000000000000000000000000000000000000100000000000000000200000002000000020000008000000002000100000000010000000002000000020000008280804082008000800000400280010000000041020000428ea032523210824082808e428e80905cf09c824082800d20c0a00041024c127e9ef47e563e10826ecebcbe42bea0bc7ef1bc9e709ebc7d6cf0ac224d224c1a7efefc7e767e91e67ecefcbe4bbee1bc7ef3fcde70debe7d7efefc224d22ce9f7ffffdff7ffffde77feffdff6ffff1fc7ef3fdfffefffeff7efffdae7faffe087021021008a1004800402400201200800,
  0xe0c0a08060402017c0a06013e0806013e0a04013c0804013e0c02013a0802013604020132820081318100813000000000000000000404000000000000000000000000000000000000000000002420000024200008242c2c00606848400408080004080800000010000010000da7282907a7a72008642c6c096069684e25a9290f868d890806e2b842b018028fe7e9afc7efe7e18ae7ec6d4be6e9685fa7eb6fcfc78fcb6fc6e7fecab29ab28fe7e9afd7efe7eb9ee7ec6fcbf7fbf95fa7eb6fdfc7afcbffe7efffcaf6bafa8ff7ffffd7fffffffffffd7ffbfffbfd7ff7ffffdfffffdffff7efffcef7feffc0a601e01e00c11004800402400201200800,
  0xc0a06013e0806013e0a04013c0804013e0c02013a08020136040201328200813181008130000000000000000000000008040008000000000100000000000000000000000024246000202060482222020a242a2a01010a0a49010849010000100014100001a5a6e4c1ada0e2c8272a6a4b24ae2e0b43cb0b49e149690b0702564814145069a7efe7c3eda3e3c8e7ea6e4fa4aeae0bc7ef2bc9e1e9ed0fe7c7ff48d4dc54e9a7efffc3ede7efdcf7ee6fcfacbfae8bc7ef6fc9f5edfd5fe7efffccd4fcdcebf7fffffffffffffef7ffffffbebfbf9befef7fcdf7ffff7ff7efffcdf7fefce09602202200c21004800402400201200800,
  0xe0c0a08060402017c0a06013e0806013e0a04013c0804013e0c02013a08020136040201300000000000000000000000000000000000000000000000000000000000100000000000000000000800002000002008000000000000000000100000000010000020202000042021082008200800602848000808080500080010000008001020032564a142a562a30c252c290c206c2848854f094a850a89c69462884c281c2023a7edefc7e567e31ee7ec6fcfa46faacbe7ef0fcfc50fc9d7d7e3cfcee81ee02bb7edefcfe5e7eb1ef7ec7fcfa47faedbf7ef2fcfc72fe9dfd7e3efcee83ee82fb7efffdfe7ffeffef7eeffdfb7ffbfdff7efbfdfefffefdff7ebefdefd7ef9608702102100c81004800402400201200800,
  0xc0a06013e0806013e0a04013c0804013e0c02013a080201360402013000000000000000000000000000000000000000000000000010000000001000000020000000002000000000000000000000000808000000001000000000100000002100002c00200040204808002028010000080804080020140000040014028104a168096da1600c66a86a8ba2aba8094621080946096922d4204c0442944281a7e7efcf6fef698c66aaea8fa2efa84b47ef8fcde7adeb67f6afce8442944289b7efefcf6fef699c67faefdfb6efb84b77efafcde7adeb77f7efcfcc46b46a8ff7ffefdf6fff6b9d77fbffdffefffafff7ffefdde7bdebfff7efffcff7fffbc07701f01f00c91004800402400201200800,
  0xe0c0a08060402017c0a06013e0806013e0a04013c0804013e0c02013a080201360402013000000000000000000000000000000000000000000000000010000000001000000000000000000000000000000000000000000000000000001000000000100004210020000020000820082008602820080008000a000908001000000004900004e300234a692b208a25a82ccae42baa0b2509060e41cf0c00108d8242249024e7e7e1afcf69af23ca65eceecbe4abee0f27abcfcfc1cfcd06d7efc6c224d224eff7e9afcf69af6bde67ecefcbe4bbee1f27ebefdfe5cfed0ff7efefc265f22ceff7ebffdf6fbf6ffefffcffdff4bbffdf77ffefdff5efffdff7efffda65fbbce08702402400ca1004800402400201200800,
  0x100000200000000100000000000000880000008a1000000100001000000010003d7e7e76def67e0df66ede0dbee6deedde7efaab3df6fac1be6ef1c1f6e6f10200200f00f00802004401002040201100800,
  0xa4a0848024200417c0804013a0842413a4802413a4842013a0802013a4a00413848004132420041305040113000000000000000100000000000000000000000000000001000000000000000000000000000000010000008800000088000000000000000100000000000000000000220088002201880000888800008888002200000022018800000088000000106e66a2dce66609ba6e98ccbae698ccdc6e662a10e66681ba6e9800bae69822107e76a7dcf6760dba7edecdbaf6deccdc7e766b10f676c1ba7efc01baf6fc22317e7eafdff67e8dfa7edecdbef6deccdf7ef6eb31f6f6c9be7efc01faf6fc22317f7eefdff77ecdfb7effffbff6ffdddf7ff6ef31f7f6cdbf7effbbfbf6ffaa0a702c02c00802004401002080201100800,
  0xc0804013a080201300000000000000000000000100000000000000000000000000000001000000000000000000000000000000010000000000000000000000000000000100000000c03294208032940c5800080d1800082080329002c03290c018000cc158000c02c076be22c876be0cfa548c0d7a548ca8c876b6aac076b6c07a540cc1fa540c12c07fbe77eef7be0dfa7eee2f7ef6eeecee7ff6bbc0f7f6c17e7e0ce3faf60c12025018018008020044010020c0201100800,
  0xc0804013a0842413a4802413a4842013a080201328200813a4a004138480041324200413050401130000000800000009000000000000008800000080000000810000008800000000983a6e2a98b26e09766eaa2376e6aa88983ae6a298b2e681766e898876e68900fc7e7f7bdef67f0df67efe237ef6feccde7ef7b7fcf6f7c17e7ecdccf6f6cd22ff7f7ffffff77fefff7effbbfff6ffddff7ff7fffff7f7efff7eefddfff6efaa0a401401400802004401002120201100800,
  0xc0804013a0802013282008130000000000000000000000010000000000000000000000000000000000000000c036282422b6280c721c880d3a14888c22368a8ac0b68a813a1c908172149000c07e7e77eef67e0dfa7ede1f7ef6deedee7efbabc0f6fbc17e7ef1e1faf6f10203301601600802004401002140201100800,
  0xc080401300000000000000000000000000000000000000000100000000000000000001003032082a8022880908005e0004108088081004a2c51080818800088880100100307e7a6ae6e6be0dfa7ade003694aacc987e36a6cdd4fac1be3e5cccf2d00100337f7febfef7be0dfb7eff237ef6feddde7ef7a7cdf7fac9bf7efcccf6f6012201401d01d00802004401002200201100800,
  0x1000000000000000000000000000000000000000000000000000000000020200120000000000000000000000000020112000002000000000001100c02c8eab9ed6380dea0888c09ed0dcec804ab6661d3078c17c540c0c9294f102c07fbeabdef67f0dfa7eeed1bff6deedee7ff6773df6fbc17e7e0c1cf7f6f10200401701700802004401002240201100800,
  0xa4a0848024200417c0804013a0842413a4802413a4842013a080201328200813a4a004138480041324200413000000000000000100000000000000000000000000000001000000000000000000000008000000090000000000000000000000800000008100000100000001001008440810804409980044449800444410084480108044819800010098000100107e6e2a98f66e09dc3aeee6dcb2ee4c987ee6a210f6e681dc3aab2adcb2ab80307e7f2a9af67f4ddc7eeee7fef6ee4c9a7ef7e630f6f781fe7eab2adcf6ab80fb7e7feebff67fcdff7eeeeffff6eecdbf7ef7eefbf6f7cdff7eababfff6ab88ffff7ffeffff7fddff7feefffff7eeddfffff7fefffff7ddff7feffffff7efdc0a701901900802004011002400201100800,
  0xc0804013a080201328200813414001130000000000000001000000010000000000000000000000000000000000000000121c38601a50380d0204b8a1c6c0b8081a1c880c125088c1c604800102c080801a3e7d70def27d0dc67ebcbdcef6bc8cde3efcad1af2fccbce7ef161c6f6f1c23b7e7fffdff67f6dc77ebebfeff6beaddf7efcfd3bf6fccfef7ef1f9c7f6f1c204401801800802004041002400201100800,
  0xa4a0848024200417c0804013a0842413a4802413a4842013a0802013b8a0181328200813a4a0041384800413242004130010000800100009010000800000000800100080001000810000010801000180ba5c7e2afed47e4de77eeec46ef6ee4cfe5cf6e6bad4f6816e7eab08e7f6ab80bb7e7f2afff67f4de77feee76ef7ee4dff7ef7e6bbf6f7816e7fab2be7f7ab80bb7ffffefff7ffffff7ffefffef7feddff7ffffebbf7fffffe7fbbfffff7bbdc0b401501500802004111002400201100800,
  0x1000000000000000000000000000000010000008800000000000000880000000100000000000000000006300030423009000630893042300830060088004200813006000100420080c01e7c60bcd27c0dcd1ebcad7cd2bc0cbc1eccacc0d2ccc17c1ec161cdd2c1c0f05f7f60bfd77f0dfd5ebead7ed6be0cbf5ffcacf0d7fcc37e5ef161fdd6f1c2f27f7ffbbff77fadff7ebebf7ef6beadbf7ffebff2f7fecb7e7ef3fbfff6f3ca00602002000802004141002400201100800,
  0xa4a0848024200417c5844113c0804013a0842413a4802413a4842013a0802013c5c00513a4a0041384800413242004134140011305040113000000000000000100000000000000000000000000000001000000000000000088440000884400ed006688cc006688cc884400cc884400030066880000668800fa5c7e01bed47eedf66ebecd7ee6beccbe5cf6cdfad4f6037e6efa01f6e6fa00fa7f7e11bef77eedf67ebedd7ef6beccbe7ff6ddfaf7f6037e7efa11f6f6fa22fb7f7fbbbff77fedf77ebfdd7ff6bfccbf7ff7fffbf7f78b7f7efb99f7f6fbaafbffffffbfffffedffffbfffffffbfcdbffffffffbffffcffffffbfffffffbee0d601c01c00802004181002400201100800,
  0xc08040130000000000000001000000000000000000000000000000010000000000000000707ede2a9ef6de4ddc7ebef7fef6be5c9e7efce670f6fc81fe7e503bdcf6509001201301300802004191002400201100800,
  0xc0804013a0802013414001130000000000000000000000010000000000000000000000000000000100000000000000000000000100000001000000000000000000000000000000010000000010049020184090010004082180400800180410201040100080040021004000001a34de209a70de0d82348aa9ce708a0c9a3492a81a7092c2ce340a2182700ac23a7edee8def6de0dc67eeeadeef6ee0dde7ef6ac3af6f6c3ee7e0ae9c6f60ac203501b01b008020041c1002400201100800,
  0xc5844113c0804013c5c005138480041341400113050401130010000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000010300000000000010800000000000000001000008000180100028000000000001038666aae904ccdcd08aea666904ccd4c1ae6a6e290dc014c2ae26ae6900100317e7e6abef6ddcdcd7cbea67ef6cecddd5ef6a6faf6fd03ce7efa6af6f601203b7ffffbbff6dfedfd7fbfbffff6ffdddf7ff7bffbf6ff9bff7efbfbf7f639ba06601701700802004201002400201100800,
  0xc0804013848004130000000000000001010000000000000000100000000000010000000000000100ba10d04090a67e4d2300908cd0622a4c3a5c9c8c106232816e4c10409ca6ab80ba7ede419ef67e4de76ebf8dfff6ee5dfe7efc8d70f6f6916e6f5041dcf6ab9002301601600802004211002400201100800,
  0xc0804013a48024134140011300000000001000010000000000000000000000000010000000000000000000008000080a08943009410008820800300830700082081040813070080a00848180e06c9e0a9ef47d0de96caed6aea4b00cb17ab6c63ab4e8c37c7a0a1a86e4e1c2f07dde0bdef67f0dfd7ceed7eee6be0dbf7ef6c73af6fcc37e7e0a1bc6e6f1c2f17fffdbfff6ff8dfd7fefdfeff6feadff7ef7df3bf6fdcbfe7f2bdbe7f6f1ca03501f01f00802004241002400201100800,
  0xa4a0848024200417c5844113c0804013a0842413a4802413a4842013a080201328200813a4a0041384800413242004130010000000100001000000000000000000100000001000010000000000000000ba76ce40ba76ce8ddc7eeee7dcf6ee4cba76ec8cba76ec41dc7eaa2adcf6aa80ba7ededabaf6de8ddc7eeee7fef6ee4cba7efcbcbaf6fcc9fe7eab2adcf6ab80ba7fdfdbfef7dfaddc7eeef7fef6ee4dfe7ffdbdbaf7fdcbfe7ebb2bdcf6bb90ff7fffdffff7ffedff7feffffff7efefff7ffffdfff7ffcfff7fbbfffff7bbfe0b502402400802004411002400201100800,
  0xc0804013a08020132820081300000000000000000000000100000000000000000000000000000000000000000000000800000048000000090000000800001004000010010000000000000000b03adc08ba12dcedc27cb8adae76b808ba3ad6c6b012d601ae7c8101c27681c2f17ede5bbff6deedc67ebebfeef6be0dbf7ef7eff1f6f715ee7ef161c6f6f1ca03401601600802004441002400201100800,
  0x1000000800000081000000a000000008000010021000100100000000000000003a7ede0adef6deedfd6ebebd7ee6be0dde7ef6c73af6f6017e6ef161fde6f1c200200f00f00802004541002400201100800,
  0xa4a0848024200417c0804013a0842413a4802413a4842013a0802013a4a004132420041305040113000000000000000100000000000000000000000000000001000000000000000000000000000000010000000000000000000000000000000100000000000000000000882a880088096608aa886680aa88880088a2000088816608aa006680aa00106edc2adce6dc09766eaacc76e6aadcdc6edca210e6dc81766eaa0076e6aa22306edc6bdee6dc0df67ebacd7ef6badcde6edca730e6dcc17e7eba01f6f6ba22317ede6bdff6de0df77ebeff7ff6bedddf7efca731f6fcc17f7efa33f7f6fa22bb7ffffffff7ffcdff7fbffffff7bfddff7fffffbbf7ffcdff7ffbbbfff7fbaa09702b02b00802004581002400201100800,
  0xc0804013a080201300000000000000000000000100000000000000000000000000000001000000008010000000100028800008090000080000100880801008000000000180000082b074380ab87438acc2568aad8e568a08b874fcc2b074fc008e560a21c2560ac2f17e7f0bbff67fedc67eeebdeef6ee0dbf7efdc7f1f6fd11ee7e0a71c6f60ac2024014014008020045c1002400201100800,
  0xc08040138480041305040113000080000000000009000000000000000000000000000000000000000000010000109a0000100c09891080a24000008808108088303240810822002a84000100aa58de00d4d02e0dcd5cb2a672f04ecc2a1c98cc30f662c1a86aba6ab6960100fa7edf01def67e0dcd5cbea67ef6eeddbe7efccc31f7f6c1ee6ffa6af6f60122fb7effbbdff77fcdcd7fbfeffff6feddbf7efdcd33f7ffcdfe7ffbeff7f601ba03501d01d00802004601002400201100800,
  0xc0804013a4802413000000000000000000000000000000000000000000000000000000000000010010200000200000000100020200000008001020a0000010000002000002000100183c6c60b8b2c4eddd180ec7cee08e0cd858fcace0c6f4015c5e0a0ac6a681c23b7e7ee3bff7dfedfd7feef7eef6be0ddf7efcbdf1f7f7097e7f0a9bc7f6f1ca02401401400802004641002400201100800,
  0xc0804013282008132420041300000000000000080000004000000001000000000000000100000000000000001036262e90365209846410608584d24934149804881498896664008922d08288147e7e2ebaf67e49cc6cfae2eff6da49be7c9c44baf6dea9f67eab896ef68a88f77f7e7fbbf67ec9ec7ffbf7fff6fbc9bf7effeffaf6dfe9f77eabb9fef6ab9803401d01d00012004801002400201100800,
  0xc0804013282008132420041341400113000000000010000000000000000000000000000000000000000000000000000000100000001020000002000001002000000000000000100100000000000000000050200a00d0200880022882c122a008ca00100030401001c200008130800088005c6a6ad0f03c0dc262aaa6cdf2bc0dea4ad800baf0bc89e656018976f400cc107e7e6adcf47e0dce7ebea6edf6be0dfa5efd00bef6fccdf65ec9cd7ef68dec327f7e7bdcf67e0dee7fbebfeff6be8dfa7eff11bff6fdcff67ecddd7ff6cdeef37f7ffffff77e0dfe7fbfbffff7be8dfb7effbbfff6ffdff77ecddffff6edfe04702602600022004801002400201100800,
  0x8000000000000000000100000000000000000000000000000000000000187a96a21072d285c8488e2a89e0aa85aa585c88aae0c0453818064514904044b97ef6fb77f7f785ec7ebeafeff6be85fb7ede8abef6df6d7f7e6755f6f4674400301501500032004801002400201100800,
  0xc0804013242004134140011300000000000000000000000000000000000000000000000100000000000000001000000010000080000000000800008000000080000000010000000000000000101004a0101000c189300a20cc0008c190100cc88040080150100c0100000800103006a29e5232c1cd320a6acc6238c1b87c8cccaa541c03f03c8e012a962c00107e3ea7dff67ec1cd7ebe6bccf6bac1f87c9eccaaf6dc03f47c8e016ef6ee00317e7eaffff67ec9cd7ebeebccf7bec1fa7edfcfbef6de83f67eee917ef6ee20bb7f7ffffff77fe9ed7fbfffeef7bfedfb7edfefbef7dedbff7eeed97ef7feb003702602600082004801002400201100800,
  0xc080401324200413000000000000000000000000000000000000000000000000000000010000000010300002001224098102900280028008080090000080900900000089440004889a7ef62e10f6a649cf6abae2cc72bc49ba62dc403ee2bca97a4c4489769604889a7ff66f75f6f7c9ef7ebfebccf6bf49fa7efd4dbff6fde97e7e449bf6f6449802401a01a00092004801002400201100800,
  0xc0804013242004134140011300000000000000000100000000000000000000000000000000000000000000001000000000100000010000000000000000000000000000080000000100000008985ef6281076c209894cba2480e4ca093844dc00aaf4da8d3c48008de6f0028cdc7ef66b12f6f60ded6efaa7eef6fa0dbe7ede00faf4dfcd7e7e22ddf6f402ecff7ffffb33f7ff8def7effffeff6fb2dbf7fff0afaf6ffcf7f7f22ddfef622fc03501b01b000a2004801002400201100800,
  0x100000000101a60a210b010844512280ac8222a8582187880aa0018010402084518400804567e7ee298f77e85ef7eeaaeccf6fa85be7efd89faf6fc65f67e88557ef68854003016016000b2004801002400201100800,
  0xf8a05813c0804013a0802013282008130000002000000000000000010080000000080002000000000000000100000000500c24224044a401e0440401d2840c00484896235800160152001c0160c014007d7ef6ee5e76becdfe761ecdfef6decdda7ebeeff932f6cdf232fdcdf2f63dcc7dfff6ff5fffbeeffefe1feffff6dffddb7fbfeff9bbf7eff3bafdeff2fe3dce04401401400802004401002040201120800,
  0xa4a0848024200417c0804013a0842413a4802413a4842013a080201337241313a4a004138480041324200413050401130008002300800000000000000000000000080023008000000000000000000000740c88235684880176440000764488005648882374c088017600880076000000743efaab56b6be89fe6610cdfe66dccc567abeab74f2fa89fe22dccdfe2210cc747efaef56f6becdfe6e10effee6dccc567ebeef74f6facdfe22dccdfe2210cc7d7efaef5ff6becdff7e12effff6deccd77ebeeff5f6facdffb2fccdff3a30ee7dfffbef5fffbfefff7e13fffff6dfddd7ffbfeff5fffbeffff6fdcdff7e31eefffffbefffffbfefff7ebbfffff6ffddffffbfeffffffbeffff6ffcdff7ebbee0b702902900802004401002080201120800,
  0xc0804013a080201300000000000000000000000100000000000000000000000000000001000000000000000000000000000000010000000000000000000000000000000100000000043e500a043258081410c0813614408084727a28843272083e1040811cd0c0808cbefa6eae767e4dfe54e2c5fe94eee5e67a7e7fc432fa4d3e10ccc53ed8c0d6024014014008020044010020c0201120800,
  0xa4a0848024200417f7a45313c0804013a0842413a4802413a4842013a080201328200813a4a0041384800413242004130504011354002222544422009808000198800000544422225400220098080000988000005c3266ab5c766688fe7aef89feb6ef88d47666abd4326688fe3ecc88fef2cc887d7ef7ef5ffe7feffffeefeffffeefffd7fe7feff5f6f7effffecdfffffecdcc0c301501500802004401002100201120800,
  0xc0804013a080201328200813000000000000000000000001000000000000000000000000000000000000000000000000000000000040000100000000000000000040000000000000000000008432f66ba6b6be487a481cc17a40dcc0e272be6ac0f2f6483e0cddc13e001dc08cbaf7ffaef6bfcffe7e1fcffefedffde676befec4fef6ed3efefded3e323dde03401601600802004401002140201120800,
  0xc08040138480041305040113000000000000000000000000000000000000000001000000000000000000010010323a22808402087e6a10082844c4001076182281c020805c0c90800200c5003832faa3aea666097e7a124d6e44e60956769ca2c9d0a2c55c0cf4812200c5087db2fbefaef77ecdff7e13cdfef6eeddd77ebeeec9f7f6cdfe5dfdcd323acdee03401b01b00802004401002200201120800,
  0xa4a0848024200417f7a45313c0804013a0842413a4802413a4842013a080201328200813a4a0041384800413242004131810aa221810ee01986e662398e666009010ee229010aa01982a662298a266007c7abbee5e36ffcddc7ee6effef66eddd636ffeef4f2bbcdba3a6fef98b2e7cc7fffffef7f77ffffddfeeffffffeefddf777ffeff7ffffffbbfeffff99feffdc0b301301300802004011002400201120800,
  0xc0804013a08020132820081341400113000000000000000000000001000000000000000000000000000000000000000000000000024000000200000100000000020410200000100000000021020000001200b0201240300082043021828038001a0c10201a00900002000821024000001e12f0281e56bc098616fce586967cc45a5ebc295a12f009c2526ce5c252ecc47ebef2ec5e76beed8e3efeedaeb67eedde7ebcedfef2f0cde2727dedc2fafdcc7ffefbff5ffebfed8f3effffaff6ffeddf7ebdfdfff6f9cfe3fefdedc3fafdce04601e01e00802004041002400201120800,
  0xa4a0848024200417c0804013a0842413a4802413a4842013a0802013b8a018133724131328200813a4a0041384800413242004130010000000540000000400000004000000540000001000000040000000400000fe109822fe549801011466aa00146688fe549822fe109801005067aa01506788fe18baeefed4feddbf14f6efae147ecdfe5cfeeefe90badd62506fef7350e7ccff3abbeefff6ffddbfbff6ffaebf7eddff7effeeffb2bbdd627b6fef73f3e7dcfffebbeffffeffffbfffffffaffffffffffeffeffffebbffebffefeffbffeffe0c501901900802004111002400201120800,
  0xc0804013a0802013b8a01813282008134140011300000000000000000004000000400000000400000040000000000000000000001012100000921000000e0001104200000016002010d20001100a102100021000d412d080f49294814c0e48097c420c08b016b4a090d2f081380a3c2908027808fc52f2a9fe96be89ed4eeea9fe466e88f696bca9f4d2f08b3a0a7da9290afd8afc76f2effef6becdfd7efeeffe767ecdf6b6bcfff4faf0cf3abe7def397afdcefefff3effff7bfcfff7effeffffe7fcff7ffbefff6fff2cf3bfe7fff3bfeffce05602302300802004141002400201120800,
  0xa4a0848024200417f7a45313c5844113c0804013a0842413a4802413a4842013a0802013c5c00513a4a00413848004132420041341400113050401130000000100440000000c00010084000000440001000000000048000100c00000fe32fa89fe76be89ee3ee689eeb66e88fe76be89fe32fa89227a6e9922f2e688ff76fbcfff76bfedfefef6cdfefe7eccff76bfedff76fbcf32fe7eff32fef6eefffffbcfffffbfedfffff7ddffff7fcdffffbfedfffffbcf33ff7fff33fff7ee0e401501500802004181002400201120800,
  0xa4a0848024200417c0804013a0842413a4802413a4842013a080201337241313a4a00413848004132420041300000000000000010000000000000000000000000000000100000000000000002000002202000001000022220000220002000022200000010000002200000000742a50aa56e61489cc26eeaacc26ee88566e14aa74a2508988e2ccaa886acc887c3a52ef5ef69ecddc36feeffe36feccd67ebceff4b270cdbaf2dcef987adccc7d7e73ef5ff6bfcdfe7efefffef6feccd77ebfeff5f673cdbafedcefbafedccc0a502102100802004191002400201120800,
  0xc0804013a08020134140011300000000000000000000000100000000000000000000000000000001000000000000002000000000000000210000000000000000000000000000000100000000000000200000000000000021000000000000000000000000000000010000000000100020001000010000002100000000001000000010000000000001000000007e5012285c94de090c5c64a12e54ec81d414fc08f6d03008e218ce81c01046807ef01a385eb4de098e7ce6a1ae7cee81de34fe28fef83a08e2b8cea1c230c6807ff61bfd5ff6dfcd8e7ee6edae7eeedddf36fffdfffa3bcfe2becefdc272c6de03701b01b008020041c1002400201120800,
  0xc5844113c0804013c5c0051384800413414001130504011300001000000000000000000800000000000000001000008000000000000000001830f22284845c000d0ca02ac644480054568422f2d01080486a462220000d007c30faaefe84de898d1cf6effe56ee8dd656beeafef230cdea7a7eab3230cdc87db2fbffff94dfcd8d3ff6effe56efddd776bfeffff231cdeb7a7eef3238cddcfdfffbffffffdffd9dffffeffffeffddd7ffbfefffffb1dffbff7fef3bfeddfe06502002000802004201002400201120800,
  0xc08040238480041300000000001000000000000000000000000000000000000000000000000000002218100008142200a004000000c42000005c08081040000002400000008082807e1810085c363a01a304c40080e666807e5c180854623a012240c40080a2e780fe3a52dc5e36feddaf36fecdfef66eccfe7ebcccf46abadd62f2dccd98b2e7cc02401a01a00802004211002400201120800,
  0xc0804013a480241337241313414001130000000000200000000000000020000000000000000000000000000000000000104008021034b0012148000220a4000090003002080030002008000a00800180f0700a8a1c74b4897d6c000226b43800b0367e820810f008302a840ac2c07180fc720a8e5e74bccdfd6e665f2eb47cc1f436fec2ee10f009302ace0bc2c0f584fd721acf5e76bfcdfd7fe6dfaeb67ecdf736fec7fe32f14f3a3bcedfc2f2fdcefdfe3bef7ffebfcdfd7ff7ffaff67fcdf77effdffff6f1cf3bffefdff3fefdce04602802800802004241002400201120800,
  0xc0804013282008132420041300000000000000000000040000000000000000000000000000000000000000000000042000000000004004000140000000000400008000000000000100000000105636261012ba054048442241c04000b81c140c9ad0100da80022018800a6001c56bea61c12ba85c86876e7cbe07ac5be3c160cbef0120dba20eec5ba20eec47dfebeef5e76facfc87ef6efebf27ecdff7e56cffefe9aedba32effdbab2efdc03501b01b00012004801002400201120800,
  0xc080401328200813242004130000000000000000000000000000000000000000000000000000000100000000401040024010000008026002098620000208100810001008224000011044c8004e30f8a25c74b0818e3ee2a28db626807a5830c87a94fcc96a46cc017a46c8005eb2faeb7c76bec98e3ef6eb8db67ec9fe7a31edffb6fdcdfe76cdc5fe76cde47ffefbff7e76bfedbfbff6efbdbf7ecffffeb1effff6fddfff7ecddfff76cdfe03501f01f00022004801002400201120800,
  0xc0804013d3c01313372413132420041341400113050401130000000000000000000000000000000000000000000000000000000100000000000080201000000001400400004000001000000020800000200040010000c0001c76fa631e32be410d78d6a32cf05680be1c12c9bed05ec92c20c2852e20ca847d76fae75e7abec58d7ef6efaef27ecdff7c12cdfef0decfff32eecdfe32eecc7d7efbff5ffabfcfadfff7efaff7ffedff7e13effffadfdffff2eefdfefaeefe06501d01d00082004801002400201120800,
  0xc0804013242004130000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000400000000000000000000000001000000001422a82204222401815a202a80d2240886080088b48004894600480144004000d676ba22d432be018b5a2a6a88d22648fe1c3888fed034895602cc0976024808d6f6faefd432becdaf7a7eef8cf2f6ccfe3e38cdfef274ed7636ccfd77baccde02601e01e00092004801002400201120800,
  0xc080401324200413000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000001000400001000100000005800010800280000400850080400400400001004880100040400d0323a22d036fa01c93c26abc8b4e288fc78de00ee3412003044ae0122442e00d4b2bfefd776fbcdc93e7eefcab6f6cdfe7adeccfeb612cd3264eed93264aee8f5b6bfffd7f6fbede97f7fefebffffedff7fdfcffef793cf337eefdd3276effc02601e01e000a2004801002400201120800,
  0x10000000000000000000000000000000100000000000000007b3c3e66fad63e4dd25ebc6fda969eccfa5abeee7bb0bec5f83897e7f0f0b54400201201200802004401002040201130800]

private theorem passed2_4 : rows2_4.all verify = true := by decide +kernel

def words2 : List ℕ := rows2_0 ++ rows2_1 ++ rows2_2 ++ rows2_3 ++ rows2_4

theorem data2 : words2.all verify = true := by
  simp only [words2, List.all_append, Bool.and_true, passed2_0, passed2_1, passed2_2, passed2_3, passed2_4]
end

-- OctPriceData3
section
set_option maxHeartbeats 14000000
set_option maxRecDepth 4096

private def rows3_0 : List ℕ := [
  0xc0804013000000000000000100000000000000000000000000000001000000000000000000000000000000010000000000000000000000000000000100000000000000000000004400000045000000000000000000000044000000450000000000000000760c22e6fea6224ddc18a823dc908a00fe6a226e76c022c5dc188a23dc90a800761c7ae6feb63e4dde7eb8ffdef6dedcfe7ab66e76d0f2c5fc18de77fc90b85401501b01b00802004401002080201130800,
  0x10000000100001001000010010000000100000001000010010000100100000a63cfa66aed6fa4dbe5ec86f3e96eaccae5af2eea6b0f2c51c386ae79cf04844002010010008020044010020c0201130800,
  0xa4a0848024200417c0804013a0842413a4802413a4842013a080201328200813a4a00413848004132420041300000000000000010000000000000000000000000000000100000100000001000018000000900001001200aa00120088001800000090000100300122003001003218aa223290aa019a1a88aa9a9288883218aa223290aa01b8380122b8b001007638ffe6fed6ff4dde5accefde96eeccfe5eff6e76b0ffc5fc3c6766fcf04544767effeefef6ffcdde5eccefded6eeccfe7effee76f6ffcdfc7c6766fcf44544ffffffeeffffffcddf7feeefdff7eeefffffffeeffffffcdfd7f67effdf767ee0a601901900802004401002100201130800,
  0x1000000010000000000000000000000010000000000000000a63a7e6eaeb63e4dfa7abc6f7af6deccea7ebeeee2d0fec51c1cd7e69c90b5c400201001000802004401002140201130800,
  0xc080401384800413000000000000000000000000000000000000000001000000000000000000010030380a6a8a822405485a182220b40208061c3022a3c0b281101888a690904140763a7b6faea7ff4ddf7bb8667ff6eeccfe5eb6e6ebc0ffc5fc3cdeee9190454402301501500802004401002200201130800,
  0xa4a0848024200417c0804013a0842413a4802413a4842013a080201328200813a4a0041384800413242004130000000000000001000000000000000000000000000000010000000000000000001800080090000900540000005400000018008000900081001001000010010076182a6e76902a4dba5caa22bad4aa007618a2e67690a2c5ba18ab22ba90ab0076782b6efe962b4dfe5ceee7fef6ee4cfe1ea3e676f0a3c5ba3aef6eba90efc4fe7d3b6efed77f4dfe5deee7fef7ee4dfe5ff7e6fef5b3c5ba7fef6fbad5efc4ffff3beeffff7fcdff7feefffff7eeddfffff7eeffffb3cdbb7fefffbbf7efdc0a602102100802004011002400201130800,
  0xc0804013a0802013282008130000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000001000000000000000000100000001000010000000100000000001000000010000100000000000000003a1a30023ad63001a20af4c7a282f444185c280a1890280180087546808075447a1a7866fad63e4da21efcefaa96fe4cbc5cbeee3c90f8c5a858f766a0d0f5c47e7a7866fed63e4da61efcefaeb6feccfc5ebfee7cb6f9cde87af766e0d2f5c403602302300802004041002400201130800,
  0x1000000000000000000000000000000010000000000000000020000000200200100000000000020000000200000000001020020000200000046583822d69638090b1c242a12f06000923820a202902001121af1220b90b580d6597866de973c4ddf7cfcef5ef6fc4cde3fbceed6f1f8c51a1af5679b90f5c4d75f796fdef73fcdff7cfcef7ef6fe4dfe3fbeeef7f1f8c51a7af7e79b96f5cc00502002000802004141002400201130800,
  0x1000000000000000000000000000000010000000000000000de383a66ded63acd760cfeff7684fedcfc5eb2eefcb0b2451048fe6710c0fe4400201001000802004181002400201130800,
  0xc0804013a08020130000000000000001000000010000000000000000000000010000000100000000301012003810120120100201a01002003810920030109201a0100a0120100a007c589a66fc969a4da07cceefa8f6ce4cfc3e92ee7cf092c5a81a4e67a0904ec47e58ba66fe96de4da67cceefaef6ee4cfc3ed6ee7cf0b2c5e81a6e67e0904ec402401a01a008020041c1002400201130800,
  0x10000100000000000010100000000000000000000000000000100000000000001002238326a909018492b0ca0a210d60a806a588222d8f03801aa4aa6269090050476387a6edf96dfcdaf0cfee77ef6eeddfe5eb6e6fdf0b945ea6bfe6e9190455400401701700802004201002400201130800,
  0x100001010000000000000000000000000000010000000000000100d658ba6efed63e4dff7ccee6aea6be4cfe3ed6e63cb0b8c51a1a6e6ea0c0f5c400201101100802004241002400201130800,
  0x40100000100000000000000000000002000800000767c3e6ef6923a4dea48ffe6ebe2fe4dde1ebc66ded298cdb23a4def1ab2efcc00201101100012004801002400201130800,
  0x100000000000000000000000000000000000000000000000000000000000202010000000000000000100001000000000010000042080242209010018200aa62a100b20100180842a83010010010004300100000661a7a6ea6f4324da22efae2ab84fa49f8389a62b8b49809505ccfef10d4458cf75e7a6efef43e4dbe2ffeeeafb4fecdfd789a66fcb4fecdd55cefff1cd4cddc00501d01d00022004801002400201130800,
  0xc080403324200413000000000000000001000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000001000000000608208012000084034808460840024414200802802008041608480312004804165820e472b032c58b682a668ac02ec4d43098e698f008451618482312904c04765a32e4f6b032c58f6aaa6eaac02ec5dc30b8eedcf098459618c8633e906e44775a36effef432c5bf6eba6fbfc4bec5dd7abcefdcf49a45b71ec96f3e96ef4c02602002000082004801002400201130800,
  0xc08040130000000000000000010000000000000000000000000000000000000000000000000000000000000101000000000000000000000000000001000000000000000030080020348000010100800020000001100080221480800100100025009200083658926676923249ab08fe26ac82f609dc1898663cd29849183a426f149240c8fe7cf26e7792b74daf48fee6aee2ff49fc1e9a66fdd2fdcd5c3b66efd5b244cc01501b01b00092004801002400201130800,
  0xc0804013fe1ab46e76b4f24deb2efe66ea94fe4dde78b066dab49acd3a5c44efb2d466cc011012012000a2004801002400201130800,
  0x1000000000000000000000000000000010000000000000000201c20a028540081001e006100964048481c08a340042881000e4161003601403d3efca63e56bc8dd61e3cedded6dccd7e5ebaab7d36fa813e3ed1e136f631c07dbefee77ed6becdd6de3eeddfd6decdfe5ebbebfd36fbc3ff3ed1e3f6f631c200401c01c00802004401002040201140800,
  0xc0804013a080201300000000000000000000000000000000000000000040000000000000000000000000100000000001000010010000000000000000004010010000000100001000100034001040140140001001480010004000100240c030011800140110001400700eb4a278e634895a2e3ca958261c88780e34a270c6b481588e1ca15a063c82700ef6e27ee6b6c9da6e3cedde26dccd7e2eb6eb70c6f6c1de8edce1da063cc2702ffeef7ee7becdda7f3eedde77decdfe6fb6ebf0c7f6c1fe8fdce1fa073cc2783ffeef7ff7becddb7f3eefdef7fecdffffb6ebf8f7f6cbfeaffce9fb273cca02702302300802004401002080201140800,
  0xc0804013a08020130000000000000000000000010000000000000000001000000010000100000000109c00e0181430c1001e002108162000981c32e0901402c1081e202100560002b09e7ee2bc563ecdea1e8eedea56eec9fc5e36e0f03676c10a3eece10af68cc2b9befeefbfd67ecdeb5eefedefd6ffcdff7e7febf936ffc12f3efce32bf6ecc2024016016008020044010020c0201140800,
  0x400000004000000000001000000000004000000040001000000000000000030befee63e567ecdda1eccedded6eccd7e1e7beb7036fbc1be3ee1e1baf6c1c200200f00f00802004401002100201140800,
  0xc0804013a08020132820081300000000000000010050000100000000000000000050000000000000000000009818b2e2989032c1565e08615c562848b81832e0b870b2c01c1e216116160140bc3efee2bed6bec9d65e0ee3ded6eec9be1eb6e2bcf6f6c13e9eede936760dc2bc3effebbfd6bfcddf5e2eebdedeeeedff7eb6e7fcf6f6c13ebeeded3f7e2de203402002000802004401002120201140800,
  0xc0804013a080201328200813000000000000000000000001000000000000000000000000000000000000000000000000000010000000100100000000000010000000000000000000000010001008182810001809202210812022108050481020500010010002108000421080380e7eaa38663e8da22e98a1a2a6d889786e36a678067681820ed8a982c698803c0efeea3a767ecda22efee3aee6decdfa7e76e6fc86f6c18e0edded82c6fdc07caffeef7f777ecdf77ffeebfef7decdff7f76effca7f6c5de3fddedd7d7fdca03601d01d00802004401002160201140800,
  0x10000000000000000000100101c5aa20a263001581a1c600626ac89701c10a2f1c4c0c1781c1820020681c030befeebbea67ecddb5f3e63ee66eecdfc5eb6e6fdc6fac1fe3edced0e46c1c200301601600802004401002200201140800,
  0x10000000000000000000000000000000000000000000000000000000000000001000000101000010002100000000000000000800010000100020000001001003d0c38a210543e49202e30a0d4944289686e90e210344201088e10e0129441803d0cfcea5c543e49e26e3ce0de96eacdfe6eb4e6f036fa810e8edcecbaf6c182fd3efeeb7ed63e4df67f3fe3ded7eecdfe7eb7e7f177fac12eafdcedfbf7c1c200501e01e00802004401002300201140800,
  0xc0804013a08020132820081300000000000000000000000100000000000000000000000000000000000000001010100010101000000000010000000010101002101010000000000000000000301c98ca3014d8c9a80e0467a8466440301cd2c230d492c1a80e6160a8060140305ebeea3c16fecdec4eeee7eec66ecdbc1ef6e6b0f6b6c1ae0e6bebac86ebc075febeea7e56fedded5ffeefeff7fecdfe3ef6e6f5f6b6d3bf3ffbebbd97fbc803501d01d00802004011002400201140800,
  0x100000000000000000000000000000000000000000000000000000001000000010080000000000000000000000000000100000000101e080010521801920e002190822000501e180850020801c00e2021c24200003a3efce23e563ccdb20efcedbeb63ccd7e1e3ced7a76fcc3de0e31e1d246f1c07abfffe37e77bfcdb61efeedbef67ecdfe7fbcedfaf7fccbfeee71e1f6c6f1c200501a01a00802004041002400201140800,
  0x100000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000102000800001202808032024080010000020100010010008000000040000901e74ea9e9694c93c2cdee338a4fec8fe3e92e2f0b672c1180cfbeb1c44dbc0d11e7eeaded69ecd3c3edeef3ea6fecdfe7e96e6f1f676c15ecefbeb5c46dbc000501d01d00802004051002400201140800,
  0x100000000000000000000000000000000000000000000000090102080905440811128282018242808105040801034208118082121110421009a1eb4e29ed6f4c5373eece73e266ccdfe7ef6e6fab6b6c15e0e69eb5746e9c0dabfbfebdef7ffddbfbeeeefbefe6ecdfefff6e6faf7b6d3de4e6bebdfdeebc000401901900802004111002400201140800,
  0xc0804013a0802013414001130000000000000000000000010000000000000000000000000000000100000000d0141c60d0101c09020c1ca100001c889014106090301000000c18a102401880da3efee1de56becde60efeedeee67ecdfe5eb6ecfa36f6c20eee7ae106c6fac003301601600802004181002400201140800,
  0xc0804013a08020130000100000000000200000012000000000000000000010000080000100000000701a18c2741618c1242a500320261000341a18c0309618c1208a100324065000701e7eea7e969ec9ec2edae3ec26bacd7e1e9ce270b67cc1ac8eb0e3ac46d0c0791f7eea7ed79ecded3edfe7efe6ffcdfe7f9ceef9b77cc9afcef1ebadd6d1c202401c01c00802004191002400201140800,
  0x1000000000000000000010000000000000000000000000010000000000000000180303cb0e296964809390c0c62ec26c009581a34a2b2b63000580e38ea020601c030bffeeade96dfcdbd0cfee7ee66eecdfc5eb6e6faf63cd1fe6e3aea0606c1c000401a01a00802004201002400201140800,
  0x1000000000000000000000000000000000000000000000000100000000000000100000000000000000000000000008000000000000001001016582030148e89132e50a022e62c411c1e18283076b281588e10218084a380da1e7ee17e16fecdb72edeedeae66e4dfe7e9cecf076b6c15ecef0e1ac86abc000401701700802004211002400201140800,
  0xc0804013414001130000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000008000000000000000000100010000180000101000014000400010000000301010a03000100000082020818401804a1ed88a34561cc9420e6c6238a62cc93c3eb2e270343c400a0e3022d58401c0da5efeea7c56decde66efee6bca6eecdbe3eb6e6f0363cc10e8e7a6bfdc481c0db5ffeeb7fd7dfcdf77ffee7bef6ffcdfe3ffefffcf73cdb2fbf7bebfdd7f5c202601b01b00802004301002400201140800,
  0x1000000000000000002000100000000000000000010100000100000000000800100010070dc10609ed67ac16c0e9ce918266a093e1e9ca092b6b281a82cb0a05342434070fe7e61ded6fecdec4edfedbe766ecdfe1e9dedfaf6b6c1ae2ef0e95756ebc000401701700802004311002400201140800,
  0xc08040132820081300000000000000000000000000000001000000000000000000000001000000000404100000141081000000000140000110120000809210000404000100040000343c3aa230149a89704c40e0f9e65089961e1c649a961a09242641e1ac26c0c8743ebeee3a16fa89fc5e78e3ffe67ac99e1e7e649ad61ec9a62ec9e9ae26ebc875ffffff7e76fedbfc7efbe3fff6fac9dfbffeefded7dec9b72ffbe9aef6fbc802501b01b00012004801002400201140800,
  0x20000000000000000000000000000000000000180000000000000000000000002008100020000000850801050300080042220018430005012002010103001420201a100028080709ef8e230543c89b40e7a22b9843e09f21e18e078763801420621e142428580729ffeea7c763ccdbe0efee7bd863e8dfa3eb8e0fcf6fccbc20e6ded4e46cdca73dffffb7ef7becdbebfffefbdd63ecffefffcf1fff6fccfc64f7defcf56fdce00601c01c00022004801002400201140800,
  0x1000000000000000000000000000000000000000000000000981a02a210509041a8081c2809a03c41181a12a850121000080a00a100208080b83ef6e2f6d6b2c5b80e7eeebfa47ec5da5e3ee8ded65ec56b6ec5e16667e5c400301201200032004801002400201140800,
  0xc080401300000000000000000000000000000000000000000000000000000001000000000010000000000000010000000000000000000000000000000000000100000000101cb280083430c1110c0022084410c1183018400cb218c00000048102024080701cbee63c36bac1b96c3eeb3cc638c1da3e3ee81ef658c1e68e0ee12e06ecc0787efeef7f76bec9bdfe7febbef67ec1db3f3eefdef7dec3ff9feee1ee57eec201501901900082004801002400201140800,
  0x10000000000000000000000000000000000000000000000000000000000000001000000000000000000000001010000001000000000001000100000000000000100020008b09eb2e23416b4c9990c366290e63e49da1e1c60f6d63c89082ea4e944268488fafef6eef556b6c9bf6efeebbce6ffc9fa1e1ce7fed67dc94e2fe4e95776e5c800501601600092004801002400201140800,
  0x10000000000000000000000000000000000000000000000000000000000000001000000000000000000000000010000000000000000000000000000000000800100000000101410a05014d20139001820f0004801181e102010160000000c80a1224400087c1eb6e2f034d289fd0e1ae3fc04fa099c1e74e0dab6120c2a0ec0ed2246828cfc9fb6ebf276f6cdfd2e7ae7fe86fbcddf7ffee0daf61fcd2f4fc2ed2656e2cc00601c01c000a2004801002400201140800,
  0x1000000000000000000000000000000000000000000000000000000000000000100000000501c18a2305418814502288058801a01141e1820b2941801000a80a100220044763ebee27856fec5ff0e7aeffca67ac5fe5e5de8fa963cc586fee8e58e66c8c4004016016000b2004801002400201140800,
  0x10000000000000000000000000000000000000100000000101c52e2307412810908646408002445901e506090d61809062c406924248808fa3ef6e3f576b6c1bf2e7eefbc86fec5de1e7ee9dbd69ec9262fcbe9ae26e9c800301501500812004801002400201140800,
  0xc080401328200813414001130000000000000000010000000000000000000000000000000000000000000000100000000000000001000000000000001000000000000000000200010002000010103480001030800100000200000001101e0000021200010002000102020000301cb4a61010b081710e3a0a62c67a01303e1c003eb61009000e2da102060188fc5eb6e6f216f6c1fd4e3aeae2e67ac1b83e1ca0beb63889400e2da94e46c98cfc7fb6e6f357f6c1fd4e7aebfee6fac1fa7e1ce0feb6fccd474eaded4e46edcefe7fbeeff3d7f6c5ff7e7aebfef6fac9ff7e3cf9fefefcdfd75ffdefcf57fdce03702602600822004801002400201140800,
  0xc0804013f7c037134140011300000000000000000000000000000000000000000000000000000001000000000014100000141000000800200100000100141000001410000208002100008000301c10a01014b088380c386111241049121e182018361000620c48214104c0007cbc36ea7054f6cdbc0e3ae7bda63acdda3e3c6cdcf65c43e20ecee1eb06ee80ffbeb6eaf056f6cdfc1e7ae7fdf67acddb3e3eecdef6dec3e68fcee1ef07eec2ffbffeebfbf7f7cdff3e7beffdf6fbcdfb3ffeefdff7ffcbf7bfdee9ff57fec203601f01f00882004801002400201140800,
  0x10000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000100000000000000000000000000000100000000701c98a250141081780c382259843001701e182052961001402e80a942260088751ebee27a76fec5fc2ebaeeff867ac5fb1e9ce4fed67cc94f2ea4e94666c4c800501601600892004801002400201140800,
  0xc0804013000000000000000000000000000000000000000000000000000000010000000000000000000000000000000001000000000000000000000000000001000000000000000000000000000000000100000100000000000000000000008100000000301cf2a03814be81a8047aa2bd601e811e3610e018b21cc82e4e40e120460088717efee77c16bec1bc4efeebbde67ec1de7efee0daf61ecd2e4ec2ed2646e2cc015017017008a2004801002400201140800,
  0xc08040132820081300000000000000000000000000000000000000000000000000000000000000400000100000000000000000000000000100000000000010000000000100000040001010020000400101040000000400010000000000905001000641c1000600c0701c9a8a301472c1990c362290845601f03618209a965841240649c1040600c074febaea7a167ac9bd2e3eaf9c8676c5f87e98e8feb678c3a62ecbe9ae26ebc876febeea7a57fec9bf3e7fefbc96fec5fa7e9ce8fef7fcc3a62ecbe9ae26ebc87ffebfff7ef7fed9bf7e7fefbcd7fec5ff7ebdfbfef7fcdfe62edbebafe7fbc802702002000c12004801002400201140800,
  0x2000000000001c30a0000418810100002020e01001101a0000101210010002202100020000109ebcaa30763c8df10e30eaf8e678c19e1e7c609ad61c41420e25a94a464d8072befeea7c76becdffce7aebfef6fac9de1ffeeddad7bec1c65ffdedcf47cdce00401901900c22004801002400201140800,
  0xc080401300000000000000000000000000000000000000000000000000000001000000000000100000100001000000000100000000100000000010010000000100000000701cd8e23834b881580e30e639863885721e58603a963809460ac0e126028880705efee67e36bec1fc0e3ae7fde67acdfe5edce0fa963ccde68ecfe1ee06aec201401401400c82004801002400201140800,
  0x1000000000000000000000000000000000100000000000000000000000000000140000000101c72aa701492c1382c682a798428419a3e5020d09618414a2ea4a94226c488fafef6eef517b6c9fd2efbeeff863bc5de7e7ee8dbb79ec74e2ee4e94667c5c800401501500c92004801002400201140800,
  0x1000000000000000000000000000000000100000000000000000000000000000100000000301a90601012b041b80a5a2091460201b81e1020bc564001200e80a900462088fc9eb6eaf076f6cdbc4efeebbde67ec1fa1e1cecfed67cc12e5ec2ed2646a2ce00401601600ca2004801002400201140800,
  0x800000000000000000000000000000000000000000200040004001200000000080000000000000000100010000000000000000252eb02252545205b02e2522829282cdcc4e96e2ca11cac1964ecce2c1b0c1003d7ef6ef7e5e7e0df67e3defde97decdde7ebfeefb3bfbc1bf7edeeef1f9f10200401701700802004401002040201200800,
  0xc08040135040101384800413050401130000000000000000000000000000000000000000000100000000000000010000000000000000000100000000000000800000000000c100810000000000010000300efa2a52065205fa0e302a542254c49068922a34c134819268902ad401d400306efaee76ee7685fa6e30eedea6deccde7ebeeef6c5f6c1be7edeeefc09fc00337ffbef7fff7feffb7f33efdef7deddde7fbfeef7eff7c1bf7fdeeefc8bfc9204501c01c00802004401002080201200800,
  0xc0804013504010130000000000000000000000000000000000000000001000000000000000080000c07e9266bc90bc04927ec066a014a085e8187222f431f4407218e8220c990c02c17efbeebed6be1dfb7ec1eeee97eeedee7e7eeef635f6c17e7eeeee0cf90c02023019019008020044010020c0201200800,
  0xc0804013848004130504011300000000000000000000000000000000000000000000000000000000000001001064000050102001000041008090008008480000001000018000002200100100307e66e25654ba0dba3acd0e949680ccdc4c76263638aac1b23ac4a2d0f00100307ef7ee7ed6bf0dba7acdeede96eeddde7e7feef639fbc1ba3eeeeefcf00102bb7ff7ee7ed7bf9dfb7ecdefded7eeddde7e7feeffbffbc9bf7efeeffdfd033a03501e01e00802004401002100201200800,
  0xc08040130000100000001000000010000000000000000000008000810000000000000100c014d6aeb6a6300df20a192864669cc5a03a9622d2c8b8c1747cd28a0c00f102c07ef6efbfa77e0dfb7f3deeee66deedee7ebeeef6c9fac17e7edeee0d81f10201301601600802004401002140201200800,
  0xc080401350401013181008138480041305040113000000000000000000000000000000000000000000000080000000000000000000001000000000001000000000200080100010000000008010001000800080001000102228002805100010220022008010001022900190811000102280c18000983e302a6e246e0d303e982aa0a6a080987a122a920192c1127a982ac4c1c400dc7eb6ae7e767e0db67edcaeaaa7aac5dc7e7aeaf609f6c17a7edceaccc1cc00fc7ef6ee7e7e7e4df67efceeeeafeeddde7e7eeef789f7d57e7edeeecdc5cd00fd7fffef7fff7fcfff7ffdeffffffffdde7ffffef7cff7ddff7fdefecdefcd9205702702700802004401002220201200800,
  0xc080401350401013181008130000000000000000000000000000000000000000000100000000000000000000c00c800250105004800cc0020094008400002020001100012000002000900000c00efaae7e547e0dfa0ec0ae9e949e85ee6e7e263a333ac17e6eee2631983100c97efbef7ef67e1dfb7ec9efde96deedee7e7eeefbbffbc97e7eeeeef1f9f18603401801800802004401002240201200800,
  0x10000000000000000000000c48f66292929201f6480c62d850d84480488e2230f130c08e488022351035000c7ef6efbfb7bf8df67e0cefded6deedee7ebeeef6f9f6c1be7eeeee3d313d4200301801800802004401002260201200800,
  0x10000000000000000cd4eb0227650be0d224e10ee9296c8ccae6292a23238eac1325cdc4eb0f00100cd7efbef7ed6bf0df77e31efde97eeddfe7ebfeef739fbc17e7edeeefdf1010200301901900802004401002300201200800,
  0xc080401301000000000000000000000000000000000000000000000000000000000001001518520aa6a65005b43ec0002464d0c48418782830c8d2c1143280aa0c00d1003d7efaeebea77e0df67ec0eeee66deedde5e7eeef6c9fac1be7eeeea0c81f10201301901900802004401002340201200800]

private theorem passed3_0 : rows3_0.all verify = true := by decide +kernel

private def rows3_1 : List ℕ := [
  0xc08040131810081384800413100000000000000000000000000000000000000000000000000000000000000010000000181000088000010200400004100808000010008180000020008180801074a2223a161e4c9c0e6522e2e4e045905c8c08b210d081d86066628a818380387ebaee7e167e4cdc7e67eeeae6e6459c5efeeef2f8f681ff7e666eab81a390f97fbbef7e7f7e5ddd7eefeeeef7eedd9f7efeeef7fff791ff7f7eefab9dab9003501c01c00802004011002400201200800,
  0xc0804013181008134140011300000000000000000000000000000000000000000000000100000000000000000008c02a305234040244c1063082b4048618100218002881060a2022408180c0327ef0af76567c0dc65ef5e6b6a6bc0dde5eb8aafc10bcc1ee7e78ead1c9f1c03b7ff8ef7edf7e1dce7effeebebfbe9dde7ebeeefdbdfdcbee7efeeef1dbf1c203401c01c00802004041002400201200800,
  0x2000000000800000000000000000000000000000000000000000000000010000207c12229494d2856c4e972abe209a8cfc1896a2b0b8d241206ccc2853415240b87e7befded7deadec7ed7eebeb7be8dff7e9eeff7f9f6c16e7efeee5b695b6000301601600802004051002400201200800,
  0xc5844113c0804013c5c0051384800413414001130504011300008000000000000000000000000000000000000000000000000000000000000000d000000000800800000200000044000080000080000100000020000100001008f00810801884cc0e8006200418c4c010960080d010018068666012011000314cfaee32945ccdcd4ed46eb244bccccc5c96eeb2f1d401cc6c76eeb201da00317efaef7e967ecdcd7ef6eebe66becddc7ebeeef6f1f603cc7e7eeefa01fa00317ffbef7f977ecdcd7ef7eebff7beddde7ebeeef7fbf7c3ee7e7eeefb89fa10b77ffbefffff7feddd7fffefbfffbfdddf7fbffff7fffff7ef7fffeffbfdfb3a06702a02a00802004081002400201200800,
  0xc080401384800413000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000100002008100210001000010080000020000000000000000808012000000000810080a22e30aed406da4d674c906a94e2b844ae7210a2fc18bc01662cf2aa50815080bb7e70eede17de4de77edceebee6becdfe7e9eeefd79fc816e7effee5181508002501901900802004091002400201200800,
  0xc080401341400113000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000100000000000000000000010000000000000010000000000000002000000000090000907410668c1492049138022acca44204b0189600b230f2c03028a62008c902c0f87e3aeede56de0df57e866aeea6ee0db87cdeeef630f2c1787ceeee0ac90ac0f87e3befded7df9df57ed7efeeffef1dbe7edfeef6b0f7c37e7eefee0bdd0bc202601c01c008020040c1002400201200800,
  0xc08040130000000000000000000000000000000000000000000000000000000000010000121a30020092348093004000a000a08492409000180838011a020002804180407a7eb0ee7ed67e8cd77eeceeeea7ee8d9e7effeefcb9fd41fe7e6eeea041a140013014014008020040d1002400201200800,
  0x1000000000000000030300020109080010008230800c480441050000230b020011000220000818080b2765126dad2da8d984c672ae6c4e6459a561c6e3cb0bc41d454666eab81ab80ba7e736eded6de8ddd6ee7eeeee6ee4dfe7e1deefcb0fcc3ff7e6eeeab91ab90bf7f7bfededfdeaddd7ff7efeef7ee5dfe7efffefdbdfdfbff7f6eeebbbbab9000502002000802004411002400201200800,
  0xc0804013534013131810081300000000000000000000000000000000100000000000000100000000000000008000000280800080800000000080100010100000008000010000002001810000d00e302a8090908dc0041122b4a03c0410100a02428842012468102841814040f07e382e96929ecdc27e3d6eb4a6bc0db65ade2ae7b87601a66c586ec1c150c2f07f3a6fd792decdc67efd6ebcbebc0db67edeeaf7fdf601ee7e7eeef1c9f1c2f37f3aefdfd7defdd77effeebfbfbe8dbe7edffef7fffe41ee7e7eeef1c9f1c2ff7f3eefdfffdffff77fffefbfbfbebdbe7ffffff7ffffedfe7efeeef1d9f9ca03702402400802004441002400201200800,
  0xc08040131810081300000000000000000000000000000000000010000000000000000000000000000000000000000001000001000000008000009000000000010000800000010000301880a03414200500489182122202800008908018500881200890a0004100007838a0a834163445c44ed5ce3a26ba85860ed4a27870e8816a2ef4a25a414b407a7eb0ef7e167e4dcc5ed7cebe26be8d9e7ef6eef8f1fc836e6efeea5b415b407b7fb2ff7ff77fddee7ef7eebebfbe9d9e7efeeffdfdfdd36f7efeef5bc75be002602102100802004451002400201200800,
  0xc080401353401313848004130504011300000000000000000000000000000000000000000000000000000000000100002000000000000000000000000000000000000000000000000000000000010000b208200090448005c10880009040904400005400003008810008628000010800f22e302692469a05c54eb6ea9246bad4227ad4e2f038a8c12c6c66a2b001ba00fa7e30afd657de0dcd7ef6eeb676bedcbe7ed4e2fc39fcc1ee7e66eefa09fa00fb7f32efded7decdcd7ef7efbef7beddbf7edeeffd7bfcd1ee7e7feefb09fa12ff7fb3efdfffdeefcf7ff7efbff7beddbf7fdeeffdfffcd9ff7effeffb7dfbb204702502500802004481002400201200800,
  0xc5844113c080401300000000000000000000000000000000000000000000000000000000000100000000000000000001000000000080000000000000000000010000000000810080100eb02a10801885a10688022080300804109a0aa69036016e20902850815080707eb8ee7ed67e8de77ecd6ebce63c4c9c7edaaaf6b0f6436e6edcee50915080f97fbaef7ed77eadf77eddeebfe6bfcd9f7efeeef7b5f7c36e7effeed3bb539802501c01c00802004491002400201200800,
  0x1000000000000000000000100000000000000000010000080000000000000008100001030102010800085010040000a800204800090003890b00010002402088100c03876f0e67c9674851d5ec0ae6ea6e605da549666fcf0fc017876a6a20ac10ac23a7ef3ee7e977eedfd7ed7eeeeb7ef8ddf7ebeeefcf8fd017f7eeeee0ad90bc200501c01c008020044c1002400201200800,
  0xc0804013000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000010000000000000000000000000010000001c38028016d000110800008020c004901802008200120190082000a0410040b07e386ed216d64dd33c4c2ae424e4859e581e0ab660b683fe782a2aa041a060b07e79eede16de5dd77ecdeeee27ee9dfe7e9eeef679f683fe7e6feea155a06001601b01b008020044d1002400201200800,
  0xc0804013908010131810081300000000000000010000000000000000000000000000000100000000000000000400102002000201004004000043000010000420008000810440000000020000144c342212101209844c5422a0d3a041344c142290929089544c8422a102a110747ebe2e7e327e09cc4ef6eefaf3fa41be7e742edcd2dca9f64ecceeab23ab90747ebfee7eba7e4bcc7ef7eefaf3fac9bf7e74eededadea9f77ecceeaba3ab98f57ebffeffffffdbdd7ef7eefbf7fbc9bf7ef5fedfdfdff9f77eddeeabe7ab9803602102100012004801002400201200800,
  0x10000000000000000000000208da4a30443001c020e22292859201da08024a10301085e220c02200010084127efaee7c747c0dee7ef6eebeb5be0dfa7e12eefcb5fccdf67eeeeecdc5cdde00301701700022004801002400201200800,
  0xc0804013d3c013139080101318100813000000000000008000000000000000040000000000000004000000000000000010109020401040810808180820032004901010200000000518080808400140003850b822521452818808388aa2a3a285b8503822c080c0453808888a61056100b85efaa2f21cf281c85e3aaaa6a7a685fa5eb8a2d686d6453a5ec8aa610d6150b87efaeef6ddf685cc5e7eaebea7be85fa7eb8eedf96dfe57e5eccae654f6554b87efbeef7dff7c5dc7effeebfb7bf85fb7eb8eedfd6dff5ff7edcee676f67d4fb7ffbfff7fff7d7df7fffefbfbfbfd5fb7ffbffffdffff7ff7fdfef677f67f404702202200032004801002400201200800,
  0x100000000000000000000000000000000000000000000000000000000000000038000000000081010800000000008100000000000000000000000000000100303cb288325670c1cd0c22e8a2a670c1701accc88c96fc01701a8ca8cc660100327fbeee7e56f6c1cd5e7eeebea6fac1fa7edeeede96fe03f67eeeeeee66013000401a01a00102004801002400201200800,
  0x2000000000000000020000000000000100000000000201001000000000000102200000000001009806966e52743049a12652429684ba49b87c506294b49089326e844e4044a9989b7ebeeef6fc7e49ef7ef6eabe94fb49fa7f74eafcb4dfa97f7eccee44dcab9800401701700112004801002400201200800,
  0xc0804013d3c01313414001130504011300000000000000000100002000000000000000000000000000000020000001004050b0203410320181403424b0c09001b25e102490d08080104ca02020004180d070f22af61a7e0dc552f6aef2e2bd0dbe7e10aed0d2d4cd7d4ee02a202ac1ccfd7ffaeef69a7f0dcd7ff6eefae2bd0dbf7e12eeded2fdcf7d4eeeee22aacddeff7fffefffdbff8ddd7fffefffffff9dff7f12efdedfffdfff7eeeef22fbddfe04501e01e00122004801002400201200800,
  0xc080401300000000000000010000000000000000000000000000000100000000000000001458b0a2303016850348000280c092859218082200f010051618008208000714545afaee3a303685af6a3aaefac0be85be78b8aef8f09c653678c8ee88006754565efbee7ff1f787ef6e7feefbd1be85bf7fb8eefcf1dee5f67fccee88d167d401401d01d00132004801002400201200800,
  0x8000000000000000800000000000000000000000040204021002010004002400c000010204000400d000810004002400000080905cf2267e127e49ed6c7c24f0e3f049f25c9026dcd2dc897c6ced24a123a1889a7ffaef7e967e5bef7e7eeefaf7fa59fa7f9aefded6de997e7eefeeabb7ab9800401801800212004801002400201200800,
  0xc0804013b890281390801013181008134140011305040113000000000000000000000002000000000000000000000000000000020000000000000000001000000002020202800200000000000090000102020002000000000028b04270707005000a7242b280b204b028004200b00081720a004200400080fc7ebcea7c747c0dcd6e7eeabe95be0dbc7efceafcb4fcd57e6ecdeacd55cdc4fefebfff7ffd7f8dcdfe7fefbfbdbf8fbffefefffebdfeff7ffecdefcdfdcdde06501601600222004801002400201200800,
  0xc0804013b8902813d3c0131390801013181008130008000200000081000800200000008000080002000000400008002000000040505a9aaad210d2858858f2a8ba25ba849a5a50aa98149845f25888a840214044567ebeaaf65ef695ed7cf6aabea7bea5be7e56aade96de65f67cedaa656f65545f7fbeeffefffed5ff7effefbfffbfe5be7f5fefdfffdff7ff7effef7fff7ff405401701700232004801002400201200800,
  0xc0804013d3c0131390801013414001130000000000000000000000000001000000000000000000000000000000010000000000000030000000000000008100010000000000b00000000000000001000014009000103010c10400000080c180c19000140014f0140000000400040104009c7cb2e6723172c1ac7c72e6b2c1b2c1b27c9ce69cf19c00727cace6ac01ac00de7ebeee7e397ec1ee7e7eeebec1bec1be7edeeedef1de337e7eeeeeee09ee02de7ebfef7ffb7ff5ee7e7fefbff5bfd5bf7edeefdef7def37f7eeeefeef9eec204602202200282004801002400201200800,
  0xc0804013908010130000000000100001000000000002000000000000001000010000000000020010747ebeeef693f64bcc7ef6eebee3be48be7e74eefcd3fca9f67eccee44a3449802201001000292004801002400201200800,
  0xc080401390801013414001130504011300000000000000010000000000000000000000000000000000000000000000000000000000000001000000000000000100000000000000040000000000000004102ad822900490018008b000f805f801d82a10229004908cb00880000005008c107efa6af634f605ee6ef66afa85fa05fa7e106adcb4dcccf66eee6a220522cc127ffbeff7f4f73dfe7ef7eefb85fb0dfb7f12efdeb4decff77efeee32c532fe04501e01e002a2004801002400201200800,
  0x100000000000000000000000000000001000000000000000400000000000000010000000000000000000100000000000500003018b28032043284400a32a2b283b285b218308070807005320a40a200070014b85efaae7e567e84cc7e7eaefa83fa85fa5eb8aefc92fc757e7eccae88478854b87ffbef7f5f7fc7cc7e7feefba7fbc5fb7fb8effc97fcf57f7eccee886f88f400501d01d002b2004801002400201200800,
  0xc0804013414001130504011300000000000000010000000000000001000000280000000000000008000000005c38f08a3256f0c18c38f08a32a6f0c1323830ed9c96fc013238cdce4c660100de7efaee7fd7fed1ee7efeeebfa7fac1bf7e32ffde97fe037f7ecdcfeee7013003301501500302004801002400201200800,
  0xc0804013d3c013133002104010541008800e026080800209900e0002b09080090002810200440108743efafff6747e49cc7e7eeebe84fa49be7e9acefcb4dea9f63eefee4444ab9802201301300312004801002400201200800,
  0x20000000000000000000000000000000200000000000000000000000001054beaef6123e05e0483c8ef2e2bc05f2583020d0d2b0cdf6448122202201cc127ebfeff79a7f0dee7e7feefbf2bf0dfb7efdefded2fdcff77ecdef22bacdde00301601600322004801002400201200800,
  0xc08040130000000000000005000000000080000500000000008000050000010000000104387ebaa83230b685405eb6a89ac0ba85ba7e540a70f09865125eab2808006754b87ebeef7eb1f697cc7ef6effac1be87fa7e54cffcf1dc657e7eefee8881675601301601600332004801002400201200800,
  0x10000000000000000000000000000000000009a5cfa6eb67cb685cc7ef6eefae1fa41fa5c9a6ebcb4bc45f67ecceeab21ab9800201101100412004801002400201200800,
  0xc0804013908010131810081345400513050401130000000000000000000000000000000000000000001000000000000000000000000000001000104000000020000100000000000050d250000000002000010040000a3020501050c1a06a322088018805300a0020d0d2d000326aa02000010040bc7ab26ad218d2c1ac7e366ebe85be8db27abc6ad6d3d601367eac6e000100c0fc7ebeeef61af6c1ee7eb66ebf8dbf8dbe7efceededfde01b67eee6ec94dc9c4fc7ebeeff7fbf7c5fe7ef6eebf9fbf8dbe7efcefdedfde31f67efeeecdddcddeff7fbfefffffffdffe7effefbfdfbfbdbf7fffefdfdfdf71ff7efeefcddfcdfe05702302300422004801002400201200800,
  0xc08040139080101318100813000000000000000000000000000000000000000000000080000000000000000000000002101010018000100080a080800000000200800080100080000020000054789a227c307c018c4c1282a6a3a6849a785422d0f0d080124c8c8201680144567ebeea7e307e89cc7e5eeabeb7be85be7e56eafcf0fccb5e7eccea276b2754d77ebfef7ff97fd9dc7e7feebeb7be8fbf7ed7effcf0fccb7f7edcee67ef67d403502002000432004801002400201200800,
  0x1000000000000000000000000000000009410720a32301c058d0c5222a2a0da81160830ee90b0c0c496488c8862640100de5efaeaf7397e0dcd7e7eeabea6fbc1bf7e30effcf0decdf77eeeeee6e7011200301801800502004801002400201200800,
  0xc080401300000000000000000000000000000000000000000000000000000000000001004438d0443612f285a50472229c84f049ba3a902a9090d044327a8428044ca188747efbee7e12f685ef7ef6eebe85fb49be7e9aeeded3fc477e7eccee444cab9801301801800512004801002400201200800,
  0x400000000000008000800000000000000000001018b402220022850044040280418001b4181002889088040444000281028180747ebceaf674f685ed5e7e6adae1da49bc7e74eadcb4dc457e5eed6a8b238b80747ebffef6fef695ef7e7eeffbf7fbdbbf7e74fefebdfedf7e7eefefab2bab9800401b01b00612004801002400201200800,
  0xc08040139080101305040113000000000000000000000000000100000000000000000000000000000000000010001000000000010000000000c1000110001000001000000000000000010000305aba06b096b005400e720ea0c1a041ba5a3006801280c4720e400eac01ac00307efaeeb4deb405ee5e7eeebed5bec1fa7e30eefc92fccc7e5eeeeeec09ec00337efbeef7dff7dfee7e7fefbfdfbfc1fb7e33eefdf7fded7f7eeeefee1bee5203501b01b00682004801002400201200800,
  0xc08040139080101300001000000800000000000000200000100000000000000000000000000000809058922a761c7605802ce22236a136009258902ad4a0d406e22c8022442144909b7efbea767c7685cc7cf6eebea3bec9fb7e9beadeb4de47f67cccee446344989b7efbef7ffd7f8dce7fffefbffbbfc9fb7e9befdfb7df57ff7fceef55f7559802401701700692004801002400201200800,
  0xc080401345400513050401130004000000000000000000000000000100000000000000000000000000000100205c120010101001840c1200848092813008100210b000844000890840000100307e96aa36383e05ec0c92eab6a4da817078de82d4f0d0cc727acdaee6660100317fbeeef6397f0dec7ef6eebea6fbc1fa7edeeefcf0decd7e7ecdefeee6011233ffbfeeffbfff8dee7effeebef6fbd9ff7ffefffdfddefd7f7fcfeffeff039203502002000702004801002400201200800,
  0xc08040130000000000000000000000000000800000000000008000000000010000000000983ab4223612f085880a66229884b849b05c4428d09098463222e526444ca1989a7ebeee7e13f685cc7e7fefbf85fa49fb7f74eedfd3fc47767eefee444cab9801301601600712004801002400201200800,
  0x1000002020000100000000000005000010000000008104400000000100009a7efaeef6fcf285ef7e7e6ebe84be85be7e74eeded3da89f67ecc6ea923ab9800201001000812004801002400201200800,
  0x1000000000000000fc3cbeaaf61ad6c1c97e7e6afae2fac1fa7e12eeb4b4b4c5f23eee2e05454dc400201101100822004801002400201200800,
  0xc08040131810081300008000000000000000000000000000000000000000000000000000000000000404800202101001810000200080000000208022009000050000800000010000040c920a121032018120b0a0d280b2410020b02214941445020c84aa40050040545e9aae7a303649ab2cb4aafac0f241ba3eb0aa9e9694451e3c84aa42ef6150577fbbee7e307e49ef7cf7eafad0fa49ba7eb8aeded6de657e7eccee63ef6754df7fbfef7ebf7fd9fffeffeefaf6fac9fa7ebceededfdff57f7fddef67ff675402602002000832004801002400201200800,
  0xc0804013000000000000000100000000000000011000000000000000000000000001000094063c2e9254b20dc40a3c2ad2a4b00df05830ccd0f088011268cd6cc001c800de7ebeeef6d7f60dee7e7eeefbb7fa0dfb7e30eedef3de0bf77ecdeeee09ee1401301801800882004801002400201200800,
  0x1000010049204101010018002042030805084100a1002089040816008090200234080747ebeee7e7c7e85cc7ef6eefa84fb85fa7e9aeefcd3fca96e7eefee4423449800301301300892004801002400201200800,
  0x100000000800000000000000000000000000000000000000000000000010000010000007ef0627e187e01cc0cf0809ea0bac1b43818221c809cc4066c0922204120c4127efbef7e1b7fc1ee7ef3eebee3bec1bf7efceedeb4decd7f7ecdee22c522dc004016016008a2004801002400201200800,
  0xc08040130000000000000000000000000000000000000000000000000000000000010000b0182228b010b2408028022ab4809a41921c440a949090052204e30200478040b87ffaeef7b2f649cc7e7eeebfd1be49be7e56eefc97fc65f67eefee886f8854013016016008b2004801002400201200800,
  0xc0804013181008130000000000000001200000000000000000000000000000000000000000000000507cb86a3a123a41e144064294849c85f05c98429894b844e44e84caa0232080747ebeee7e137e49ff7e7eeebe95be85fa5e9beefcbdfcc7f67ecceeaba3ab9802301601600c12004801002400201200800,
  0x8000000001001010020000080008000000000001010000000202000010000107efaee7e747e0dcf7e7feefaf2fac1bf7efcaeded2de11b77eeeaecd45cdde00200f00f00c22004801002400201200800,
  0xc0804013d3c013131810081300000020000000000000000000000000000000000000000000000000000000000020a02014101085810810000000820080001400000080800008800000410004983eb02614569285a928f6a8fac0ea49881a5622f4f0f088385e800e05430304b87eb2eeb656b685af7af6aefac0fa49be7e56affcf0fc8b7c5eccee656f6754ba7efaeef7dff795ff7effeffbebfbd9be7fd7effcf5fedb7f7edeef677f675403501f01f00c32004801002400201200800,
  0x100001000100000100001000000000080000190000000008000800000010000010000305cf242743872c1a44e1a8a90869a05961e18229c9698845076c9a2e4016200307efbee7eb97ac1ec5e1feef887fa05967edeaefc96f8ecf77ecde6ee09ea00337efbee7ebf7ec9ee7e7feffbf7fbdfbf7fdfeffdb7fcfdf77ecdefee9dee3200501d01d00c82004801002400201200800,
  0x100009a3efaaa7612f6418c7cf6aafa84fa85b87c546edc94dc460e7eef2a4423409800200f00f00c92004801002400201200800,
  0xc080401300000000000000000000000000000000000000000000000000000000000100000000000010000001000000000000000110000000100000000000010000010000e81a9e043650b605e81a960ab6c2b681da7a106abcd0bc00604c8d6c004100ccfc7ebeeef675f60dee7ef6eebfe2bfc1db7f12effdfaff217f7ecdee224522de01401701700ca2004801002400201200800,
  0xc0804013d3c013130000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000001000010000000004010000000002002000000200000000000008000000100004100001410002012541404c0206020bac0be01a0580008989014802400210080410014567eb6ae32543485c07e6e66bac0be41f27818e8dad0dc837622a5a288638854567ebeee7e567e85ce7e7eeebec0bec9f27eb8eedef1de8bf77eafee887f8854777ebfefffdf7f85ce7e7fefbff1bfd9fa7ffbefdff3df9bf77eefee8aff8cd402702202200cb2004801002400201200800,
  0x20000000010000000000000000000000020000000000000000000000003f7c7e66def6de8dde569f4cdeb6decdfe5ebeef78b372c9b474f44573f3798800201101100802004401002040201210800,
  0xc080401350401013848004130000000000000000000000000000000000000000000100000000000000010000104010220006880110401008880200001000002200a120800000100020a100803adc3a66dea6fe899856984cfee6de9d364e366e74e37e819c449c447ea374903bdd7beedee6fe8ddb779beefee6deddf77fb66f74e7fec9bcd5fd4dfea3749803401801800802004401002080201210800,
  0xc080401350401013000000000000000000000000000000010000000000000000000000000000000002985222329038087a102a002c90260942540264809088000854484488d08000eadcfa663eb63e8dfa56ea4c2eb62e89e656f2e694b1be0858544cc4aef18408eafcfa67bef73e8dfa56ea4f6fb7efcdf65ef6efd6b3fec87c747ce5bef39698024021021008020044010020c0201210800,
  0x100000000000000000000000000000000000000000000000000008000000000010000000000000400000000000000000000000001001054666254d42809885a030038902808b656262650100289882444443a1089883af4fee6def63f8d9a5eefccfeb6eeddf656ff6e74b2f2c9b87c4465fef2899800401701700802004401002100201210800,
  0xc08040130000000000000000000000000000000000000000000000000000000000000100000000200200000120000100000000000000000000800000000000000000010060501a2216a61489323a11080822d88124561a2e00e26081085c94040aa21908ea547e62b6a6fc89fa7e1d4c6a66dccde6769eeed0e2f2c91cdcd4c4aea21988fb7c7e6fbea7ff9dfb7e9f6e7ee6decdf776beeff4e3f2c97cdcf4e7bfa3799801501b01b00802004401002140201210800,
  0xc0804013504010131810081384800413000000200000000000000000000000000000000000000000000000000000000010001022000000819002908800000081180018220000008030003000000000809814982200a6aa8992169288eea644893a5e3a6e10a33a88307430446ee24498bafcfa623ee6be89da569ac8eea66edd7e5e3a6e50a3fa8830747464efe34598fefcfeeeffe6ff8dde56deeeeea7eeddff5ffe6f54f3fec974f5756fefe3459804502302300802004401002220201210800]

private theorem passed3_1 : rows3_1.all verify = true := by decide +kernel

private def rows3_2 : List ℕ := [
  0xc080401350401013181008130000000000800000000000000080000000000000000000000000000000000000800480269a9490898004800490849a8d6274222638913000085c480c31903900ea54ea6e9eb6be8dea7eea44beb69e8de676f6e678b372095c5c4c4c33b23908eb5cfbeffef6fe8dfb7eebeffeb6fedde676f6e77af7fac95cdc4c6ffbf37b9803401d01d00802004401002240201210800,
  0xc08040135040101318100813000000000000000100000000000000000000000000000000000000000000000000400020001000010040000000400001000000200080000000000000108010002e586e629e923c096450244078d6da498e5e8e6e30f3ba88845484c4bbb231882efc7e67beb63e8dfe76ae6f7ef6fecdee7ebeeff4f3fec89454c4c5bfb6b58803401601600802004401002260201210800,
  0x10009000022000000000000000000800800020000040000008000000000000009002b4c586610b23e0962729800f6b608086e46b66620b222890054984432d08908ef5c7a6edef63e0dfe769b65feb6eeddee7eb6e774b2f2c954d4fcccfef2899800401901900802004401002300201210800,
  0xc0804013010000000000000000000000000000000000000000000000000000000000010001000002000000800000000004201000101000220000100000000000008001001d58eaaa02829081965628002ee6da899c5e726614a0d281b47448088aa279083ffcfaeebea6fe8dde56eac66ee6decdfe5ef666d4e3f2c9b4744c4caea3790801401a01a00802004401002340201210800,
  0x100000000000000000010000000000000000001000000000000000080000003854386e1890cc8998542d628ee666419254a2e610b0fa891a544e6689a303887afc3b6edfb6fecdfe5cefeeeee66eddb656f7e6f5f2fe99ff7ffe6e89a3a39800301801800802004011002400201210800,
  0x100000000000000000000002000020001000001200000000000000000000000010004002000000000021600601ad21a89a256b1e01c863889181c9c280a0220094404846403c3c0803a7e38601ed6fa89e256b7e01e863e89dc5cbc6d5eb27009e454f46453c3d9883bfe7a67def6fe9dee76ffeebef6be8dfe5fbcfffff7fcc9e774f467d3e3f9c800501b01b00802004041002400201210800,
  0x10000000000000000000000000000000000000000000000001050900a34b49c812c68c94638243609b676928630a01889005c100629a102889b55da4ffef6de8dee7cffee3ea63e8df676b6e77cf27ec94ede5e4ff9e3d3c800301601600802004051002400201210800,
  0xc08040138480041300000000000000010000000000000000000000000000000100000000000100002a5e1000108498812b44a0c018e62080265c940810d02a096e44460498a382803a5e7a65deb6fecdef76feccbee63eddf67cb6cd74f3fe99ee54ff45d8a3f29802301601600802004081002400201210800,
  0x100000000000000000000000000000000000000000000001000182280a210810100802224803a082814b826608210014446006e028118809bf5da6efeb6decdef5cfeee3ee6bfd9fd56bce67ef27589447f546ef2a3d88800301401400802004091002400201210800,
  0xc0804013000000000000000001000000000000000000002000000000000000000001000010141260b090968199040a2028060409925c1264309216890a344a6080c18288dafe9b64fef6de8dff56eeec6ee6ef8db65cf7ec74b27fc95e744f65a8e382c8013014014008020040c1002400201210800,
  0x100000000000000000000000000000000000002000100003a543a4edef6f689fb58ae426ea46e8dbc563cc61eb2708994de244e82e3a8c800200e00e008020040d1002400201210800,
  0x100000000000000000000000000000000000000000010520200000004000000012200440001101408043210000100000022808101809a5e9a46bef65689dc5ceb662ee666cdbc7cac4cbab274817e5c6e6689a3a3989b5fdb7efef6fe8dfe5cffe6eee66eddfc7cbdfcfef277c9ff7fee6fabb3a39800401701700802004411002400201210800,
  0xc08040131810081300000000000000000000010000000000000000000000000100000000000000000010100a12860a00e04081282024280806521002108008090424002000c00808da54984adeb65ecdee56f9ecbea63e0db676f646f0f27a89e474b424d3e369c802301201200802004441002400201210800,
  0x10200000000000000000000000000000000000000006a3030601ca692812a58cf461ea614893c1cdce43a6230014a5e004601a383807afe3b67feb6feddee7effe6bea6be8dbd7dfcff7ff2f4894ede5e6ef9e3d3c800301501500802004451002400201210800,
  0xc0804013f7c0371384800413000010000000000000000000000000000000000000000001000000000000000000401022988010000144800000802018001410222200000108440800008102001bd41a6a9ae65a812b76ea4c02e422d92456b4263ab374096e44ae44988332985bf49a6ffaf6de8def76ee4c3ae63eddbc56fcee3eb374c9eed4fe4498a37298dbf59a6ffef6de8def76feed3ee63eddbc56fdeffff37cc9eed4ff47d8e3fa98dbf59b6ffff6fe8def77ffefbffe3eddfc7ffdfffff77fd9fef7ff6ffbe7fa9803602202200802004481002400201210800,
  0x1000000001000000000800100000000000000000000000000000100000000000100002a18100054a61881234800622ea21880a65cb64454a23a89440c442ec0a398807a5e3a44dff6fe8def5cfee63ee6beddb67df6cc74b2fec9447e456ef2a3d89800401601600802004491002400201210800,
  0x100000000000000000000010000000000000000000000000000000000000000010000185432020a94928019002a202884200118562802089010001864022008c180803a547b4edeb6f6ddff56eeec6ea6ee8dfc76bdc67ef2f4995e744f64a8e382c8004015015008020044c1002400201210800,
  0x1000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000100009058126090920c8891182a420c242e01905c326470027a01001e204e82a108889a7eda74feb6dedcff7ceec66ea66e8df65cb7ec74f27e89f45ee46f82e3a8c8004018018008020044d1002400201210800,
  0xc08040139080101318100813000000200000000100000000000000000000000000000000000000000000000024042026109010810044042600410001080c0c041080108104440004000000003674366edeb2de89a454f4667af37ac99e5e9e46def2de89f674a6cc2ba22b987ef63e6fdff3ffc9ee5cfeeffaf37ac99e7edee7fff7df99fe76eeed2be3ab9803401a01a00012004801002400201210800,
  0xc08040139080101318100813000000000000000000000000000000000000000000000001000000000000000000000002000000000000000000000000000000000000000100000000000000001250120200c4288002020222080222001850180038801081000000002206080032d2726afce4fe89aa56fa620ca72e8c78583840bab4b889505400402be609983ad67a6efcf6fe8dee76feee9ca73e8df87cb864feb6fc8dd454c4ce6fe7cd983bdf7a7ffef6fe8dfeffffefbeb73e8ff87db9f7fff7ffdddd55dccf6fe7efde03602102100022004801002400201210800,
  0xc08040139080101318100813000000000000000100000000000000000000000000000000000000000000000000000000000000010808082000000000000000000000000000000000000000009010906212261a092818382288a50088101010484a2642081010000000a488989054d06212f6ba09ea5cfa62aea5a688da549a48fea6564d50744040a7a4af9cb274f2ee56f6fe8dee5cfe6ebeb7b68cda5e9a4cfeb656cd7676664ce7e6efdcf375f2ff7ffeff9dfe7dffefbeb7be8dda5fdbfffefe7ecd77ff766fefe7efdc03602502500032004801002400201210800,
  0x10000000000000000010900002000000080000000000000000000000000000001001074a2661ab6fa81ab0c32620e86b0c1085adccc1eb67009da7604440226899032f4b6e6def6fac9ef4cfe6fbea6f2c9da5efdcdfeb67409fe76444d6ee6899800401601600102004801002400201210800,
  0xc08040130000000000000000000000000000000000000000000000000000000000000100001020200000080001000800000000000010000000000000000000000080010076543a6e10b03e85cf4ca8e6b2e230099e5e1800daf2188106760800a2a00994f67d7a6e56b2ff8def4cfee6fbe33e0d9e5eb845fef2fdcd76f6d9eda2a2cdd401401701700122004801002400201210800,
  0xc0804013b8902813908010131810081300000000000000000000002208000000000000000000000000000000000008000010000210801801280028220800000800100000088000010000000000000808525002e230b098816b586a6a18a018880252524898a430814252434009e00988f274a2eeb8f6ba816b5c6a6e1ca63e888a5eda4cfea6fcd1625663442be60988f774b6effdf7ff8def5cfe6e9ca73e8d9ededfeffeb6fcdd76fe67466fe7cdd8f7f5b6fffdf7ffbdff7ffe7f9cffbebdbedffffffef6fcfd76ff777fffefddfc04601f01f00222004801002400201210800,
  0xc0804013908010130000000000000001000000000000000000080000000000010000000000000010b6d4b66212b21a892e5c2eea3ae23088bc5cbc405ef25689047604c824a32e98f6f4b66edef3fec9eedcffefbee33ec9bc5efc66fff3df99557644ed6ef3ee9802301701700282004801002400201210800,
  0xc08040139080101300000000000000000008000000000000000000000000000000000000000000103854382652a652898a4c9a26ea2562001854180c52b2528998c488042225aa143a747aee56f6fe8dee5cfe66faa7f28df85eb8ccffb657cddcf6cc46a2e7aadc023017017002a2004801002400201210800,
  0xc08040130000000000000000000000000000000000000000000000000000010000000100321610620a8650490c2ea8622a867288bc7c9840bcb410891044c9c826268998f6567a6edef6fec9ee7ffee7bea7f2c9bc7c9b45ffb7749954d4efcc6766899801301801800302004801002400201210800,
  0xc0804013000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000001000000002000000000084000000080000000000000000000000000010000800100125604264400ba81884e0c2a8ac000001858140038b010019850270420a0011032d6b6e65632ba8dea6e3e2eeae23a0db87c9c0cfaf0108dd8546744a2a24d5433d6b6e756bafe8dee7efe6ffae23e8df87cdecffef2fddddd5d6765aaa3cddc01601c01c00322004801002400201210800,
  0x200040001000400020001000000000000000000010004000000000000b256f2e674f6fe8dee5cfe66faf37ac9f87cb8ccbeb6348dfe76eecc2ba3ab9800201101100412004801002400201210800,
  0xc080401390801013181008130000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000002000000000000000001000100100000000000000001044002250805201006000220020200000441000129010010040000021200100945490e252a27a89aa6eba620ca62688985c9cc83ab212891044004023e60988f674b6e656f2fec9ee7efee21ca73e889e5edecefaf25289dc54ccc82fe60d98f774f7e676f2fec9fe7effefbeb73e8ddf5edfeefff27799dd5cdced6fe6efdc03702002000422004801002400201210800,
  0xc0804013f7c03713908010131810081300000002101010000000000200800000000000000040000100000000008000003656226e9092b8892a583a6a8c87848828543c44f8c2d0891052004080c288887e563e6ef8b2fac9ae5cfe6ebea7b68c3c7c7c64fee2fc9976d62644e7e7efd87eff3f6ffdf3ffd9fe5fffefbef7be8dbf7dfe6ffff6fdd977f7764fefe7efdc04401b01b00432004801002400201210800,
  0x10000100022000000000100000000000000000000000000000100100000000001003656126a14909889a94c4a6e24841281981c980028b2dacdb072044424e68998f6567a6e74b3fe8def4cfe6ebea6f2c9bc7c9b66fef2decdfe7644656ee6899800401601600502004801002400201210800,
  0x1000000000000000000000000000000000000000000000000000000000000000100000000000000001400001000000000000000020009003674706212b24c800f4ef86618a660011e5e98009ab270090040e80406e629907f74f2e7deb2fe8def7efee79ca67ac99e5fb8ccfff274dd5454eecce6e6ab9800401901900512004801002400201210800,
  0xc0804013b89028139080101318100813000000000000000000000000000000000000000000000001000000000000000020042022000000000140002200400040000c00000000000100400100010001003656262612b69a01214c646258e252c82c5c3c0c9aa612016466214803a20988365636e6def6fe8def5cee66d8e3f2c9bc7cbc4cfeb6de9dee76ef4ca3a28988f677b6efdef6fe9def5cfee6d8f3f2d9bc7dfceffeb6deddfe76efccb3e39998f77fb6ffdff6ff9dff5dfeefdbfffbffbcfdfdfffff6dfddfe7fffeffbffdbba04601f01f00602004801002400201210800,
  0xc08040139080101300000000000000000000000000000000000000000000000000000000000000101a441a2234b63c814a444a2228802080184418803cb234814064408024802c903a567ae674f6fe8dee5cfee6bee33ec9da7c9accfeb674cd547644cc6ea3ee9802301a01a00682004801002400201210800,
  0xc0804013f7c0371390801013000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000010000000000000000000100000000000100003050206a000400000000002000010008005010400000001100000000000100083254326ec244ca0868562c6e98a33288905e90449a0492192654624422a3889832d4326edaf6fa08ee7ebe6e98e3b2c9b85eb844bab69a5db654e644a6a38c98b3f4f36edef6fe8dee7efe6e9ce3b6c9f97eb96efeb6deddfed4ee44e6a3cc98b3f7f36ffef6fe8dee7eff6f9de7bfc9f97fb96ffef6feddffd4ee6feee3cc9803702b02b00692004801002400201210800,
  0xc0804013f7c0371300000000000000000000000000000000000000000000000000000000000001000000000000000000080000000000000000000000000000000000010000000100000000220000000008040002080000000800000000000000000001000000010030742266602294800c4e80220a800280185008001a92100910440100666609103874367664b2bc8c6e4efa622ea6b2811a5ed8885a9298c91454a7cc666689983a74b6f774b2fe8dee7efae2bea6f2c9da5efccc7ef2d8c95454efcc6ee689983bfdf6ff76b2fe8dee7ffeeffee6f3c9db7fffeffff3ffdd75f5efef6ef6999802702102100702004801002400201210800,
  0xc08040130000000000000000000000000000000000000000000000000000010000000000b212122e92922889a85c1a6a9084280890585c4490a044cda066050006e62998b2563e6fdfb3fe8dee5cfe6f9ce67ac9f87cdf45fef274ddfe764544e6e6ab9801301701700712004801002400201210800,
  0x1000000000000000000000000000000000252526230d41089014c40621c84108d884e800030d010818844400021012208b256f26774f6fe8dff7e6e6e9cb6b68d9e5ede4efef2da89ee76eecc2ba3ab9800301501500812004801002400201210800,
  0xc080401318100813000000000000000000000000000000000000000000000001000000000000000000100000000000000108000202000000000000000080100100100000020000008014902642821000090c8c2e02823201003010001a9690810014000002870900a474b4a65692fa492b4cae2e6ae232c1287cb800beb6bc89405480482aa70958f674b6e656b2fec9ff5cae6efae2f2c9b87cb864feb6bccdd855cc4f6fe7cdd8f6f5b7ef5ef6fec9ff7cfe6efaf6f2c9f87db96ffef7ffdddc55ddef6fe7efde02602002000822004801002400201210800,
  0xc0804013f7c03713181008130000000000000000000000000000000000000000000000000000000000800000000400201090000001040820000000000010100000000400000000000080088034141a2a90903c81e9669a6208800008005618401886040d30440000a1858d803e163e2eb0b27e81eb7ebee698e24a89485e9a4cbea6568d74562640a185ad987e5e3e6efcb2fec9ff7efee6d8e27ac9da5e9acffeb656cd76766665e7e7efdc7fff3f7ffdb3fef9fffefeefd9eefbe9fe7f9bfffff77fff77f77667ffe7effc03601e01e00832004801002400201210800,
  0xc0804013f7c03713100000000000000000000000000000000000000000000000000001000000000010100020000000000000002200200201000c000c0800800100000100000100003274122670f43a896a584e6658a6920d0a7c1a4c7ab2d209aa54830462a10a98f774b66e70f6fe8dee5cfe66d8e6b28dda7c9accfef2de99ee54cf446aa3ee98f7fdb67f77f6ff8def7dffefdaf7f29dfb7f9beffef7de99fefdef6f6eb3ee9802501b01b00882004801002400201210800,
  0xc0804013000000000000000000000000000000000000000000000000000001000001000000000002000000000000002200000000100008000080008100000100000100003046382290a65089204aac220a822089b856b84452b05089404601cc4281c89076563e66daf6fe8dfe7ebe6a3aa67a8df85eb844fef27489446605cce6a3cc987f563eefdef6ff8dfe7efe6ffae67b8df95eb967fff37599447e5deffee3dd9801501b01b00892004801002400201210800,
  0x1000032102222982288018a140a22088000811a100800908400010200430000c500503a757ae6fdb2fec9fe5cfe6e9ce23ec99e7dde44fff656cd665467cea2e7aadc003012012008a2004801002400201210800,
  0xc0804013f7c03713000000000000000000000000000000000000000000000000000001000001000010040042048000000000200008000000000000000000100000000100000100009256a062568272882a4e68622e82b00908543c483e80b0098c56414022c70058b256f26e56b27ec8ae5efe6ebec2b689bc5ebc483e96b0898c76cd4022e708d8bb57f27f77f2ffc9ee7effeebee2b6c9bd5ffdeffff7fdddde77ed672ae798dc02501c01c008b2004801002400201210800,
  0xc080401318100813000000020000000000000000008000010040000000000000000400000000000032541022108050410144000284860481c85498481aa0100942448204018128007e74366ed2b2fec14f7ede6e9ca6b685f87c98c83ab674c9e676e6cc0ba3ab987efe3e7fdff3fec9ff7efe6f9fb7bf8df8fcb9fffffef6ddfe76fecfaba3ab9802401901900c12004801002400201210800,
  0x1000000000000000000100020008406810900202020800001001410000800100100100000002200001054322aa4e6be8d295caa2aa0e262819c169a0c38b212099454804823e709103ad67a6efcf6fe8dff5cfa6eeae2f2c99e5edece7ef25689dc54c8ec27e74d9c3afe7a6ffef6fe8dff7efe6ffae2fac99f5ffffffff6f799dd55fced6fe7effc00501e01e00c22004801002400201210800,
  0xc08040131810081300000000000008000100000000000008000000000000000000000000000008000000002000100801830000060800000800000004100008810000000000800880905030e616f61a898f6eae6618400289ac3c3c04b6f058890040000087c32b98b274f0e616f63e89ff7efee6d8e27a89bc7cfc24fef2fc8916f66444e7e7efdcbb75f2f757f7ff9fff7efeefdafafac9be7cfc7ffef6fe9976ff7667e7e7efdc02501d01d00c32004801002400201210800,
  0x10000002000000010000000000000001000000000000000100000100000100003a567ae6deb2fa89ae5cfee698a6f28dbc5efc44bab670cdeed4ef4466a36a9800200f00f00c82004801002400201210800,
  0x100000000000004000000800000000000000000000000000000000000000000010000010000b254722654b23a898e6cca2a7aa41289925c50085c8690090076010c46a18010b3f4f26e74b27ec9ee7efe6efaa67a8d9e7cdeecfeb6decd447645cfe6a3cc9800401901900c92004801002400201210800,
  0x100000100003652042210a21801aa5cae6e1ca22089205c38489e6290012250010880c3a018f7d7b66f56f67e8dee5cfe6e9ce23ec9f85eb8cdfef2fc89665467edaae7aadc00301501500ca2004801002400201210800,
  0xc080401300000000000000000000000000000000000000000000000000000000000100000000002000000000000000000000000000000800000000810000010000010000100002200040340820000a062800000118509a041880108900400904004108903e741a263874b6896a6caa26aae0b6899a5c9a447ad2568940e4cd4422e508d87e743ee6fcf6f6896a7efae6bee2b689da7c9a45fef25689ccf6cd4522e708dc7f7dbeeffef6fe8dfe7effefbef2b6c9fa7d9b77fff27799dcf7df672af798dc01601f01f00cb2004801002400201210800,
  0x3d7ef6eebef6decd7e3d7e66de96decdde7ebeeef6f63dcdfa5afaabf1f1f10000100e00e00802004201002040201400800,
  0xf8b04813c08040134840081318100813b77e7cee9ef6fecdde57de5c7e567e5dfe7e9eee7cf6b7cdf074f081fb75fb8004101001000802004211002040201400800,
  0x1000000000200000100000000000000000000000000300000000f57e2eeffff69eddfe75ee2f5e575e3d9e7effef3ef6f5cdf313f3e3f931f9c200200c00c00802004221002040201400800,
  0x10000001000000011000f65ee6eeced6decdce566e667e56decdbe7caeee3df43dcdf131eaabfa31f10000201001000802004301002040201400800,
  0x20008000000000000000000000000800020000000000100000001000010000002000800001000000000000000000090002000100003c58366694d094455c18f626f49054054e0c6e66c484454548096263c28149403e7e3eee9ef69fcd5e1efe3efe965f1dff7efeeef4f6f5cdf879f2e3f3f1f9c03e7e3eee9ef69fcd5efefebefef65fbdff7efeeef5f6f5cdf97ff2ebf3fff9ca00502402400802004321002040201400800,
  0xc080401358481013484008133830081300000000000000000000000000000000000000000000000000010000000100000000000000000001000000000000000100000000010000000101000000010000100c10221a841a01b03410001016b0898048802221c020000343088808610200b47eb4efbef6becdfe345e155e16fe9dde7edeee7ff67fccf353f8c9f871f340b47eb5efbef6becdfefc5f375edefebfde7edfef7ff67fcdf3dff9ebf8fdf36204501801800802004331002040201400800,
  0xc080401358481013484008133830081300000000000000000000000000800000000000000000000000000002000000000000000200000000000040020080000040000000008000004001000200810000346434623ca43c417034d0069094300d4848080a2980280841410a0b0aa10000367e366ebef6becd7e36de06de963e0dde7edeeebdb4fdcdf151facbbab1f1c0367e36efbef6becd7ef6de07ded67e0dde7edeeebdf6fdcdf151facbbaf1f1c23efe3eefbef6feeffefefebffefefebffffeffeffdfefdcffbfbfbebfbfbfbea04601c01c00802004341002040201400800,
  0x800200000000100000000000000000001000100800000de7ef6ee5ed6f4cdfa5a7e667656fac3be7c3deebef63dcdf133dc0fde96f10000200e00e00302004801002040201400800,
  0x200000000000000000000000000000000000000007c7ed66674768e0d7a785eee7e741a09a66a93e2b6f69fcdcb039081f4b4db8800200e00e00312004801002040201400800,
  0x1000000000000000000100000000000000000000100010000008002000010000306bfaeebef6decd76cd7ea3de66deddde3ebeeefae731cdf66ef66bfc09dc2000200e00e00802004201002080201400800]

private theorem passed3_2 : rows3_2.all verify = true := by decide +kernel

private def rows3_3 : List ℕ := [
  0xc0804013848004130000000000000000000100000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000001000000000000000000000001000000000000000000000000000000000000008100003000100200000808000100000000000008000028100022000040000000810000ba4630aa0e60ba0898275480746272449a6c1e2a3086ba0808c05c0156812680ba7e30ae9ee6fec9da27dc8d7ee67e5dba6e9eea70e6ba8cfcc4fc4176817680ba7e71ef9ef7fecdde6fdeaf7ef77efdff7f9fef70f6bacdfcc6fcc1f6a3f69802701d01d00802004211002080201400800,
  0xc080401324200413000000000000000000010000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000010000000000000000900000080000100100000000000004000000100004000301cb2ea9ea6b8c8700d166a168470c1ba1c9eea1aa630c8cc6604010466cc00317ebeeedff6facd7f6ff7eb7fe7f7c9fa7edfeebef631cdde76fc91de66fc3a02501401400102004801002080201400800,
  0xc0804013372413132420041305040113000000000000000000010000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000001040380010401000000100000000000112401000904010000000000100000000504cf8a210e63a095249742374c05201924c10a2fae650095000dc81dc225008d47ffaaf12f6be8d764d7ea7f6e6760dbe7f10affaf67c8ddea2fccddc2adceefd7ffbef13f6bfcdf66f7eaff6e77e8dbf7f13effbf6fdcddea3fcddde2afcfefd7fffef17f7bfcdf67ffeeffef77ecdbf7f17effff7fdcddebbfcfffebafefe04701f01f00122004801002080201400800,
  0xc080401324200413000000000000000000010000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000a80000000200000900220080000102000000a80000000000004500000044147abaae38f2be8d566bf02b78c05681be7a90aebaf2168d5400d845f8015644567efaeeb8f7becd7e6ff6af7ee6f68dbe7eb8eefaf756cdfc18de77fc91de5402501501500132004801002080201400800,
  0x1000000000000000000000000000000000000000000000000280000000040000100000000000100000000000000400000000100000000102cbaa81026ba48304d442200c47001ba2c10a8ba2610485800009144021850d03efeaa16f6bac9fe6f66ab7ec67681ba3e3eaafef6d0c9fc86dc91ee06dcd2d07ffeef3ff7bbcdfe6f76affee7768dbb7f3feffef7d0cdfeefdcf9fe27dcda00501b01b00142004801002080201400800,
  0x1000000000000000000000000000000000000000000000040002000c010000009006200800045000010240080000000000005000000001c7ebaaef2f7be88762bfe6f7682fecdfe7eb2eebaf61ccdfe42dc1dfe4adc1e00301001000162004801002080201400800,
  0x1000000000000da7abaa29e66fac9766a7ca336a674c1be7c30aabee630cc9c01dccd1e06dc0000200f00f00302004801002080201400800,
  0xc08040132420041300000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000100000000000000000001000100000000346eba6670e6ba083648522624841209aa289a02ba929a88c423d045d404c000757efaee74f6facd7e48f62ff6c57ec9be7e9aeebef79acdde23fcddfc4cde9802401701700312004801002080201400800,
  0x10000000000000000000000000000000000000001000000000000000000000c07cfaee7ed6ea45be3dbe22ee96ae89ee5e7a66faf4c0cdf65ab6aa0cf10c00002011011008020042010020c0201400800,
  0xc08040330000000000000000001000000010000000000000000000000010000000100000001810220080000000151000001400000008102200900000005010010051000008189023a6902a002a159044c0142a442e1818238090a20048501801a251a2004818d023f6906e003e17944cc4166e4c6e185c23d090e2005c705c81a671a680ea7ed0effef66eccbe17be4cee16ee4c6e7efeefd0f6eacc5c705c81a671a680ea7ed0effef66eccbe5fbe6eeed6ee4c6e7efeefd0f6eacc5c7c5ca3a6f5a68001602a02a008020042110020c0201400800,
  0xc0804013000000000000000000010000000000000000000000000000000000000001000000000000000000000001000000000000000000000000000000000000000100000008100000900000001110000000002008181000808000000800100080110002085e9002f2f46a001c31942c80022a2d487c7a2090d680003a023ac2843184c2c85ed067fef46e44fe75dc2cae56ae2d6e7cfe66f2d6c8453e123ed2c431c4c2c87ef2effff66fddff7dfe2faed6af3d6e7efeeff3f6c9dd3f1a3ef3c4b1c5d2016020020008020042210020c0201400800,
  0xc080401300000000000000000001000000000000000000000000000000000000000100000000000000000000000100000000000000000000000000000010020008110000f008c00628f430c0c4152e003e1494017078e2e68004900002180242a819b842f05ac226aef47cc5ee5dee02be56be0d7678eeee88d4f005023806c2b839fcc2f17eebefeff67fcdef5def27bfdebf0fff7eefefcbf6f1cd063a07dffc3dfdd201501a01a008020042410020c0201400800,
  0xc08040130000000000000000000000000000000000000000000000000001000000010000000000000000000000000000000000000000000000000000001100000011000000089000008008000002180200028001081810008090000008311020803100007a18d02280902a0008461c46b646a2653a5c3a66c0d4c0440c31b220b2310c02fa7efaeeeef6eecdee46be46be46eeed7e7e7eefc0f6c0dd0c31f6a8f6310c12fb7efaefeef6efddee5fbe47bfd7efed7f7efeefc0f6c9dd0c39fea9f7b18d1201601f01f008020043010020c0201400800,
  0xc0804013000000000000000000000000000000000000000000000000000100000001000000000000000000000000000000000000000000000000000000010000000100001010000000100001008000001000002110100000001000010011000010190002f218f2666e906e45ae88fe06fe00ae25fe18fe66c890c845c4113e603e99c442f27ef2ee6ef66ecdae9efe0efe16ae2dfe7efeeec8f6c8cdc4713ee03ef9c4c2f37ef3ee6ff67fcdaffeffbefff6bfbdff7effeec9f6d9cdc57f3feb3fffd5ca01601e01e008020043210020c0201400800,
  0xc0804013000000000000000000000000000000000000000000000000000100000001000000000000000000000000000000000000000000000000000000010000000100000000000000000000000000000000000000000000000000000001000000010000080898238080aa002a149805a214aa042a081023a28022000851104080512240d85ed867eaf4eaccae14be05be14ae047a7c7aefe2d6e2442e51944094512e40d87ed8effef6eeccbe3cfe37fe96ae9d7e7e7eeff2f6e2cc7e5b94fa94f16e50016019019008020043310020c0201400800,
  0xc0804013000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000010000000100008000000220801000201000020010080000000a02008000000041000000810040c05cc2627c947040ba92aa022c103c018a5c2a6200941040b051024004911cc2ca7cca6e7eb4784dbab6ee06ae16be05ea7eee6e70b4f0cdb85106c80691fcc2cb7ecaef7fb6fecdbfb7ee37eed6bf1def7eefeff3b6f1cdfc5907cb07f1fcc201601e01e008020043410020c0201400800,
  0x10000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000100000000000000000000000000000000000100000000801c2a804436f840381d22a00010b0c0500046a0020280482c120c4104160c00c07e7aaaeef6fac1bebdf6abbe14f6c1fa7eeeae7ad6c0cdee560c41ee960c02005015015001020048010020c0201400800,
  0xc080401300000000000000000000000000000000000000000000000000000001000000000000000000000000000100000000000000000000000000000000000100000000c052b22ce0d23808d451ba20f0103e04785ca026f2d480010e12800d2ada040acc7ffbeee2f77fcdf779be77f653bf0d7e7ee3effaf6cdc92f52cc0d2edacdde014014014001220048010020c0201400800,
  0x1000000000000000000000000000100000010000000000000000000000000000100000000001018c48000304c781d122218101000181c80001a8480000010800102a6e022e07efeeecee67acdfe5db66afe14b6017a7eceeefee6e0cd0e36ec010ef6ece2004014014001420048010020c0201400800,
  0x1000000000000000000000000000100000010000000000000000000000010000100000000805c000200d428001201340094101085005000240250000400320c0d04000000c05c7a22c2f47800b291fe80b610fac5fa5840a652d2e80cca322c4dce3a282aec7e7aefc2f6fecdb7d9ffa7b6f2fecdfe7ec2ef7af6eccdcf7a2defcefa2c2e00501b01b001620048010020c0201400800,
  0xc0804013000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000100000000000000000000000000000000000100000000000000000000000000010000000000000000000000000000000000010000000000503820805012000e112000881004001258800238d0000024108a0120108600c65cfaa6e8f67e0cbe3bf22eba50f6057e5ce8a6faf6c60c6c508a0568918e84c67efaeee8f77ecdbe7bf62fbed0f6457e7ee8eefaf7c6cd6c588e676cd18e8401701c01c001720048010020c0201400800,
  0x1000000000000000000000000000000000000000000000000000000000000000100000000080080000800e000305030020012b04020108002000040000c11880508100800ee5efaa6ead6fac8b65abe66be56f6c17e7ec0ee7ef6c0cd0c31ee0dae940c02004013013003020048010020c0201400800,
  0xc080401300000000000000000000000000000000000000000000000000000001000000000000000000000000001000000000000000000000000000000001000100000000807c5a4284f65a0cb2d83242b2307808ba586a429a546a08a6114c8104948e80c57e7befc5f67acdfef8b7efb774fe49fe7eebeffef6eacdbf1b4c87ccbcaeb8014016016003120048010020c0201400800,
  0xb87eefeedef6eecdfe38aebffed6ae9dde7eeeeeb8f6efcdfe5e6373feb0635000101301300802004031002100201400800,
  0xe8a04813c0804013e8c02813a080201348400813282008130000000000400000000000000000000000000000004000000000000000000000000000004240000000002021000220004200000000400000480c0001480000001a1ab0a252d20c80121ab0a11252b00c521a0ca21ad2b0805c1c80215c1080803a7efdee5ef66ccd7ebabcad7ed6bc0d5e7e6cee3af6fdcd7c5ce1637c30e1c23a7efdeedef6fecd7ebabebd7ed6beadde7efeee3af6fdcdfc5ff1e3fc3cf1c23ffffdeffff7fecfffbfbebffff7bebffffffeef3ff7fdcffffff3ebffbff3f206602002000802004041002100201400800,
  0xc0804013a0842413a4842013a0802013307effefdef6ffcd7e5bbedd7e97bedcde7effef30f6ffcdf63dfa11f6f1fa2204100d00d00802004081002100201400800,
  0xa4a0848024200417c0804023a0842413a4802413a4842013a0802023b7a41313a4a0041384800413242004132222000022220001ce000022ce0000002222000022220001ec000022ec000000aa6ecceeaae6eecddeb03622de123600aa6eeeeeaae6cccdfc125032fc385000ba7edceefef6fecddef0bee7de16be4cfe7efeeebaf6dccdfc16503bfc785080ba7edceffef6fecddffbbfe7dfb7bf5dfe7efeefbaf6dccdfd3f513bfdfb5190bb7fffeffff7ffddffffbffffff7bfffff7fffefbbf7ffddff7ffbfffffffbfe0a502302300802004091002100201400800,
  0xa4a0848024200417c0804013a0842413a4802413a4842013a0802013b7a41313a4a004138480041324200413050401138844880088448800221022002254220088448800884488002254220122102200987eee4598f6ee45ba12ee85ba56ee0c987eee4598f6ee45ba74226bba3022c0b87efeef9af6fecdfe13fe85fed7fe0c9a7efeefb8f6fecdfe7d326bfe3132e2f9fffeef9ffffecdffd7fe8dffd7fe9d9ffffeeff9fffecdff7d32fbff7d32eafbffffefbfffffefffd7ffcdffd7ffddbfffffeffbffffefff7d33ffff7d33ee0b501e01e008020040a1002100201400800,
  0xa4a0848024200417c0804013a0842413a4842013a0802013a4a00413242004130000000000000001000000000000000000000000000000010000000000000000224cd4ee22c47ecd4c2888ab4cc68888224c7eee22c4d4cdc44e8822c4a08800727ed4ee36f67ecd5e3abaab5ef6ba89367e7eee72f6d4cdf47edc23f4b2dc00073015015008020040b1002100201400800,
  0xc0804013a0802013000000000040000000000001000000000000000000400000000000010000000000000000004000000000000100000000000000000040000000000001001000008010020010400000801802218000020010100000804002009058022190100200b0388262bcd0c6499c982a2d9c102a08bc38c662b0d08249965c022196300242b07ac6eebcf2eecddcba6e2ddc566e0dbc7aeeeeb0f2c6cdf65c0a61f6300ac2f07ec7eebef6efcddebbefadde56ef0dbe7eefeef0f6c7cdf67c0b61f6300bc2f07ecfefbff6ffcddebfeffddeffef3dbf7effeff0f6cfcdff7c2bfbff742bde027028028008020040c1002100201400800,
  0x4000000000000000000000000000000000000000001000000000080000100307ee6eebab6eecd7eb0bea69e96eedc5c5c7eeebaf2cdcd7656fa6af8f0010000201201200802004201002100201400800,
  0xc080401348400813848004130000000000000000000000000000000008000002000001000008000000000000ba5edca6909666c1d81a908c3616ea1c3e6cc422106023802c6c0040d050ab80ba7edcee9ef66ecdde1abe8d7e16eeddff7effee70f6e7ccfc7c5143f678ab9003301a01a00802004211002100201400800,
  0xc0804013a0842413a4802413a4842013a0802013b7a4131328200813a4a00413848004132420041300440000004400000010000000100000004400000044000000100000001000000054880000548800221022672210224400548800005488002210232222102300ba5cddeefed4ffcd7eb8aa677e12aa44fe5cffeebad4ddcdf612ab22f6b8ab00ba7eddeefef6ffcd7ef8eee77e16ee4cfe7effeebaf6ddcdf616ab2af6f8ab80ba7eddeefef6ffdd7effefe77e77ef4dfe7effeebaf6ddddf677bb2bf6ffbb90bbffddefffffffddffffefefff77efddffffffefbbffddddff77bbffffffbbdc0a602502500802004411002100201400800,
  0xa4a0848024200417c0804013a0842413a4802413a4842013a080201328200813a4a0041384800413242004130000000000000000000000000000000000000000000000000000010000000100101844aa10904489cc18aaaecc90aa8c101844aa10904489cc182362cc902340327ed5eebaf67fcdfe18aeaffe90ae8cba7e7fee32f6d5cdfe186362fe906340737eddeebff6ffcdfe38aeaffed6ae8dbf7effee73f6ddcdfe5e6363feb06340ff7fffeefff7ffcdffffaebfffffaebfff7fffeefff7ffcdffff6373ffff63720a501b01b00802004431002100201400800,
  0x10040000000000000000000000008000000000000b03ec6eebef6eecd7ababeaf7a56be0dbe3eeeeeb0f6c6cdfc5cf161fc34f1c200201001000802004441002100201400800,
  0xa4a0848024200417e8a04813c0804013a0842413a4802413a4842013a0802013a4a00413848004132420041305040113885489448854884400582200009422008854884488548944001c220100d02200fa7ecdeebef6eecd765abbcc7696bbccbe7eeeeefaf6cdcd763cbb2376f0bb00fa7ecdeebef6ffcd7e7bbfcd7eb7bfcdbe7effeefaf6cdcdf63ffb33f6f3fb22fb7fefffbff7ffefffffbfddffffbfddbf7ffffffbf7efeffffffb33fffffb220b401b01b00802004481002100201400800,
  0xa4a0848024200417e8a04813c0804013a0842413a4802413a4842013a0802013a4a00413848004132420041300000100000000000000000000000000000000000000010000000000000000002000012202000001103000001056000002000022200001011056000010300000b83aef66deb2ee455c3822225cd62200de3aee66b8b2ef45d45e0023d4b00000b87eefeedef6eecd5e38ffaa5ed6ff88de7eeeeeb8f6efcdf45e9923f4b09900b87eefeedef6eecdff38ffafffd6ff8dde7eeeeeb8f6efcdff5ebb63ffb0bb40bbffefeeffffeeefff7ffffffff7ffddffffeeeebbffefefff7ffffffff7ffdc0a6020020008020044b1002100201400800,
  0xe8a04813c0804013a0802013000001000000000000000000000000000000000000000100000000010000000000041120524408008008082180000800520408200044110092100021921000801a3e31a0d2f66c81d6986ea5d6d26e0cd23e6ca01af63181d6580a61d6300ac03a3efdeedaf67ecddebaeeadded6ee0dda3e7eee3af6fdcdf65c0a63f6300ac23a7efdeedff67eeddebbefbdded7efeddf7e7eee3af6fdedff7e2befff702bf2035023023008020044c1002100201400800,
  0xc080401384800413050401130000000000000000000000000000000000000000000000000000000000000100000009004080000000102000088000000000000210d4000040400200188001003a708d6cd4c47e483a30aa261c9244c83a1e882630f6660dc6543a6ad8b00100fa7ecdeedcd67fcdfeb0bfa6de96eeddbe7eeeee30f6f7cdf656fa6afcf00120fb7fcdefdff67fcdffb7bfafdf9fefddbe7fffef33ffffcdfe5ffb7bfdf3633a03501e01e00802004601002100201400800,
  0x10000000000000000000000000000000000000000000000000000000000000001000004000000000000000000000008000000000000000000000000010010002122ae440200d01aa0843216aa00101a4662b2d48880dc6c40400058a3803076e7eefef6ffcdde1abe8d7e16ea5d9a7e6eefbaf6dccdfc7c5143f678ab9000401601600802004611002100201400800,
  0xc08040134840081328200813242004130000000000000000000000000000000100000000000000000000000000800000000c042018c440402404202020100041100400241a1401000810010198900000346e66e618f666c06674f1623612f2413e56cce6bad6cdcd1e1ea1999a92aa887c7ef7ee1af67ecd7ef6fbf3feb6fa593e76cceebaf6efcdde1eab999ed6ab98ff7effeebafefecd7efffbfffef6fbf9ff7ffdeffbf6efcddf5fabb9dedfab9804501b01b00012004801002100201400800,
  0xc0804013484008132820081300000000000000000000000000000000000000020000000000000000000000000048220200540000440002001000000028080202208001000818000010900000125e6246585636045e12aaa25654be0dfa788262baf08901f8380181b8b00188127ef7ee7cf67fcd7ed2bea67e74bf0dfa7eeeebbaf6cdcdfc78c9dff8b4cdcc337fffeffef6ffcdffffbfbffef6bf8dffffffefbff6efeffdfbcfdffdf7cdfe03501901900022004801002100201400800,
  0xc080401348400813282008132420041300000000000000000010002000002000800000000000000000080000000000009058000010c4000810102a2210502200ba18882a92008948985a010140126000907c3cae50f4e089f010aa2e745caa81ba3accaeb232edc8da5a2745d6966044b87e7fae56f6f6cdfe38bf2ef65fbe85ba7ecceebaf6efcdde5a6755ded66644bbfeffeffff7ffcdff7fbfbff7ffbebffb7efcefbff7efedde7f6777dfd7677404501f01f00032004801002100201400800,
  0xc0804013242004130504011300000000000000000000000000000000000001000000000000000000000000000000000054000080001000620010000180100120000000008810000100b00000105c30ecdee462cc46149262123822c1ba54cde23ab08cc5cc3c860198b0a600307ef7eedef676cd7e5ebe6b7e39bac1ba7ecdeebaf6eccdde3cee01def0ee003b7ef7efdff67fcdff7fbffb7effbffdfb7fcfefbff7ffcddf7fef33deffee3203501a01a00082004801002100201400800,
  0xc08040132420041300000000000000000000000000000000000001000000000000000001000000000040000000402000000000224400000000000100000000000010008900000000107e62ac74f63648f4543aa27412be499a2aaf223aa28c49981a4489fc9204889a7f7eee7cf6f7cdf6f5beeaf792bf49fa7eefefbef6cccdfc1f4499fcd3459802401901900092004801002100201400800,
  0x100000000000000000000000000dc7c5c0200f44400b2003a22d610ea01b018496eba10c80c9018000d9a94220cfc7e7fef12f6fecdf692fba7fff4fb0dba7fcdeffaf6eecdde7822dfdff422ec003016016000a2004801002100201400800,
  0xc0804013242004130000000000000000000000000000000000000100000000000000000100000000445c622630d636406410aa263846ba012218a126aa90c8011c1a804598928844567ef6eeb8f67fcd7f72fa2f7e5efb85be7eefeffaf6cccdfd5b8855fc968954023017017000b2004801002100201400800,
  0x1000000000000000000000000000044042400c4000014102024161028012040052402c088009050000590d001009a7e7fee9af67ecdf612be2e7e12fa49fa7cefe6faf6eecdfc784455ded2ab9800301401400212004801002100201400800,
  0x2000000000000000000000000000000000000000000000042080000000000102242203012000000c1e2800000018008000180800100d47e6aeaf4f47e89f674ea6a76743a09ba3ecdeebab6cdcd9e1e0201bcb48f8cfc7eefeefcf67ecdf677fb7bfef5bf0dbe7ecdefbef6cdcdde9e3211fcb4effe00401c01c00222004801002100201400800,
  0xc080401368482013484008132420041300400000004000000000002000000000000000000000000004000000008001004040020040440200105002200040020108040100080400000c00000118900100707c262450d486845050a6a674700201387405269ad68c8d5c180405da920908787cf7e672f6fecc76f2aeae7e72aa89ba7ecfeebaf6cdcddc188495feb20b387a7effee7af6ffcd76fefeef7e72ba89ba7ecfefbaf6cfcddc188497feb24b787f7fffee7af6ffcdfffffffffe76bbb9bf7fcfefbaf6cfcdfdbda797feb6ebf87f7fffeefafeffcdfffffffffff7bfbfbf7fffefbaf6dfcffdfdb7b7fffffffc04702402400252004801002100201400800,
  0x4000010040000000000000000000000000000000000000000000000000000000e00001074000022102202121020010202c820101040000a02008188c00100146eeaca14f660413694b2a27e14b8896a22cd62baf2cc415a1a40c198d0210e1c7effee1cf6fecd7e9cbbaafe15ffcdfa7eedeebaf6ed45fe7ee2f19cd4251e1f7effef9df6ffcdfeddbbbbff95ffddfe7eefefbef6edcdff7fe3fbfcf42fde00501e01e00262004801002100201400800,
  0x100000000000000000000010000000000004c042200c40005163088223410228102280c22028008849058018118f00000de7c7f66dcd676cdf630fba77e38bec1ba7ceee6baf6eecd985a01cd9af06e02de7effeffef67ecdffb3fbafff3bbec9be7eefefbef6eecdfd7f23dddff5efb200401a01a00282004801002100201400800,
  0xc0804013242004130000000000000000000000000000000000000000000000000000010100000000444c4026444426001610a82234122208a00880062882c4099018010198900000747ef6ee74f6f7c87e3afa2ff612bfc9be7eccefbef6cdc9de78ab47fcd2448802301401400292004801002100201400800,
  0x100000000000000000000000000000000000000000000000000000000000000010100000000105e14c012f4620458441022d0442201ba10842a9aa0e2018818850198b0000c127ef6ee12f6e6cd7e74be6bf674ea0dfa7efeeefaf6eecdfc1ecd11deb401dc004018018002a2004801002100201400800,
  0x100000000000400000000000000404000204450000104000000000000000410010100800000267c8a6428d6a6cc7050b2267658ba01ae7088662ad28ecd9c3a810db89000823e7efeee3ef6ffcd7e51bb67fe5dfe01fe7eceeffef6cecd9c3be31dba910ed2004017017002c2004801002100201400800,
  0x100000000000040000004c40000000000001000000000000020000000001000010104000000904c560214c6760952120aaa52322a099a08cc223c0264099a1809111c920018947e77ee94f677cdf6f2baee7272fe89ba7aec6ebed2eccdba1849959cb2a47896fe7fef95f677cdffffbbeff772ff89fe7eeceffff6ededff796b97ddf2a4f800501c01c002d2004801002100201400800,
  0x1000000000000000040000200040000000400000000000000001000000008010100000000b044226a42f42244f404282834142a0db82aceaa2a30ca01981e0111c8940010f07e76eef2f6764dfe94beaaf614bacdba3eceeebab6cecd987e2fd1dad4c21cf37e77eff3f677cdfffcffabfe95bbcdbb7feeeffbf7efcddc7f2fd9fefcc21e00501d01d002e2004801002100201400800,
  0xe8a04813c0804013e8c02813a0802013484008132820081300000000000000000040002100000000000000000000000000000000000000009004900a0000080802400c2702020c0d0004080a900090080004080b00800880d07eb6eeb6b6deccee407e27eee67e4db67edeeed0b6b6cca626daeba680da80d07ebfeefef6fecdee487e2feee67e4dfe7efeeed0f6bfcda626fbeba690fb98d17fbfeefff7feddefdf7ebfefef7e7dff7ffeeed1f7bfddb77ffbebb7dffbbe06502202200802004011002140201400800,
  0xc0804013a08020130000000000000000000000010000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000c000100000000c078f68a80749e8c3262180d3224186880789e8ac074f68cb20c58c1b2005802c07ef6eeeef6becdbe6a7e0dbe667eedee7ebeeec0f6f6cdf68cfac1f601fa1202401c01c00802004081002140201400800,
  0xc0804013a080201300000000000000000000000100000000000000000000000000000001000800006a5210a00a8210801640902316a290000a5210a06a82108050249003508890806a7e5cae6eb21e8c3e40d2233ea2d24c6e7e1eae6ab25c8c5c24b0e35c88b080ea7f7dee6ff69fcdbf46dea7bfe7dedf6f7f9feeeaf67dcd5c37f0eb5c88f08002401e01e00802004091002140201400800,
  0xc080401348400823000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000100001000000000000000100000000000c018f6ee18d4ceccb6007e660844cecd805cbaaa7a9038889044baaa0c00b000c07ef6ee3ef6deccb6007e774866deed847ebfaa7af63c98f266fbaa0c00f00202501b01b00802004201002140201400800,
  0xc0804013484008230000000000000000000000000000000100000000000000000000000000000000223208003676020032220008626628090c5c10009090b000584c9080808012806a3a5cbaf6f6de883e2adc4ce6e67c4d6e7e9ceed0b2b5cc5c4cd080a680db8002301501500802004211002140201400800]

private theorem passed3_3 : rows3_3.all verify = true := by decide +kernel

private def rows3_4 : List ℕ := [
  0xc0804023484008230008000000800000000000000000000000000000000000000000000000000000000810020080000000001020000000000000002000000100000000020000010008181822b2b210001848142080841c00003240221010d100320c800200c01100481838eab6b290c87a48b42ca6a61c2d26324aae7210d18c362e82c240c019c2c83e3eeebef29cccfa48fe2daea65c2d2672feee7236d5cc36aef2c240c8d9c2c87e3eeefef69eddfe48fe2faea65e2d6e7efeeff2f6f5cd3eaef2e3c4c8f9c2d97f7feefff7dfddff7bff3fbfb75f3d7f7ffefff3f7f5cd3fbff6f3d5fbfdc202702f02f00802004221002140201400800,
  0xc0804033484008330000000000000200004000040004200500000000000020000004004000400240805014002a149600a26210040826388d80140800085030008004c0c808405240e27a94223ab6be88b2621c042e26be8da21cd8aa58d07a009404d8c82a40f240e27e94aa3af6be88b2621c042e26be8da27ed8aa58f67a889404d8c82a40f240e67e94af7ef6be8cf6621c546e26bedde67ed9eb5cf67ac9d404d9cd6e40f24402502702700802004231002140201400800,
  0xc0804013484008130000000000000000000000000000000000000000000000000000000200000000602c10022cb4380846601c023aa4300d3070d80a00901d080080988218c00042f07e36aeeef6becdee60de073ea67e0d367edececaf0fdcc0286dacafcc0f1c202301601600802004241002140201400800,
  0xc0804013a08020132820081300000000000000000000000100000000000000000000000000000000000000006a7418842ab0188142403821428238442a7418846ab01881000498e200809880ea7e7cee7ff69ecdee4e7e37eee67e5d7f7e9eeeeaf67ccda626fbeba698fb9003301501500802004411002140201400800,
  0xc0804013a0802013282008130000000000000000000000210080000000000000000000000008000000800000700a12803042c681b0021c2bb0a21c0c300ac68070421281880c012088c00182707e16ee3ef6decdb80a7c6fb8a27c0c3e7edeee70f616cdfc4cd1a1fcc0d1c2f27f7eee7ff7decdbebf7e7fbef77e4d7f7fdeeef2f77ecdfceff1a1fcc7f1c203401a01a00802004441002140201400800,
  0x100000000000000000000000000000000000000000000000000000000002000010000000000000000000000000000000300400000da603ca8bcb4308812209e4712269e8cbc6030a8dab43c884646f2834648f240da7fbceffef7fecdbe7ddec7be27deaffe7ffeefdaf7bccd56c7fbab5668fbc000401601600802004451002140201400800,
  0xc08040130000010000000000000000000000000000000000000000000000000000000100100819200080920010003c67000084cc180848028080f00090001aaa08009110727e3da826f6be8936007e676266ceed3e7ececec0f6f6cdf266faaa0c00f11201301201200802004601002140201400800,
  0xc080401300000100000000000000000000000000000000000000000000000000000001001000110000000000100000000000000010000000000000001000000000001100902211a22e6680801022184c6222104c1444182a2200100858880080a28891809076b5a26e768481182a5c4ce6e67c4dd47e5e2a2af65c085cccc081a288d380d076b7ee6e768fcdbe2bde5deee77e4dfe7efefeeaf67ccd5ccde181a689fb8001501f01f00802004611002140201400800,
  0xc080401300000000000000000000100000000000000000000000100000000000000000001010d10c2232d20d18483c28a2a61c09903218c0081038c0102e928200c09180f27ed5ce6ef6fecdfe48fe2eaea65c2dfe7e9cecc8f63ecd3e2ef2e2c4c0d9c201301801800802004621002140201400800,
  0xc08040230000010000000000000000000000000000000000000000000000000000000100000001000000000000000000000000000000000000000000000000000000010000000100000000000022000100220088000000000000000000000089000001005048092222849088106218052626908c102e18aa62e29000140418c92240814058587b22a694d888f2621c052e26be8c3e3ebeaae2f294009404d8c96a40f340d87e7ffeeef6dedcfe635e15ae27fe8c7e7ebeefe2f6b4cd9405f8d96e41f35001601b01b00802004631002140201400800,
  0xc0804013000001000000000000000000000000000000000000000000000000000000010042589908303058082e60900638a43c046e7cb82a70a41400028290c2d88001c2ca7efdec3676decdee60de07bea67e0dee7ebaeef0b6168d0286facbfcc0f1c201301801800802004641002140201400800,
  0xc0804013484008132820081300000000000000000000000000000001000000000000000000000001000000000000000000000000000000000040000100000000000000000000000100000000040494a420809e885644602052e210093654180860a41000042e1809222210808474b4eee0f4decdf6447823f2e27a49b67e58ac7af69f88a62e9949ae229a88e47ef6eeeaf6fecdfe7f7a63fef77a49fe7e7ceefaf69fccae3fdbc9aea6dab803501e01e00012004801002140201400800,
  0xc080401348400813282008130000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000010000000082009202009030018002464604843c0d327a0002307098000048100500003088e27af6e680f2b681ba227e66be847e0df27a1cce3af2b9884048fd0d0040b88ef27ef6efcef6becdbe3e7e6fbe867e4dfa7e1eee7ef6fdccca4bfdadccc5fcde03501e01e00022004801002140201400800,
  0xc0804013484008132820081300000000000000000000000000000000000000000000000000001001000000004858102a80c01000300012a220a000813808100000001900086a100140001040c85abaaae6d69249b6009eaeb2aede857a7e98ae7c765dcc6a6ad6816a22d464c87efeeffef6b6ddb729feffb7affe857a7fbceffef65fcd6eefd7a56e66d77403401b01b00032004801002140201400800,
  0xc080401300000000000000000000000000000000000000000000000000000001000000000000100000000000000000000000008000000100000000000000000100000000c036b66064b2ba4034620eaa32c81ac1726419a81834184c280c0ec168001e00c07ef6efeef6becdbe677fabbec87ee5fa7e3dee7ef6decdee8ddee1ee11de5201401701700082004801002140201400800,
  0xc0804013000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000001000000004016906a0086b4889200922216e0b4086a4011e81e001088482e94090022a408ea7efeefc4f6b6cdb647fe22b6e3ff497a7e9feefef67ccd4c2ff4494c22f4b801401701700092004801002140201400800,
  0xc0804013000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000001000000000470902a80f09208b200b826e204d20d3c289902683018000648900d0204d20ccc7ebeeee2f6f6cdf623fa77f684fa0d7e7efdeefaf71ecd2e48d20d2e55d2ce014017017000a2004801002140201400800,
  0x10000000000000000000000000000000000000000000000000000000000000001000000008258128200406884720078a4b8863a0122585d8232461080006a58850c205804e77eb6efc0f6fecdfa007aeffea67a857e7e5fea7af6bccc8ceaf8858c62f864004019019000b2004801002140201400800,
  0xc08040136848201348400813000000000000000000000000000000000000000000000000000000010000000000000000000000000400000000000001000400000004000000000001000000002060562620e050002420166662e21849184c9484124498804848948504029188e0787626e2f6fe8d3422f6effae25a497a7c9da65ad69c8c4cc894852e229ba8ee7ffeeeeaf6fecdb622fefffee27a497e7f9fee7af69fcdccd8f485ae32fbb803502002000212004801002140201400800,
  0xc08040136848201348400813000000000000000000000000000000000000000000000000000000010000000000000000000000000000000010000000000010000000000000000001000000000002182a003218004200f0a2120418096062908010501000020e8081000050404036baea00b6b8497200f8aa36843a096e62f8ca3cf07840222ed0814004d5c6cc3ebeea84b6bec9f604faabbe857a0d7e7ef9ea3ef6fccc2eaed2e14804ddcecd7ebeefcdf7becdf64ffabbbf95fe8d7e7efdee7ef6fdcc3effd2e3ded6fdde03602102100222004801002140201400800,
  0x100000000000000000000000000000000000000010000000000000000000000010000000000000000000000000000000000020009000000000000000000000041000000408034b62682d6ba89b002342f9682b889386c552438845080202854450202d948ca7ebeefcaf6becdf64a7e2fb682fa89fa7e7feefaf67eccac28d4474e42f94800501901900252004801002140201400800,
  0xc08040136848202348400813000000000000000000000000000010000000000000000000000000010000000000000000200010000000000000a0100002020000000010000008100100000000c0124062e4b010001224022230e41009121a00c832901080024e90010000810ce412eaeae4b218893224626ab2e49a89125e08c832f61c80464ed00120209d0ee432faeae4b6fac9b2247a6ab2e4facd7e7e0dea7ef61c8cce4ed2012824dd2eec7efaebecf6fecdb6647a6bfee4fecdfe7e1dfefef61cdcce4ef2012ca4df3eff7ffeeffdf7fecdb77ffbebfffdfecdff7f1dfefff79dddfffffa0f7ff7ffbe03702902900262004801002140201400800,
  0xc080402300000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000001010000000000000000000000000000004200000040000000000000000004080101000000000270182028d010803000926634c012c112709800105012800c6a910d280090002e7c9aa62af61e88b000f267b6c07ec11e7c9ac6387296c80c6ad10d2800d400ee7ebeeeeef6bfccf625fbe7bec97ec77e7edfee7ef6decc0c6bf14dee2bdece01701b01b00282004801002140201400800,
  0xc08040130000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000010000000000000000040000000000000200001000000000000000000000081101000000008056b02a84d6b489b222584e36627e48b268580036427c0806c89985080294a8c47eb7efc5f6b6cdfa227affb7e2fe49fa7e7ceefff67ccd2ec8db854d22d4b801501501500292004801002140201400800,
  0xc080401300000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000100000000a0225220c270d20094043a28f004ba08102e18004a361a00002c15810000904ce27ef6efe2f6f6cdbe657ebbf685fa0dfa7e1eeefbf61ecc4caffdc12e04d0ce014015015002a2004801002140201400800,
  0xc08040130000000000000000000000000000000000000000000000000000000100000000000000000000000000001000000000010000000000000000000001010000100002701c2202d01a84b2207aa496a0e801167c1c201ed41884280241cd0220d8c08e7effee8ef6fecdb6687aa7f6e8fe01be7e3eeebef63ecc6c4ad1cf0a60dcc2014018018002c2004801002140201400800,
  0xc08040130000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000101000000002000902224c094008202982e2082320830589000341294080008914528021048e47af6eee4f6f7c8b642fa2fb2827f887e7e9cae7ef69c880a28d9452c42d448015015015002d2004801002140201400800,
  0x1000000000000100000000000000010000000000000001000000000000000010108001000c27eb6eec2f6b28dfe24fe6bb2e47acd727efeea7ab4fecd0c4edd01ce24d02e003010010002e2004801002140201400800,
  0x1000000000000000000000000000000000000000000000000000000000000010541808900222001810102a02c606401854880888800100101400a280812000507c386ebaf6664d7e707c2aaae66e551c5cdcee98f2e7c8f616e6e6ab81ab90797ebbeefff77ecd7eff7e3beee6ee5d9e7effeedcf6efcdf676f6e6ab91ab9800401f01f00802004011002200201400800,
  0xc08040134840081318100813848004130000000000000000000000000000000010000000000000000010000000400000183a10221004a8813a181022a2262a8d985c10a6d44483c09818d42262416240b87e72ee74f4eecdba38fe62ae26ae9d9a7eb6eed4d6efc4ba5cdcae63496350b97f7befffffeecdff7dff7bbebfaf9dde7ebeeeddf6ffcdfedefebee37f635004401d01d00802004031002200201400800,
  0xc080401348400813181008130000000000000000000000000000000000001000000000000000000000000000121e406a464228000a2a38203682a0001210302202c20584181c182c00c180003a7e506eeef67ecd7e3a7e62b6a6bc0dde1ebeaec2f6d5c4dc1cbcacf1c1f1c23b7ff8efeef6fecd7fff7e6bbef6beadde7fbeefcff6ffcdfd5ffcbff3cbf1c203401c01c00802004041002200201400800,
  0xc0804013181008130000000000000000000000000000000000000000000000000000000000010000206808202020000090008808202012010008000000c48000101002020141000030783a2a28a49e899c109e4a3a261a8db45c96aaece4d7c49676928641415060b07e7aef6ef6fecdde14decbbea6be8dfe7e9eeeecf6d7ccf676f6a65b415a6002401d01d00802004051002200201400800,
  0xc0804013181008130000000000000000000000000000000000000000000000000000000000010000321a302a0ec63801125228280a460045061e8c0acec4f080d414b4e439013800f27e38ee6ef6fecdfe7afe2afee6fecd9e7efeeecef6f5ccf454f4e53901380a02301a01a00802004061002200201400800,
  0xc080401348400813181008130000000200000000000810000000000000000000000000000000000000800000707010226024000458585a0224a4040124289a2aa4e4c3c02038180e92819080787e326eeeb67ecd5ed85a03f6e6de4dbc78deeee4f6dfc47c3cfece938992a0f97fb6fffff6fecd5fdf5f3bfee7fecdbf7fdeefedf6ffcdff7ffeefb3bd93b003401a01a00802004071002200201400800,
  0xc08040138480041305040113000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000008000000000000000000100001000000008040000001800000200000000000000814000000008000020010000301cfa2a08666280225a0801a24490cc845c1ca2cd669080b21c10cca2019000305cfa6ecce66e857e5a3a21ba6696cdd45cbeeecde690c1f63cb2ccba01f000317efaefeef67ec57f7b7e23ba66b6ddde7ebeefcdf6f6c5f63cf6ccba09f222337ffbefeef6ffcd7fff7f3bbff7bedddf7fbeefcdf6ffcdf77ffecffb4dfab203702502500802004081002200201400800,
  0xc080401384800413000000000000000000000000000000000000000000000000000000000001000000000000000000000000080000000000000000000100000000000000008110003a6e306a66a026884ad01a220ca238008a10102a67c080c014143c2650815080ba7e70ee6ef6ffcddef1df2abee6be5cfe7e9eeee7f6dccdfc16fce65181508002401701700802004091002200201400800,
  0x100001876002a0c00ec00ba103a0822a4100c9044140841c4dc809854080422c110c0f87f326f6ef6fecdfb93fe49fea6fe1d9e7efe6ec5f6fecdfa74fe8532c132e2003016016008020040a1002200201400800,
  0xc080401384800413000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000100008000000002000190006018282a28460080442818220200b20036089a0003e04080441a102280499000725e38eeaee636c55e385e62ae26be8cb6189eaea3f654c1d45e70ae98499800737fb9eeeef67fcddf7b5f6bffa6ff9dbe7fdeeeeff6d5cdf4dff4ae994d99d002501c01c008020040b1002200201400800,
  0xc080401300000000000000000000000000000000000000000000000000000000000100000010102020000000100082200204020810000000010000000010002000c10280407e3aee3a22ee05da38da202ea42e0d3c14de64b5f2c2cdf65cd62008c90ac0f07e3bfe7ef6fecddebbdf69efe6ee0dbe7edfeefdf6c6cdf65cf7bc0ac90ac2014018018008020040c1002200201400800,
  0xc08040130000000000000000000000000000000000000000010000000000000000010000185c100a828420001a10780a8026a004120810009380c08008161806a04120407a7eb0effef66ecd7e107e5bee26ef8d9e7efeeed7f6eccdfc76fc86a041a160013013013008020040d1002200201400800,
  0xc080401300000000000000000000000000000000000000000100000000000000000100000000100000000000001000200000000000000000010000000000000000010200305c1268a0a026801e701e208066024c181c1028b1c2808018145aa0c201c200387ef2eefef66f8d5e725e29ae66afcdfc7e9eeef5f6cecdfe14fee4c201c302014017017008020040e1002200201400800,
  0xc08040130000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000020000000000001000000000000020001200000401002000020001000000200022000101000028100800090100002008120001058586a12266201ded83c028ea62645185410069312a440901ab40e68896080327a796e7aa6e2cdded8fc02aee62e4d9e563ce6d3b6a4c1b41eb4ce68896880337e79ee7ef6eecdfed8ff03afe6ae4dde7ebdeedff6e4cdf43ef5ce688d68a0bb7f7bfffef7ffcfffdbffb3aff7ffcfde7ebffefff6fdcdf47ff5df69dd79b8017023023008020040f1002200201400800,
  0x181008138480041310000000000000000010000000000000000000008000000000000000000000003a761062806666011a1ada00224466453a54102690c4e780183c9c0c8080a280bb7e71eefff76ecdde5bde5beee6ee5dfe7e9eeedcf6f7ccfc7cfcacab81ab9002301701700802004211002200201400800,
  0xc080401348400813181008138480041305040113000000002000000000000000000000000010000000000000100000000000000018580048a22000011818482200a4260010100200921001001010002280c1c100587c32eef6e604c57c58ee22a6a6ae1d185ebeeef6f6c1c51a1cfeaec1c1c9c0f87f32eefef67ecdff78fe22beb6af9d9e7efeeefff6e7cdfe1efefec9c1c9d2ff7f3beefff7fecdff7fff3bbeffaf9dbf7ffffefff7e7cdff7ffefec9ddcbfa05501f01f00802004221002200201400800,
  0xc08040134840081318100813000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000002000100000008180a242028005050180a34a0300810140802808405041216020601c90000d05c382aa6a23809da509a0ab6a23809b07c9e2ec2e47dccd6361686a1c9c0c2f07e3a6feef67ecdda58de0bbea6bc0dbe7edeeecef6fdcdf636f6c6f1c9f1c2f17f3aefeef67ecddfdddf3bbeb7be3dbe7edeefeef6ffcdf677feeff1e9f1c203602602600802004241002200201400800,
  0xc080401348400813181008130000000000000000000000200000000000000000000000000000000000000000080820200884808000a80020020686801400900000c293801c1818a0434100007a7e30ee6ee6cc857efa7a213e269e8d961ab6a2ccd6d7c45c1cd8ec53415260fb7fb6ef6ff6fecd7fff7e23bebfbe8d9e7efeefecf6d7cdfc5cfcfd5b415be003401801800802004251002200201400800,
  0xc080401348400813181008130000000000000000000000000000000000000000000000000000000200000000305070620064c08058181802002480c11818008204c480801018800638013000307af2e22ee6e4c55e981e032666e4c5fe1c86aecef4f1c4d83e9e8639013802b87ef2ef6ef6fecd5fdf5f5bfee7fecdfe7e9eefcef6f5ccfe7ebeae3921399a03401c01c00802004261002200201400800,
  0xc0804013484008131810081300000000000000000000000000000000000000000000000000000020000000000000082040000000000000080000000000000000004040000004002000810000305e582a66061a0c12303a6842a60e09144c182880c25bc0b45470a493899080b27e786aeea65e0dbe327a68fee61e4d9e5c3e6eacf6dbccf454f4a5938992a0b37e7aefeef67ecdfe7bfe6bfee6fe4dde7ebeefecf6ffcdf5fdfced939b93b003502002000802004271002200201400800,
  0xc08040138480041305040113000000000000000000000000000000000000000000000000000000000001000000001000000022000000080000000000000000000000008000001022000180007a503008008426801030182a0204804410140400c5c400809014182620018000fa5c306a4ee466cd18b05e2a3a66ae5db654c42ecdc662c49056fca6b201f200fb7e306f6ee66ecddeb1de6bbe66beddb67edceecdf6f6cdfc5efca6fa09fa00fb7f32efeef77ecddfb1deebbff7beddbe7fdfefcdf6f7cdfd5efca7fb09fa30ff7fb3efffff7fcddffffffbbff7bedfbf7fdfefedf7ffddfddffceffb6bfa3a03702702700802004281002200201400800,
  0xc08040138480041300000000000000000000000000000000000000000100000000000000000100000000000000000000000000000000000000000000010080000000000000811080107e3a2a6ea688857e1a7e0026e610088408aaaae7668841f61c320c50815080717ebaef6ef6ffcd7f3b7e4bbeeebedd9e7efeeee7f6dccdf77df68c5081509002401701700802004291002200201400800,
  0xc0804013000000000000000000000000000000000000000000000000000000000001000000000000000000000000100000000000000000000100000000000000000100000012182200002281120810220200100090001000018080800008102a20811000307ad86a0ca6ee8d5e785a22fea4be00de0c982cc1e6dccdc41c10ae32c13080337ff8ee6ef6eecd5f785f22fea6fe1dfe7e9eeec5f6decdf41ef4ee32c132e2337ffdeffef6ffcd7fff7f2bfff6fe9dff7f9feecdf6ffcdfdfffdef33c332e2016020020008020042a1002200201400800,
  0xc080401384800413000000000000000000000000000000000000000000000000000000000001000000000000080000000000000000000000000000000100000000100000000100002048122a286400009040b8000002000c90082408830044000034088000499040287e726b2e666ec098c2ba002226b20c964ca62ae3e65480b234fac418499840387e72efeef67fc5fed3fe097e26fe9dde7ea6efeff6d4cdfe34fec498499850bb7f73efeef67fcdffdffe2bffe7febddf7ebfefeff7d5cdff77fed599ed99d8026021021008020042b1002200201400800,
  0x1000000400000000000000800000000000200000000000100000008100000008100001874106238a4a6043c507c024aa626051c541002f1b0c081183018c208c102c23a7ef1ee7af6eecd7e507e2beaa6ef0dde7cbeeef5f6c2cdfc36fcc60ac90bc2004016016008020042c1002200201400800,
  0xc08040130000000000000000000000000000000000000000010000000000000000010000101e582e80422a0092581e20a0262208901c142497c00080901c1424a041a040307e7beefef66ecddafade21ee26ef8dfa7e9eeed7f6cccdf21cf6eca041a168013014014008020042d1002200201400800,
  0xc0804013000000000000000000000000000000000000000000000000000000000001000010000000000000000000000000000000000000000100000000000000800100003058386ae02622009818d802a2242e4d94781860b144cc00b058700ec201c202f37e38eefef66fcdbe98ff13ae66afcd9e7cfeeef5f6cccdb47ef48ec245c31a014015015008020042e1002200201400800,
  0x100000000000000000000080000000000000000000000010000000000000000010000184410080a80260008101a2000c6204010141000018080001800102008816000585e326e3ea2e6815a325a680ee6224d18569ca6d3f284c15e14dea4288968a0787fb3ef3ef6eecd5e375ffaaee6af4dbe7edeeedff6a4cdfe54fea4688969a000501c01c008020042f1002200201400800,
  0xc0804013908010130504011300000000000000000000000000c000010000000000000000000000000000000010001000000020000004002000c10001100010002000000008100880000100003074fa26ecb222c41a541a22a2c5a281fa74302622b2ecc41c141ccca809a800317efaeeeef67ec55e565eb7bec5bec1fa7e31ee7ef6eec5de3cdeccae09ae12337ffbefeef7ffcdffffffbfbfd5bfcdfb7f33effff7eecddeffdecfee09eeb203501a01a00082004801002200201400800,
  0xc0804013908010130000000000000000000000000000000000000000000000000000000000000010100000288000000000000000000000000000102800008000000800000001001010041a2ac0c6e60932943222342334081a04102ae6c6c009dc18dc04042304189a7c9a6eccf6f689f2d4f22eb6e3b6489a7c9a6ef6f6cc89fc1cfc04442344189b7efbeeccf6fecdf6f5f62ebfe7bf49fb7e9beefef6cccdfc3efc474463449802502202200092004801002200201400800,
  0xc08040139080101300000000000000000000000000010000000000000000000000040000000000000010106080000000001000020081000010100060000080000004000000290000907cba6aca24fe84123412267ea17e01ba7c906afe24ca841e5c1e05022902d2d07cbaeecef6fe8dfeb6fe66fee1fe01ba7cd0eefef6ce8dfe5cfe2d0e690ed2db7ebbefcef7ffcdfef7fe77fff5ff21bb7edbeffff7cecdff5dff3d0efb0efe02501c01c000c2004801002200201400800,
  0xc080401390801013000000000002000000000000000000000000000000020000000000000000001030483a0264822280100010aeb481b4803a48300222826480c85ec800000100303a5e3a2eecf67689721472eefe83fe883a5e3a2e76f6ec89dc7edc04a443a4707b7ebbefecf677cdf7dff7ffffd3ffcbbb7e7bef77f6eccddcffdc8fb5c3b5f8024018018000d2004801002200201400800,
  0x8000000000000000000000000000000000000000000000000000000000000005c000000000000000000020000000000000000000000000000000000000000307c12028804d2c038b012220286f2811818100222068d815818188c0e660100307cbeaecec6f2c17cb0b6a6aea6f2c17a5adeaa7e66cdcd5c5adccc6e660130317fbeeeeef6ffcdffb1f6b7bee6fbc97b7fdfef7ff6cdcdde5bfcedeee7013200501f01f00102004801002200201400800,
  0xc080401348400813000000000000000000000000800000010000000000000000000000000000000090121c2e84863a89b210562e9084ba09b074442a26a2eb8090785844004c22989a7ebeeeccf67ecdf6127e2ebec4fa49fa7e74ee76f6efccfc7dde44444cab9802301b01b00112004801002200201400800]

private theorem passed3_4 : rows3_4.all verify = true := by decide +kernel

def words3 : List ℕ := rows3_0 ++ rows3_1 ++ rows3_2 ++ rows3_3 ++ rows3_4

theorem data3 : words3.all verify = true := by
  simp only [words3, List.all_append, Bool.and_true, passed3_0, passed3_1, passed3_2, passed3_3, passed3_4]
end

end Audit43.Binary.Eight.OctPrice
end
