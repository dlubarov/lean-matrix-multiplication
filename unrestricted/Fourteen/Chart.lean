module
public import Fourteen.Signals
public import Fourteen.Parents
public import Check14.Keys
@[expose] public section

namespace Fourteen.Matrix
open Search Submodule

def parametrization (d : Chart) (z : Input) : Input :=
  ((fun i j => mask d.xs[i.val+3*j.val]! z),
   (fun j i => mask d.xs[i.val+3*j.val+6]! z))

theorem chart_param (d : Chart) : Param (parametrization d) := by
  rw [Param,affine_input]
  apply map_le_iff_le_comap.mpr
  apply span_le.mpr
  rintro w (rfl|⟨i|i,rfl⟩|⟨i|i,rfl⟩)
  · exact constant 1
  all_goals exact mask_mem _

theorem chart_pull (d : Chart) (r : Nat) (z : Input) :
    mask r (parametrization d z) = mask (d.pull r) z := by
  have e (i a) : mask (liftBit r i a) z = bit r i * mask a z := by
    cases t : r.testBit i <;> simp [bit,liftBit,t]
  simp only [Chart.pull,mask_xor,Pi.add_apply,e]
  conv => lhs; unfold mask mix triple
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  rfl

def qcell (d : Chart) (e : Cell) :=
  cleanProd d.xs[e.1.val]! d.xs[e.2.val+6]! +
    cleanProd d.xs[e.1.val+3]! d.xs[e.2.val+9]!

theorem qcell_mem (d : Chart) (e : Cell) : qcell d e ∈ required (parametrization d) := by
  have h : restrictW (parametrization d) (entry e) ∈ required (parametrization d) :=
    mem_sup_right (mem_map_of_mem (subset_span ⟨e,rfl⟩))
  have a (n) : mask n ∈ required (parametrization d) :=
    mem_sup_left (by rw [affine_input]; exact mask_mem _)
  rw [qcell,cleanProd,cleanProd,add_add_add_comm]
  exact (required _).add_mem h ((required (parametrization d)).add_mem (a _) (a _))

def qselect (d : Chart) : List Cell → Nat → Wire Input
  | [],_ => 0
  | e::es,c => (if c.testBit 0 then qcell d e else 0) + qselect d es (c/2)

def labeled (d : Chart) := qselect d d.cells

theorem qselect_data (d : Chart) (es : List Cell) (c : Nat) :
    let w := qselect d es c
    w ∈ required (parametrization d) ∧ Canonical w ∧ Represents (pickRows (es.map d.line) c) w := by
  induction es generalizing c with
  | nil =>
    refine ⟨zero_mem _,⟨rfl,fun i => rfl⟩,?_⟩
    intro i z
    simp [qselect,pickRows]
  | cons e es ih =>
    obtain ⟨mem,can,repr⟩ := ih (c/2)
    have eq : Represents (d.line e) (qcell d e) :=
      (represents_product _ _).sum (represents_product _ _)
    have clean : Canonical (qcell d e) := (clean_zero _ _).sum (clean_zero _ _)
    cases h : c.testBit 0
    · have f : pickRows ((e::es).map d.line) c = pickRows (es.map d.line) (c/2) := by
        funext i; simp [pickRows,h]
      simp only [qselect,h,Bool.false_eq_true,↓reduceIte,zero_add,f]
      exact ⟨mem,can,repr⟩
    · have f : pickRows ((e::es).map d.line) c =
          plusRows (d.line e) (pickRows (es.map d.line) (c/2)) := by
        funext i; simp [pickRows,h,plusRows]
      simp only [qselect,h,↓reduceIte,f]
      exact ⟨(required _).add_mem (qcell_mem d e) mem,clean.sum can,eq.sum repr⟩

theorem labeled_zero (d : Chart) : labeled d 0 = 0 := by
  unfold labeled
  generalize d.cells = es
  induction es <;> simp [qselect,Nat.testBit, *]

theorem labeled_xor (d : Chart) (a b) :
    labeled d (a ^^^ b) = labeled d a + labeled d b := by
  unfold labeled
  generalize d.cells = es
  induction es generalizing a b with
  | nil => simp [qselect]
  | cons e es ih =>
    have div : (a ^^^ b)/2 = a/2 ^^^ b/2 := by
      simpa [Nat.shiftRight_eq_div_pow] using (show (a ^^^ b) >>> 1 = a >>> 1 ^^^ b >>> 1 from Nat.shiftRight_xor_distrib)
    simp only [qselect,div,ih, Nat.testBit_xor]
    rw [add_add_add_comm (if a.testBit 0 then _ else _)]
    cases a.testBit 0 <;> cases b.testBit 0 <;> simp

end Fourteen.Matrix
