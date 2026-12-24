module
public import Fourteen.MaskRank
public import Fourteen.RowBasis
public import Check14.Rows
@[expose] public section
namespace Fourteen.Matrix
open Search Submodule Module

def Represents (r : Rows) (w : Wire Input) := ∀ i : Ix, ∀ z, polar (unitBit i) z w = mask (r i) z
def Canonical (w : Wire Input) := w 0 = 0 ∧ ∀ i, w (unitBit i) = 0
def cleanProd (a b : Nat) := mask a * mask b + mask (a &&& b)

variable {r s : Rows} {w v : Wire Input}

theorem Canonical.sum (a : Canonical w) (b : Canonical v) : Canonical (w+v) :=
  ⟨by simp [a.1,b.1],fun i => by simp [a.2,b.2]⟩

theorem clean_zero (a b) : Canonical (cleanProd a b) := by
  refine ⟨by simp [cleanProd,mask_at_zero],fun i => ?_⟩
  simp only [cleanProd,Pi.add_apply,Pi.mul_apply,mask_at_unit,bit,Nat.testBit_and]
  cases a.testBit i.val <;> cases b.testBit i.val <;> decide

theorem Represents.sum (a : Represents r w) (b : Represents s v) :
    Represents (plusRows r s) (w+v) := by
  intro i z
  rw [map_add,a,b,plusRows,mask_xor,Pi.add_apply]

theorem represents_product (a b : Nat) : Represents (productRows a b) (cleanProd a b) := by
  intro i z
  rw [cleanProd,map_add,LinearMap.mem_ker.mp (flat _ _ (mask_mem _)),add_zero,
    polar_product (mask_mem _) (mask_mem _)]
  simp [linearPart,det,mask_at_unit,mask_at_zero,productRows,mask_xor,bit]
  cases a.testBit i.val <;> cases b.testBit i.val <;> simp [add_comm]

theorem Represents.affine (a : Represents r w) {f : Wire Input} (e : f ∈ affine Input) :
    Represents r (w+f) := by
  rw [affine_input] at e
  intro i z
  rw [map_add,LinearMap.mem_ker.mp (flat _ _ e),add_zero,a]

theorem same_eq (a : Represents r w) (b : Represents s v) (u : Canonical w) (d : Canonical v)
    (e : sameRows r s) : w = v := by
  have h : w+v = 0 := by
    apply delta_unique _ (u.sum d).1
    intro i z
    have k : r i = s i := eq_of_beq (List.all_eq_true.mp e i (by simp))
    have q : polar (unitBit i) z (w+v) = 0 := by rw [map_add,a,b,k,bit_twice]
    change (w+v) (unitBit i+z) + (w+v) (unitBit i) + (w+v) z + (w+v) 0 = 0 at q
    rwa [add_comm (unitBit i),(u.sum d).2,add_zero,(u.sum d).1,add_zero] at q
  rw [← add_zero w,←h,←add_assoc,twice,zero_add]

def imageRows (w : Wire Input) : Reg Input := span F (Set.range fun i : Ix =>
  (fun z => polar (unitBit i) z w : Wire Input))

theorem Represents.rank (a : Represents r w) {n : Nat} (e : rankTest r n) :
    n < finrank F (imageRows w) := by
  simp only [rankTest,Bool.and_eq_true_iff,decide_eq_true_eq,Array.all_eq_true] at e
  apply e.2.trans_le
  refine calculated_rank (Array.ofFn r) ?_ ?_
  case refine_2 =>
    intro u hu
    obtain ⟨i,hi,rfl⟩ := Array.mem_iff_getElem.mp hu
    exact e.1 _ _
  intro i hi
  obtain ⟨j,rfl⟩ := Array.mem_ofFn.mp hi
  exact subset_span ⟨j,funext (a j)⟩

theorem rank_affine (e : w ∈ affine Input) : imageRows w = ⊥ := by
  rw [affine_input] at e
  apply le_bot_iff.mp
  apply span_le.mpr
  rintro _ ⟨i,rfl⟩
  exact show (fun z => polar (unitBit i) z w) = 0 from
    funext (fun z => LinearMap.mem_ker.mp (flat _ _ e))

theorem rank_sum (w v : Wire Input) :
    finrank F (imageRows (w+v)) ≤ finrank F (imageRows w) + finrank F (imageRows v) := by
  apply le_trans _ (finrank_add_le_finrank_add_finrank (imageRows w) (imageRows v))
  apply finrank_mono
  apply span_le.mpr
  rintro _ ⟨i,rfl⟩
  have e (t : Wire Input) : (fun z => polar (unitBit i) z t) ∈ imageRows t :=
    subset_span ⟨i,rfl⟩
  change (fun z => polar (unitBit i) z (w+v)) ∈ imageRows w ⊔ imageRows v
  simp only [map_add]
  exact add_mem_sup (e w) (e v)

theorem rank_product (a : w ∈ affine Input) (b : v ∈ affine Input) :
    finrank F (imageRows (w*v)) ≤ 2 := by
  rw [affine_input] at a b
  let p : Bool → Wire Input := fun j => if j then linearPart w else linearPart v
  apply le_trans _ ((finrank_range_le_card (R:=F) p).trans (by decide : Fintype.card Bool ≤ 2))
  apply finrank_mono
  apply span_le.mpr
  rintro _ ⟨i,rfl⟩
  let U := span F (Set.range p)
  have h : linearPart w ∈ U := subset_span ⟨true,rfl⟩
  have g : linearPart v ∈ U := subset_span ⟨false,rfl⟩
  have e : (fun z => polar (unitBit i) z (w*v)) =
      linearPart w (unitBit i) • linearPart v + linearPart v (unitBit i) • linearPart w :=
    funext fun z => polar_product a b _ z
  change (fun z => polar (unitBit i) z (w*v)) ∈ U
  rw [e]
  exact U.add_mem (U.smul_mem _ g) (U.smul_mem _ h)

theorem rank_ordinary (e : ordinary w) : finrank F (imageRows w) ≤ 2 := by
  obtain ⟨l,hl,m,hm,h⟩ := e
  have k := rank_sum (w+l*m) (l*m)
  rw [rank_affine h,finrank_bot,zero_add,add_assoc,twice,add_zero] at k
  exact k.trans (rank_product hl hm)

theorem rank_signed {c : F} (e : Signed w c) : finrank F (imageRows w) ≤ 4 := by
  obtain ⟨l,hl,m,hm,u,hu,v,hv,rfl⟩ := e.1
  apply (rank_sum ..).trans
  apply Nat.add_le_add _ (rank_product hu hv)
  exact rank_ordinary ⟨_,hl,_,hm,by rw [add_assoc,twice,add_zero]; exact const_mem _⟩
end Fourteen.Matrix
