import Binary425Exact.Generator
import Binary425Exact.Transfer

/-!
# The two descriptions of a residual agree

The binary argument keeps four coefficients. The growth argument works
over F₂(t). Encoding the coefficients recovers exactly the word obtained
by subtracting the square products with the prescribed output.
-/

set_option autoImplicit false
noncomputable section
namespace Encoding425
open Binary425 BinaryGrowth425 ResidualWords425 CubicWords425 Module
open Cubic425 Lifts425 Polynomial
open scoped Classical

variable {J : Type} [Fintype J] {a : J → Left} {b : J → Right} {p : J → Out}

theorem formula (w : ResidualRank425.Bits) :
    encode w = algebraMap F R (w 0 1) + algebraMap F R (w 0 0) * t +
      algebraMap F R (w 1 1) * t ^ 2 + algebraMap F R (w 1 0) * t ^ 3 := by
  change ev (poly w) = _
  simp only [poly,map_add,map_mul,map_pow,constant,pow_zero,pow_one,mul_one,t]

def tile (u : Left) (v : Right) (q : Fin 4 × Fin 5) : ResidualRank425.Bits :=
  fun k l => ResidualRank425.raw u v k l q.1 q.2

omit [Fintype J] in
theorem tile_eq (a : J → Left) (b : J → Right) (s : J) (q : Fin 4 × Fin 5) :
    encode (tile (a s) (b s) q) = leftWord a q.1 s ^ 2 * rightWord b q.2 s := by
  rw [formula]
  simp only [tile,ResidualRank425.raw,Matrix.of_apply,CrossRows425.x,CrossRows425.y,
    map_mul,leftWord,rightWord,Binary425.mixed,A,B,CharTwo.add_sq,mul_pow,bit_sq]
  ring

theorem block (p : J → Out) (w : J → F) (u : Left) (v : Right) :
    ResidualRank425.blockWord (ResidualRank425.pay p w) u v =
      ∑ q : Fin 4 × Fin 5, (∑ j, p j q.1 q.2 * w j) • tile u v q := by
  funext k l
  simp only [ResidualRank425.blockWord,ResidualRank425.pay,ResidualRank425.pairing,
    LinearMap.coe_mk,AddHom.coe_mk,LinearMap.sum_apply,LinearMap.smul_apply,
    Finset.sum_apply,Pi.smul_apply,smul_eq_mul,tile,Fintype.sum_prod_type,
    Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro m _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem correction_eq (a : J → Left) (b : J → Right) (p : J → Out) (w : J → F) (s : J) :
    encode (ResidualRank425.blockWord (ResidualRank425.pay p w) (a s) (b s)) =
      correction a b p (bitWord w) s := by
  rw [block,map_sum]
  simp only [map_smul,tile_eq,correction,Finset.sum_apply,binary_output,Pi.smul_apply,
    Pi.mul_apply,Pi.pow_apply,smul_eq_mul]
  simp only [Algebra.smul_def]

theorem residual_eq (a : J → Left) (b : J → Right) (p : J → Out) (w : J → F) :
    Generator425.encodeWord (ResidualRank425.residual a b p w) =
      residual a b p (bitWord w) := by
  funext s
  change encode (w s • ResidualRank425.mask -
      ResidualRank425.blockWord (ResidualRank425.pay p w) (a s) (b s)) =
      β * algebraMap F R (w s) - correction a b p (bitWord w) s
  rw [map_sub,map_smul,correction_eq,encode_mask,Algebra.smul_def,mul_comm,β]

theorem word_eq (a : J → Left) (b : J → Right) (p : J → Out) (c : Index) :
    Generator425.word a b p c = col a b p c :=
  residual_eq a b p (H a b c)

theorem rank_eq (a : J → Left) (b : J → Right) (p : J → Out) :
    ResidualRank425.delta a b p = δ a b p := by
  let T := Submodule.span F (Set.range (ResidualRank425.residual a b p ∘ CrossRank425.columns a b))
  have inj : Function.Injective (Generator425.encodeWord (J:=J)) :=
    fun _ _ h => funext fun j => Cubic425.injective (congrFun h j)
  have h : T.map Generator425.encodeWord = family a b p := by
    unfold T family
    rw [Submodule.map_span,← Set.range_comp]
    exact congrArg (fun f : Index → J → R => Submodule.span F (Set.range f)) (funext (word_eq a b p))
  unfold δ
  rw [← h,← (Submodule.equivMapOfInjective _ inj _).finrank_eq]
  rfl

theorem lift_entry (a : J → Left) (b : J → Right) (p : J → Out)
    (s : ListOf a b) (c : Index) :
    encode (LiftRank425.entry a b p (left a b s) (right a b s) c) =
    col (left a b) (right a b) (out a b p) c s := by
  rw [← word_eq]
  have same : ResidualRank425.pay (out a b p)
      (CrossRank425.columns (left a b) (right a b) c) =
      ResidualRank425.pay p (CrossRank425.columns a b c) := by
    have z : ResidualRank425.pairing 0 = 0 := by
      ext
      simp [ResidualRank425.pairing]
    change ∑ j, CrossRank425.columns (left a b) (right a b) c j •
      ResidualRank425.pairing (out a b p j) = _
    rw [Fintype.sum_sum_type]
    simp only [out,Sum.elim_inr,z,smul_zero,Finset.sum_const_zero,add_zero]
    rfl
  change encode (LiftRank425.entry a b p (left a b s) (right a b s) c) =
    encode (LiftRank425.entry (left a b) (right a b) (out a b p) (left a b s) (right a b s) c)
  rw [LiftRank425.entry,LiftRank425.entry,same]

end Encoding425
end
