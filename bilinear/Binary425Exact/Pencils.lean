import Binary425Exact.Squares
import Binary425Exact.ResidualLine
import Mathlib.FieldTheory.RatFunc.IntermediateField

/-!
# Two right inverses with linear entries

For a fixed 4 by 5 matrix G, call c attainable if every c eᵢ has a
preimage whose entries belong to the binary space H = ⟨1,t⟩. The same
then holds for c times any binary vector. For two attainable scalars
c and d, subtract the two preimages after multiplying by d and c
respectively. The difference is in the kernel of G, a line when c ≠ 0.
-/

set_option autoImplicit false
noncomputable section
namespace Pencils425
open Binary425 BinaryGrowth425 PolynomialLine425 ResidualWords425 Module Finset
open Polynomial
open scoped Classical

abbrev Four := Fin 4 → R
abbrev Five := Fin 5 → R
abbrev Bits := Fin 4 → F
abbrev Array45 := Fin 4 → Five
abbrev H := scaled 1 2

def act (G : Array45) : Five →ₗ[R] Four where
  toFun x i := ∑ j, G i j * x j
  map_add' _ _ := by ext; simp [mul_add,sum_add_distrib]
  map_smul' _ _ := by ext; simp [mul_sum,mul_left_comm]

def Target (G : Array45) (c : R) :=
  ∀ i, ∃ v : Five, (∀ j, v j ∈ H) ∧ act G v = c • Pi.single i 1

theorem one : (1 : R) ∈ H := by simpa using CubicWords425.pencil 1 0
theorem ind : t ∈ H := by simpa using CubicWords425.pencil 0 1

theorem bit {x : R} (m : x ∈ H) :
    ∃ u v : F, x = algebraMap F R u + t * algebraMap F R v := by
  obtain ⟨u,v,e⟩ := CubicWords425.split (g:=fun _ : Unit => x) (fun _ => m)
  exact ⟨u (),v (),congrFun e ()⟩

theorem bit_eq {x : R} (m : x ∈ H) : x = 0 ∨ x = 1 ∨ x = t ∨ x = 1+t := by
  obtain ⟨u,v,rfl⟩ := bit m
  rcases ResidualLine425.binary u with rfl|rfl <;>
    rcases ResidualLine425.binary v with rfl|rfl <;> simp

theorem bit_inj {J : Type} {u v : J → F} (e : bitWord u = bitWord v) : u = v :=
  funext fun i => (algebraMap F R).injective (congrFun e i)

variable {G : Array45} {c d : R}

theorem Target.add (h : Target G c) (k : Target G d) : Target G (c+d) := by
  intro i
  obtain ⟨x,m,e⟩ := h i
  obtain ⟨y,n,f⟩ := k i
  exact ⟨x+y,fun j => H.add_mem (m j) (n j),by rw [map_add,e,f,add_smul]⟩

theorem Target.scale (h : Target G c) (s : R) : Target (s • G) (s*c) := by
  intro i
  obtain ⟨x,m,e⟩ := h i
  refine ⟨x,m,?_⟩
  rw [mul_smul,← e]
  funext k
  simp only [act,LinearMap.coe_mk,AddHom.coe_mk,Pi.smul_apply,smul_eq_mul,mul_assoc,mul_sum]

theorem Target.lift (h : Target G c) (u : Bits) :
    ∃ v : Five, (∀ j, v j ∈ H) ∧ act G v = c • bitWord u := by
  choose w m e using h
  refine ⟨∑ i, algebraMap F R (u i) • w i,?_,?_⟩
  · intro j
    rw [Finset.sum_apply]
    apply H.sum_mem
    intro i _
    rw [Pi.smul_apply,smul_eq_mul,← Algebra.smul_def]
    exact H.smul_mem _ (m i j)
  · rw [map_sum]
    funext i
    simp [map_smul,e,Finset.sum_apply,Pi.single_apply,bitWord,mul_comm]

theorem Target.kernel (h : Target G c) (nz : c ≠ 0) : finrank R (act G).ker = 1 := by
  have sur : Function.Surjective (act G) := by
    choose w _ e using h
    intro y
    refine ⟨∑ i, (y i / c) • w i,?_⟩
    rw [map_sum]
    funext i
    simp [map_smul,e,Finset.sum_apply,Pi.single_apply,nz]
  have dim := LinearMap.finrank_range_add_finrank_ker (act G)
  rw [LinearMap.range_eq_top.mpr sur,finrank_top,finrank_pi,finrank_pi,
    Fintype.card_fin,Fintype.card_fin] at dim
  omega

/-- The only elements of F₂(t) acting on a finite nonzero set by
multiplication are zero and one. -/
theorem scalar (S : Set R) (finite : S.Finite) (c : R) (m : c ∈ S) (nz : c ≠ 0)
    (z : R) (stable : ∀ x ∈ S, z * x ∈ S) : z = 0 ∨ z = 1 := by
  have alg : ∃ a : F, z = RatFunc.C a := by
    by_contra no
    have tr := transcendental_iff_injective.mp (RatFunc.transcendental_of_ne_C z no)
    have orbit (n : ℕ) : z^n * c ∈ S := by
      induction n with
      | zero => simpa using m
      | succ n ih => rw [pow_succ',mul_assoc]; exact stable _ ih
    let := finite.fintype
    obtain ⟨i,j,ne,e⟩ := Finite.exists_ne_map_eq_of_infinite
      (fun n : ℕ => (⟨z^n * c,orbit n⟩ : S))
    have eq : z^i = z^j := mul_right_cancel₀ nz (congrArg Subtype.val e)
    have f : (Polynomial.X : F[X])^i = Polynomial.X^j := tr (by simp [eq])
    exact ne (by simpa using congrArg Polynomial.natDegree f)
  obtain ⟨a,rfl⟩ := alg
  rcases ResidualLine425.binary a with rfl|rfl <;> simp

end Pencils425
end
