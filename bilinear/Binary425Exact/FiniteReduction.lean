import Binary425Exact.Reduction
import Binary425Exact.Shapes

/-!
# Four finite hypotheses suffice for rank 33

The scaled-case hypothesis is replaced here by a binary search problem.
The first three columns are fixed and the other eight cubics are recorded
by 32 bits. Conversely a successful list of 32 products already yields
a length-32 formula, independently of the other three exclusions.
-/

set_option autoImplicit false
noncomputable section
namespace FiniteReduction425
open Binary425 BinaryGrowth425 Pencils425 OuterBases425 MovePencils425
open Multiplier425 Cubics425 Shapes425 ResidualWords425
open scoped Classical

variable {a : Fin 32 → Left} {b : Fin 32 → Right} {p : Fin 32 → Out}

theorem basis_fits {u : Lifts425.ListOf a b → R} {l : Five} {G : Array45}
    (m : Model (Lifts425.left a b) (Lifts425.right a b) u l G) (j : Fin 32) :
    Fits G l (Projection425.cols a 0 j) (Projection425.cols a 1 j)
      (Projection425.rows b 1 j) (Projection425.rows b 0 j) := by
  let s : Lifts425.ListOf a b := .inl j
  have q := congrFun m.sq s
  rw [Finset.sum_apply] at q
  funext i
  have h := congrFun (m.rows i) s
  rw [Finset.sum_apply,Pi.mul_apply,← q] at h
  exact h

theorem exclude_scaled (exclude : Excluded) : Reduction425.NoScaled := by
  rintro ⟨a,b,p,form,_,large⟩
  obtain ⟨u,l,G,m,lin,dist,deg,t₁,t₂⟩ := normal form (Fintype.card_fin _) large
  obtain ⟨P,Q,hit⟩ := matched t₁ t₂
  obtain ⟨S,rep⟩ := represent (cubics P Q deg) (first P Q hit)
  obtain ⟨c,d,e⟩ := CubicWords425.split (subspace_mul Q.fwd H lin)
  change _ = mix c d at e
  obtain ⟨nc,nd,ne⟩ := Shapes425.independent (e ▸ distinct Q dist)
  apply exclude S c d (images rep (target P Q t₁) (target P Q t₂)) nc nd ne
  have span := Projection425.realize a b p form
  refine ⟨_,_,_,_,spans P Q span,fun j => ?_⟩
  apply Shapes425.lifted rep
  rw [← e]
  exact fit P Q (basis_fits m j)

theorem no_success (eq : Binary425Exact.rank F = 33) (S : Shape) (c d : X5) :
    ¬ success S c d := by
  rintro ⟨x,y,u,v,span,_⟩
  obtain ⟨p,basis⟩ := Projection425.basis_of_spans x y u v span
  have valid : Binary425Exact.HasFormula F 32 :=
    ⟨fun j => Projection425.left (x j) (y j),fun j => Projection425.right (u j) (v j),p,
      Projection425.extend_basis _ _ _ basis⟩
  have le := Binary425Exact.rank_le valid
  omega

theorem necessary (eq : Binary425Exact.rank F = 33) : Excluded :=
  fun S c d _ _ _ _ => no_success eq S c d

theorem rank_eq_33_iff (eight : Projection425.NoEight)
    (seven : Projection425.NoSmallThirteen) (six : Projection425.NoDirectFourteen) :
    Binary425Exact.rank F = 33 ↔ Excluded :=
  ⟨necessary,fun exclude => (Reduction425.rank_eq_33_iff eight seven six).mpr (exclude_scaled exclude)⟩

theorem exact_ranks (eight : Projection425.NoEight)
    (seven : Projection425.NoSmallThirteen) (six : Projection425.NoDirectFourteen)
    (scaled : Excluded) :
    Binary425Exact.rank F = 33 ∧ Binary425Exact.rank ℤ = 33 :=
  Reduction425.exact_ranks eight seven six (exclude_scaled scaled)

end FiniteReduction425
end
