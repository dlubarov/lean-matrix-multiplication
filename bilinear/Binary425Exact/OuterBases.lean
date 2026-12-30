import Binary425Exact.ThreeTargets

/-!
# Extending the three matched directions to binary bases

Changing the two outer bases acts by invertible row and column
operations on each of the four blocks of a product. The condition
that the product list span every multiplication slice is preserved.
-/

set_option autoImplicit false
noncomputable section
namespace OuterBases425
open Binary425 Pencils425 ResidualWords425 BinaryGrowth425 Module Matrix
open scoped Classical

abbrev Square (n : ℕ) := Matrix (Fin n) (Fin n) F

structure Change (n : ℕ) where
  fwd : Square n
  back : Square n
  left : back * fwd = 1
  right : fwd * back = 1

variable {n d : ℕ}

theorem extend {v : Fin d → Fin n → F} (hv : LinearIndependent F v) (lt : d < n) :
    ∃ w : Fin (d+1) → Fin n → F, LinearIndependent F w ∧ ∀ i, w i.castSucc = v i := by
  have low : finrank F (Submodule.span F (Set.range v)) < finrank F (Fin n → F) := by
    rw [finrank_span_eq_card hv,finrank_pi,Fintype.card_fin,Fintype.card_fin]
    exact lt
  obtain ⟨x,hx⟩ := Submodule.exists_of_finrank_lt _ low
  have z := hx 1 one_ne_zero
  rw [one_smul] at z
  exact ⟨_,hv.finSnoc z,fun i => Fin.snoc_castSucc _ _ i⟩

theorem change_basis {v : Fin n → Fin n → F} (hv : LinearIndependent F v) :
    ∃ P : Change n, P.fwd.col = v := by
  let M : Square n := Matrix.of (fun i j => v j i)
  have inv : IsUnit M := mulVec_injective_iff_isUnit.mp (mulVec_injective_iff.mpr hv)
  have u := (isUnit_iff_isUnit_det _).mp inv
  exact ⟨⟨M,M⁻¹,nonsing_inv_mul M u,mul_nonsing_inv M u⟩,rfl⟩

theorem lifted {z : Fin 3 → Bits} {w : Fin 3 → Fin 5 → F} {G : Array45}
    (hz : LinearIndependent F z)
    (e : ∀ i, act G (bitWord (w i)) = β • bitWord (z i)) :
    LinearIndependent F w := by
  have add {m : ℕ} (u : Fin 3 → Fin m → F) (c : Fin 3 → F) :
      bitWord (∑ i, c i • u i) = ∑ i, algebraMap F R (c i) • bitWord (u i) := by
    funext j
    simp [bitWord,Finset.sum_apply]
  rw [Fintype.linearIndependent_iff]
  intro c h
  apply Fintype.linearIndependent_iff.mp hz c
  apply bit_inj
  have f := congrArg (act G) (add w c)
  rw [h,show bitWord (0 : Fin 5 → F) = 0 from by ext; simp [bitWord],map_zero,map_sum] at f
  simp only [map_smul,e,smul_comm (algebraMap F R _) β,← Finset.smul_sum] at f
  rw [add,show bitWord (0 : Bits) = 0 from by ext; simp [bitWord]]
  exact (smul_eq_zero.mp f.symm).resolve_left t_valid

theorem matched {G : Array45} (h : Target G β) (k : Target G (t*β)) :
    ∃ (P : Change 4) (Q : Change 5), ∀ i : Fin 3,
      act G (bitWord (Q.fwd.col i.castSucc.castSucc)) =
        β • bitWord (P.fwd.col i.castSucc) := by
  obtain ⟨z,w,hz,e⟩ := ThreeTargets425.three h k
  obtain ⟨z',hz',f⟩ := extend hz (by decide)
  obtain ⟨w',hw',g⟩ := extend (lifted hz e) (by decide)
  obtain ⟨w'',hw'',l⟩ := extend hw' (by decide)
  obtain ⟨P,hp⟩ := change_basis hz'
  obtain ⟨Q,hq⟩ := change_basis hw''
  exact ⟨P,Q,fun i => by rw [hp,hq,l,g,f,e]⟩

variable {J : Type} [Fintype J]

def move (P : Change n) (u : J → Fin n → F) (j : J) := P.back *ᵥ u j

theorem blocks (P : Change 4) (Q : Change 5) (x : J → Fin 4 → F) (y : J → Fin 5 → F)
    (w : J → F) :
    Projection425.combine (Projection425.prod (move P x) (move Q y)) w =
      P.back * Projection425.combine (Projection425.prod x y) w * Q.backᵀ := by
  have eq (i) : Projection425.prod x y i = vecMulVec (x i) (y i) := rfl
  change (∑ i, w i • vecMulVec (P.back *ᵥ x i) (Q.back *ᵥ y i)) =
    P.back * (∑ i, w i • Projection425.prod x y i) * Q.backᵀ
  simp only [Matrix.mul_sum,Matrix.sum_mul,eq,Matrix.mul_smul,Matrix.smul_mul,
    Matrix.mul_vecMulVec,Matrix.vecMulVec_mul,Matrix.vecMul_transpose]

theorem spans (P : Change 4) (Q : Change 5) {x y : J → Fin 4 → F} {u v : J → Fin 5 → F}
    (s : Projection425.Spans x y u v) :
    Projection425.Spans (move P x) (move P y) (move Q u) (move Q v) := by
  intro z
  obtain ⟨w,a,b,c,d⟩ := s (P.fwd * z * Q.fwdᵀ)
  refine ⟨w,?_⟩
  have eq : P.back * (P.fwd * z * Q.fwdᵀ) * Q.backᵀ = z := by
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,P.left,Matrix.one_mul,Matrix.mul_assoc,
      ← Matrix.transpose_mul,Q.left,Matrix.transpose_one,Matrix.mul_one]
  simp only [blocks,a,b,c,d,eq,Matrix.mul_zero,Matrix.zero_mul,and_self]

end OuterBases425
end
