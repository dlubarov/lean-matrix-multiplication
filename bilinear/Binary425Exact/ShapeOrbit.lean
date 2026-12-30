import Binary425Exact.FiniteReduction

/-!
# Moving a hypothetical solution through binary changes of basis

Keep the two target conditions during minimization. For the transformed
matrix it suffices to prove the entry formula. The spanning and product
conditions then follow from the general changes of basis.
-/

set_option autoImplicit false
noncomputable section
namespace ShapeOrbit425
open Binary425 BinaryGrowth425 Pencils425 OuterBases425 MovePencils425 Multiplier425
open Cubics425 Shapes425 ResidualWords425
open Matrix
open scoped Classical

def Witness (M : Array45) (l : Five) : Prop :=
  (∀ j, l j ∈ H) ∧ Distinct l ∧ Target M β ∧ Target M (t*β) ∧
    ∃ (x y : Fin 32 → X4) (u v : Fin 32 → X5), Projection425.Spans x y u v ∧
      ∀ j, Fits M l (x j) (y j) (u j) (v j)

def Possible (S : Shape) := ∃ M l, Represents S M ∧ Witness M l

variable {M : Array45} {l : Five} {S : Shape}

theorem Witness.change (w : Witness M l) (P : Change 4) (Q : Change 5) :
    Witness (transform P Q M) (l ᵥ* mat Q.fwd) := by
  obtain ⟨lin,d,h,k,x,y,u,v,s,e⟩ := w
  exact ⟨subspace_mul Q.fwd H lin,distinct Q d,target P Q h,target P Q k,
    _,_,_,_,spans P Q s,fun j => fit P Q (e j)⟩

theorem start (fail : ¬ Reduction425.NoScaled) : ∃ S, Possible S := by
  unfold Reduction425.NoScaled at fail
  obtain ⟨a,b,p,form,_,large⟩ := not_not.mp fail
  obtain ⟨u,l,G,m,lin,dist,deg,t₁,t₂⟩ := normal form (Fintype.card_fin _) large
  obtain ⟨P,Q,hit⟩ := matched t₁ t₂
  obtain ⟨S,rep⟩ := represent (cubics P Q deg) (first P Q hit)
  have w : Witness G l := ⟨lin,dist,t₁,t₂,_,_,_,_,Projection425.realize a b p form,
    fun j => FiniteReduction425.basis_fits m j⟩
  exact ⟨S,_,_,rep,w.change P Q⟩

theorem Possible.data (s : Possible S) :
    admissible S ∧ ∃ c d : X5, c ≠ 0 ∧ d ≠ 0 ∧ c ≠ d ∧ success S c d := by
  obtain ⟨M,l,rep,lin,dist,h,k,x,y,u,v,span,f⟩ := s
  obtain ⟨c,d,e⟩ := CubicWords425.split lin
  change l = mix c d at e
  subst l
  obtain ⟨nc,nd,ne⟩ := Shapes425.independent dist
  exact ⟨images rep h k,c,d,nc,nd,ne,x,y,u,v,span,fun j => Shapes425.lifted rep (f j)⟩

abbrev Byte := Fin 2 → Fin 4 → F
abbrev Digit := Fin 4 → F

def value (d : Digit) : R := ev (poly d)
def last (j : Fin 2) : Fin 5 := ⟨j.val + 3,by omega⟩
def embed (j : Fin 3) := j.castSucc.castSucc

theorem fixed (m : Represents S M) (i) (j : Fin 3) :
    M i (embed j) = if i = j.castSucc then β else 0 := by
  rw [← m,entry,dite_eq_left (show (embed j).val < 3 from j.isLt)]
  have eq : i.val = (embed j).val ↔ i = j.castSucc := Fin.ext_iff.symm
  simp only [eq]
  split <;> simp [ev_beta]

theorem tail (m : Represents S M) (i j) : M i (last j) = value (S i j) := by
  rw [← m,entry,dite_eq_right (by simp [last])]
  rfl

theorem represents (fixed : ∀ i j, M i (embed j) = if i = j.castSucc then β else 0)
    (tail : ∀ i j, M i (last j) = value (S i j)) : Represents S M := by
  intro i j
  by_cases h : j.val < 3
  · let k : Fin 3 := ⟨j.val,h⟩
    have e : j = embed k := rfl
    rw [e,fixed,entry,dite_eq_left (show (embed k).val < 3 from h)]
    have id : i.val = (embed k).val ↔ i = k.castSucc := Fin.ext_iff.symm
    simp only [id]
    split <;> simp [ev_beta]
  · let k : Fin 2 := ⟨j.val-3,by omega⟩
    have e : j = last k := Fin.ext (by simp [k,last]; omega)
    rw [e,tail,entry,dite_eq_right (by simp [last])]
    rfl

theorem value_add (u v : Digit) : value (u+v) = value u + value v := by
  simp only [value,poly,Pi.add_apply,map_add,add_mul,Finset.sum_add_distrib,map_sum]

theorem value_zero : value 0 = 0 := by simp [value,poly]

def betaBits : Digit := ![0,1,1,0]

theorem value_beta : value betaBits = β := by
  simp [value,poly,betaBits,Fin.sum_univ_succ,β,t,add_comm]

end ShapeOrbit425
end
