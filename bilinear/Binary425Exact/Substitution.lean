import Binary425Exact.Grid

/-!
# Two binary substitutions on the input pencils

Reverse the coefficients or send X to X + 1. For reversal we evaluate
at 1/t and multiply by the appropriate power of t. Both sides of a
product equation have total homogeneous degree four.
-/

set_option autoImplicit false
noncomputable section
namespace Substitution425
open Binary425 Grid425 Shapes425 ShapeOrbit425 Polynomial

def rev (a : Digit) : Digit := ![a 3,a 2,a 1,a 0]

def shift (a : Digit) : Digit := ![a 0+a 1+a 2+a 3,a 1+a 3,a 2+a 3,a 3]

def substAt (s : R) : F[X] →+* R := eval₂RingHom (algebraMap F R) s

theorem at_C (s : R) (a : F) : substAt s (C a) = algebraMap F R a := eval₂_C _ _
theorem at_X (s : R) : substAt s X = s := eval₂_X _ _

theorem rev_linear (a b : F) :
    ev (lin b a) = t * substAt t⁻¹ (lin a b) := by
  have nz : t ≠ 0 := fun h => t_valid (by simp [h])
  rw [ev_lin,lin,map_add,map_mul,at_C,at_C,at_X]
  field_simp
  ring

theorem shift_linear (a b : F) :
    ev (lin (a+b) b) = 1 * substAt (t+1) (lin a b) := by
  rw [ev_lin,lin,map_add,map_add,map_mul,at_C,at_C,at_X]
  ring

theorem rev_cubic (a : Digit) :
    ev (poly (rev a)) = t^3 * substAt t⁻¹ (poly a) := by
  have nz : t ≠ 0 := fun h => t_valid (by simp [h])
  simp [poly,rev,Fin.sum_univ_succ,at_C,at_X,show ev X = t from rfl]
  field_simp; ring

theorem shift_cubic (a : Digit) :
    ev (poly (shift a)) = (1:R)^3 * substAt (t+1) (poly a) := by
  have h : (t+1)^2 = t^2+1 := by
    rw [add_sq,two_mul,ZModModule.add_self,zero_mul,add_zero,one_pow]
  have k : (t+1)^3 = (t^2+1)*(t+1) := by rw [pow_succ,h]
  simp [poly,shift,Fin.sum_univ_succ,at_C,at_X,show ev X = t from rfl,k,h]
  ring

variable {A B : Grid} {c d c' d' : X5} {x y x' y' : X4} {u v u' v' : X5}

theorem transport (s a : R) (e : product A c d x y u v)
    (g : ∀ i j, ev (poly (B i j)) = a^3 * substAt s (poly (A i j)))
    (l : ∀ j, ev (lin (c' j) (d' j)) = a * substAt s (lin (c j) (d j)))
    (h : ∀ i, ev (lin (x' i) (y' i)) = a * substAt s (lin (x i) (y i)))
    (k : ∀ j, ev (lin (u' j) (v' j)) = a * substAt s (lin (u j) (v j))) :
    product B c' d' x' y' u' v' := by
  intro i
  apply RatFunc.algebraMap_injective F
  change ev _ = ev _
  have m := congrArg (substAt s) (e i)
  unfold multiplier at m ⊢
  rw [Finset.sum_mul] at m ⊢
  simp only [map_sum,map_mul,map_pow,g,l,h,k] at m ⊢
  refine Eq.trans ?_ ((congrArg (a^4 * ·) m).trans ?_)
  · rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intros
    ring
  · rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intros
    ring

theorem works_rev (w : Works A c d) : Works (fun i j => rev (A i j)) d c := by
  obtain ⟨x,y,u,v,span,p⟩ := w
  refine ⟨y,x,v,u,?_,fun j => transport _ _ (p j) (fun _ _ => rev_cubic _)
    (fun _ => rev_linear _ _) (fun _ => rev_linear _ _) (fun _ => rev_linear _ _)⟩
  intro z
  obtain ⟨r,a,b,h,k⟩ := span z
  exact ⟨r,k,h,b,a⟩

theorem works_shift (w : Works A c d) :
    Works (fun i j => shift (A i j)) (c+d) d := by
  obtain ⟨x,y,u,v,span,p⟩ := w
  refine ⟨x+y,y,u+v,v,?_,fun j => transport _ _ (p j) (fun _ _ => shift_cubic _)
    (fun _ => shift_linear _ _) (fun _ => shift_linear _ _) (fun _ => shift_linear _ _)⟩
  intro z
  obtain ⟨r,a,b,h,k⟩ := span z
  exact ⟨r,by simp [Projection425.prodL,a,h],
    by simp [Projection425.prodL,Projection425.prodR,a,b,h,k,ZModModule.add_self],
    h,by simp [Projection425.prodR,k,h]⟩

theorem indep_shift (n : Independent c d) : Independent (c+d) d := by
  refine ⟨fun h => n.2.2 ?_,n.2.1,fun h => n.1 (add_eq_right.mp h)⟩
  exact (eq_neg_of_add_eq_zero_left h).trans (ZModModule.neg_eq_self d)

end Substitution425
end
