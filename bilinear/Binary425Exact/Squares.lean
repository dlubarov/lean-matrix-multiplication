import Binary425Exact.Lifts

/-!
# Squaring the colon condition on all lifts

Every element of F₂(t) has a unique expression u² + t v². The output
map and the extension to all lifts have binary coefficients and commute
with squaring. This lets us descend separately along the two components
even though the rational function field is imperfect.
-/

set_option autoImplicit false
noncomputable section
namespace Squares425
open Binary425 BinaryGrowth425 Lifts425 FirstProduct425 ResidualWords425
open Polynomial Finset
open scoped Classical

theorem polynomial (f : F[X]) : ∃ u v : R, ev f = u^2 + t * v^2 := by
  induction f using Polynomial.induction_on with
  | C a => exact ⟨algebraMap F R a,0,by rw [bit_sq,CubicWords425.constant]; simp⟩
  | add a b ha hb =>
    obtain ⟨u,v,hu⟩ := ha
    obtain ⟨x,y,hx⟩ := hb
    exact ⟨u+x,v+y,by rw [map_add,hu,hx,CharTwo.add_sq,CharTwo.add_sq]; ring⟩
  | monomial n a h =>
    obtain ⟨u,v,e⟩ := h
    refine ⟨t*v,u,?_⟩
    rw [pow_succ,← mul_assoc,map_mul,e,t]
    ring

theorem decompose (x : R) : ∃ u v : R, x = u^2 + t * v^2 := by
  obtain ⟨u,v,e⟩ := polynomial (x.num*x.denom)
  refine ⟨u/ev x.denom,v/ev x.denom,?_⟩
  rw [div_pow,div_pow,← mul_div_assoc,← add_div,← e,map_mul,
    eq_div_iff (pow_ne_zero _ (nz x)),sq,← mul_assoc,den]

theorem unique {u v x y : R} (e : u^2 + t * v^2 = x^2 + t * y^2) : u = x ∧ v = y := by
  have f := congrArg diff e
  simp only [diff_add,diff_square,diff_tmul,mul_zero,add_zero,zero_add] at f
  have inj : Function.Injective (frobenius R 2) := (frobenius R 2).injective
  rw [f] at e
  exact ⟨inj (add_right_cancel e),inj f⟩

variable {J : Type} [Fintype J] {a : J → Left} {b : J → Right} {p : J → Out}

theorem output_sq (p : J → Out) (u : J → R) : output p (u^2) = output p u ^ 2 := by
  ext q
  simp only [output,LinearMap.coe_mk,AddHom.coe_mk,Pi.pow_apply,
    sum_pow_char,mul_pow,bit_sq]

theorem extend_sq (a : J → Left) (b : J → Right) (u : J → R) :
    extend a b (u^2) = extend a b u ^ 2 := by
  funext j
  cases j with
  | inl j => rfl
  | inr z =>
    simp only [extend,LinearMap.coe_mk,AddHom.coe_mk,Sum.elim_inr,
      Pi.pow_apply,sum_pow_char,mul_pow,bit_sq]

def D (a : J → Left) (b : J → Right) :=
  products (leftWord (left a b)) (rightWord (right a b))

theorem descend (form : valid a b p) (len : Fintype.card J = 32)
    (u v : ListOf a b → R) (m : u^2 + t • v^2 ∈ D a b) : u ∈ D a b ∧ v ∈ D a b := by
  unfold D at *
  rw [← graph,(kernel form len).1] at *
  obtain ⟨z,hz,e⟩ := m
  have z' : z = (fun j => u (.inl j))^2 + t • (fun j => v (.inl j))^2 :=
    funext fun j => congrFun e (.inl j)
  let x := fun j => u (.inl j)
  let y := fun j => v (.inl j)
  have f : output p (x^2 + t • y^2) = 0 := z' ▸ LinearMap.mem_ker.mp hz
  rw [map_add,map_smul,output_sq,output_sq] at f
  have k (q) : output p x q = 0 ∧ output p y q = 0 := by
    apply unique
    rw [show (0:R)^2 + t * 0^2 = 0 by simp]
    exact congrFun f q
  rw [z',map_add,map_smul,extend_sq,extend_sq] at e
  have h (j) : extend a b x j = u j ∧ extend a b y j = v j := unique (congrFun e j)
  exact ⟨⟨x,LinearMap.mem_ker.mpr (funext fun q => (k q).1),funext fun j => (h j).1⟩,
    ⟨y,LinearMap.mem_ker.mpr (funext fun q => (k q).2),funext fun j => (h j).2⟩⟩

theorem coefficients {I : Type} {C : Fin 5 → I → R} {u : I → R}
    (m : u ∈ words ⊥ C) : ∃ l : Fin 5 → R, ∑ j, l j • C j = u := by
  simp [words] at m
  exact (Submodule.mem_span_range_iff_exists_fun R).mp m

theorem squared_span {I : Type} {C : Fin 5 → I → R} {u v : I → R}
    (hu : u ∈ words ⊥ C) (hv : v ∈ words ⊥ C) :
    ∃ l : Fin 5 → R, ∑ j, l j • (C j)^2 = u^2 + t • v^2 := by
  obtain ⟨a,rfl⟩ := coefficients hu
  obtain ⟨b,rfl⟩ := coefficients hv
  refine ⟨fun j => (a j)^2 + t * (b j)^2,?_⟩
  funext i
  simp only [Finset.sum_apply,Pi.pow_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
    sum_pow_char,mul_pow,add_mul,mul_sum,sum_add_distrib,mul_assoc]

theorem multiplier (form : valid a b p) (len : Fintype.card J = 32) (big : Large a b) :
    let X := leftWord (left a b)
    let C := rightWord (right a b)
    ∃ (u : ListOf a b → R) (l : Fin 5 → R) (G : Fin 4 → Fin 5 → R),
      u ≠ 0 ∧ (∑ j, l j • C j ^ 2) = u ∧ ∀ i, ∑ j, G i j • C j = u * X i := by
  let X := leftWord (left a b)
  let C := rightWord (right a b)
  obtain ⟨⟨u,nz,m⟩,colon⟩ := big
  choose G hG using fun i => coefficients (m i)
  choose x y e using fun j => decompose (u j)
  have eq : u = x^2 + t • y^2 := funext e
  have h (i) : (X i * x)^2 + t • (X i * y)^2 ∈ Directions425.act X (words ⊥ C) := by
    have mem := Directions425.act_mem X (words ⊥ C) i (m i)
    rw [show X i * (u * X i) = (X i * x)^2 + t • (X i * y)^2 by
      rw [eq,mul_pow,mul_pow,← mul_smul_comm,← mul_add]; ring] at mem
    exact mem
  have pair (i) : X i * x ∈ D a b ∧ X i * y ∈ D a b := by
    have mem := h i
    rw [← WordGrowth425.product_eq] at mem
    exact descend form len _ _ mem
  have act (i) : X i * x ∈ Directions425.act X (words ⊥ C) ∧
      X i * y ∈ Directions425.act X (words ⊥ C) := by
    rw [← WordGrowth425.product_eq]
    exact pair i
  obtain ⟨l,hl⟩ := squared_span (colon x (fun i => (act i).1)) (colon y (fun i => (act i).2))
  exact ⟨u,l,G,nz,hl.trans eq.symm,hG⟩

end Squares425
end
