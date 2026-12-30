import Binary425Exact.Endpoint
import Binary425Exact.PolynomialLine

/-!
# Cubic residuals for a binary formula

The columns of the residual matrix are cubics. At a rank-one left
position they are a fixed square times linear polynomials. This second
bound, combined with injectivity of a visible coordinate on a line,
gives the support conclusion without having to homogenize.
-/

noncomputable section
namespace CubicWords425
open Binary425 BinaryGrowth425 PolynomialLine425 Module Wedge425 ResidualWords425
open Polynomial
open scoped Classical

abbrev Index := Fin 4 × Fin 4 × Fin 2 × Fin 5

variable {J : Type} [Fintype J]
variable {a : J → Left} {b : J → Right} {p : J → Out}

def H (a : J → Left) (b : J → Right) (c : Index) : J → F :=
  columns a b c.1 c.2.1 c.2.2.1 c.2.2.2

def col (a : J → Left) (b : J → Right) (p : J → Out) (c : Index) :=
  residual a b p (bitWord (H a b c))

def family (a : J → Left) (b : J → Right) (p : J → Out) :=
  Submodule.span F (Set.range (col a b p))

def line (a : J → Left) (b : J → Right) (p : J → Out) :=
  space a b ⊓ (output p).ker

def δ (a : J → Left) (b : J → Right) (p : J → Out) := finrank F (family a b p)

theorem in_family (a : J → Left) (b : J → Right) (p : J → Out) (c : Index) :
    col a b p c ∈ family a b p := Submodule.subset_span (Set.mem_range_self c)

theorem inside (form : valid a b p) (len : Fintype.card J = 32) :
    family a b p ≤ (line a b p).restrictScalars F := by
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨i,k,l,j⟩,rfl⟩
  exact residual_mem form (wedge form len i k l j)

theorem one (form : valid a b p) (len : Fintype.card J = 32)
    (dim : finrank R (space a b) = 21) : finrank R (line a b p) = 1 := by
  unfold line
  have := (growth form len).1
  omega

theorem constant (x : F) : ev (C x) = algebraMap F R x := by
  rw [IsScalarTower.algebraMap_apply F F[X] R,Polynomial.algebraMap_eq]

theorem pencil (x y : F) : algebraMap F R x + t * algebraMap F R y ∈ scaled 1 2 := by
  refine (polynomial (by decide : 0 < 2) _).mpr ⟨C x + X * C y,?_,?_⟩
  · apply lt_of_le_of_lt (natDegree_add_le _ _)
    simp only [natDegree_C]
    exact max_lt (by decide) (natDegree_mul_le.trans_lt (by simp))
  · rw [map_add,map_mul,constant,constant,t]

theorem sq_mul {x y : R} (hx : x ∈ scaled 1 2) (hy : y ∈ scaled 1 2) :
    x^2 * y ∈ scaled 1 4 := by
  obtain ⟨f,df,rfl⟩ := (polynomial (by decide : 0 < 2) _).mp hx
  obtain ⟨g,dg,rfl⟩ := (polynomial (by decide : 0 < 2) _).mp hy
  refine (polynomial (by decide : 0 < 4) _).mpr ⟨f^2 * g,?_,by rw [map_mul,map_pow]⟩
  apply natDegree_mul_le.trans_lt
  rw [natDegree_pow]
  omega

theorem binary_output (p : J → Out) (w : J → F) (q : Fin 4 × Fin 5) :
    output p (bitWord w) q = algebraMap F R (∑ j, p j q.1 q.2 * w j) := by
  change (∑ j, algebraMap F R (p j q.1 q.2) * algebraMap F R (w j)) = _
  rw [map_sum]
  simp only [map_mul]

theorem correction_mem (a : J → Left) (b : J → Right) (p : J → Out)
    (w : J → F) (j : J) (D : Submodule F R)
    (h : ∀ i l, leftWord a i j ^ 2 * rightWord b l j ∈ D) :
    correction a b p (bitWord w) j ∈ D := by
  simp only [correction,Finset.sum_apply,binary_output,Pi.smul_apply,Pi.mul_apply,
    Pi.pow_apply,smul_eq_mul,← Algebra.smul_def]
  exact D.sum_mem fun q _ => D.smul_mem _ (h q.1 q.2)

theorem cubic_word (a : J → Left) (b : J → Right) (p : J → Out)
    (w : J → F) (j : J) : residual a b p (bitWord w) j ∈ scaled 1 4 := by
  change β * algebraMap F R (w j) - correction a b p (bitWord w) j ∈ _
  apply Submodule.sub_mem
  · rw [mul_comm,← Algebra.smul_def]
    apply Submodule.smul_mem
    refine (polynomial (by decide : 0 < 4) _).mpr ⟨X^2 + X,?_,by rw [map_add,map_pow,β,t]⟩
    exact (natDegree_add_le _ _).trans_lt (by simp)
  · exact correction_mem _ _ _ _ _ _ fun _ _ => sq_mul (pencil _ _) (pencil _ _)

omit [Fintype J] in
theorem H_zero (a : J → Left) (b : J → Right) (j : J) (nj : ¬ full a j) (c : Index) :
    H a b c j = 0 := by
  suffices minor a c.1 c.2.1 j = 0 by
    rw [H,columns,Pi.mul_apply,this,zero_mul]
  generalize c.1 = i
  generalize c.2.1 = k
  change A a 0 i j * A a 1 k j - A a 0 k j * A a 1 i j = 0
  unfold full Projection425.full at nj
  push Not at nj
  by_cases x : Projection425.cols a 0 j = 0
  · rw [show A a 0 i j = 0 from congrFun x i,show A a 0 k j = 0 from congrFun x k]
    simp
  by_cases y : Projection425.cols a 1 j = 0
  · rw [show A a 1 i j = 0 from congrFun y i,show A a 1 k j = 0 from congrFun y k]
    simp
  have eq (r) : A a 1 r j = A a 0 r j :=
    add_left_cancel ((show A a 0 r j + A a 1 r j = 0 from congrFun (nj x y) r).trans
      (ZModModule.add_self _).symm)
  rw [eq i,eq k,mul_comm,sub_self]

private theorem extend (a : J → Left) (b : J → Right) (p : J → Out) (j : J)
    (D : Submodule F R) (h : ∀ c, col a b p c j ∈ D) :
    ∀ v ∈ family a b p, v j ∈ D := by
  suffices family a b p ≤ D.comap (LinearMap.proj j) from fun _ hv => this hv
  apply Submodule.span_le.mpr
  rintro _ ⟨c,rfl⟩
  exact h c

theorem cubic (a : J → Left) (b : J → Right) (p : J → Out) :
    ∀ v ∈ family a b p, ∀ j, v j ∈ scaled 1 4 :=
  fun _ h j => extend _ _ _ j _ (fun _ => cubic_word _ _ _ _ _) _ h

theorem narrow (a : J → Left) (b : J → Right) (p : J → Out) (j : J)
    (nj : ¬ full a j) : ∃ d : R, ∀ v ∈ family a b p, v j ∈ scaled d 2 := by
  obtain ⟨d,_,hd⟩ := Endpoint425.scale a j nj
  refine ⟨d^2,extend _ _ _ j _ (fun c => ?_)⟩
  change β * algebraMap F R (H a b c j) - correction a b p (bitWord (H a b c)) j ∈ _
  rw [H_zero _ _ _ nj,map_zero,mul_zero,zero_sub]
  apply Submodule.neg_mem
  apply correction_mem
  intro i l
  by_cases h : leftWord a i j = 0
  · rw [h,zero_pow (by decide : 2 ≠ 0),zero_mul]
    exact Submodule.zero_mem _
  have e : leftWord a i j = d := mul_right_cancel₀ h ((sq _).symm.trans (hd i))
  obtain ⟨r,dr,er⟩ := (polynomial (by decide : 0 < 2) (rightWord b l j)).mp (pencil _ _)
  exact (representation _ (by decide : 0 < 2) _).mpr ⟨r,dr,by rw [e,er]⟩

theorem range_of_delta (form : valid a b p) (len : Fintype.card J = 32)
    (many : 11 ≤ Projection425.size (full a)) (dim : finrank R (space a b) = 21) :
    1 ≤ δ a b p ∧ δ a b p ≤ 4 := by
  obtain ⟨i,k,l,j,nz⟩ := Endpoint425.nonzero form len many dim.le
  let c : Index := (i,k,l,j)
  have nc : col a b p c ≠ 0 := nz
  have m := in_family a b p c
  obtain ⟨s,h⟩ := Function.ne_iff.mp nc
  constructor
  · have : FiniteDimensional F (family a b p) :=
      Module.Finite.span_of_finite _ (Set.finite_range _)
    apply finrank_pos_iff.mpr
    exact ⟨⟨_,m⟩,0,fun e => nc (congrArg Subtype.val e)⟩
  · exact estimate (one form len dim) (inside form len) (j:=s)
      ⟨_,inside form len m,h⟩ 1 4 (fun _ hw => cubic _ _ _ _ hw s)

/-- With three independent binary residuals the entire kernel line
vanishes outside the full left positions. -/
theorem vanish (form : valid a b p) (len : Fintype.card J = 32)
    (dim : finrank R (space a b) = 21) (many : 3 ≤ δ a b p) :
    line a b p ≤ LastDimension425.supported (full a) := by
  intro v hv j nj
  obtain ⟨d,h⟩ := narrow a b p j nj
  by_contra nz
  exact Nat.not_le_of_gt many (estimate (one form len dim) (inside form len)
    (j:=j) ⟨v,hv,nz⟩ d 2 h)

theorem separate (x y : F) (e : algebraMap F R x + t * algebraMap F R y = 0) :
    x = 0 ∧ y = 0 := by
  by_contra! n
  apply two_bits (t:=t) (x:=x) (y:=y) (fun h => t_valid (by simp [h]))
    (fun h => t_valid (by simp [h,double])) _ e
  by_cases h : x = 0
  · exact Or.inr (n h)
  · exact Or.inl h

omit [Fintype J] in
theorem split {g : J → R} (deg : ∀ j, g j ∈ scaled 1 2) :
    ∃ x y : J → F, g = bitWord x + t • bitWord y := by
  have h (j : J) : ∃ x y : F, g j = algebraMap F R x + t * algebraMap F R y := by
    obtain ⟨f,d,ef⟩ := (polynomial (by decide : 0 < 2) _).mp (deg j)
    refine ⟨f.coeff 0,f.coeff 1,?_⟩
    rw [← ef]
    conv_lhs => rw [eq_X_add_C_of_natDegree_le_one (p:=f) (by omega)]
    rw [map_add,map_mul,constant,constant,t,mul_comm,add_comm]
  choose x y e using h
  exact ⟨x,y,funext e⟩

/-- At dimension 21 and binary residual rank at least three, the
generator can be taken linear with both coefficient words in the
first product and supported on the rank-two positions. -/
theorem generator (form : valid a b p) (len : Fintype.card J = 32)
    (dim : finrank R (space a b) = 21) (many : 3 ≤ δ a b p) :
    ∃ x y : J → F, let g := bitWord x + t • bitWord y
      g ≠ 0 ∧ g ∈ line a b p ∧
      (∀ c, ∃ f : F[X], ev f • g = col a b p c) ∧
      (∀ j, ¬ full a j → x j = 0 ∧ y j = 0) ∧
      bitWord x ∈ FirstProduct425.products (leftWord a) (rightWord b) ∧
      bitWord y ∈ FirstProduct425.products (leftWord a) (rightWord b) := by
  obtain ⟨g,m,nz,deg,fac⟩ := linear (one form len dim) (inside form len) many (cubic a b p)
  obtain ⟨x,y,rfl⟩ := split deg
  refine ⟨x,y,nz,m,fun c => fac _ (in_family _ _ _ c),
    fun j hj => separate _ _ (vanish form len dim many m j hj),?_⟩
  have h := LinearMap.mem_ker.mp m.2
  rw [map_add,map_smul] at h
  have both (q) : output p (bitWord x) q = 0 ∧ output p (bitWord y) q = 0 := by
    have e := congrFun h q
    rw [Pi.add_apply,Pi.smul_apply,smul_eq_mul,binary_output,binary_output] at e
    obtain ⟨u,v⟩ := separate _ _ e
    rw [binary_output,binary_output,u,v,map_zero]
    exact ⟨rfl,rfl⟩
  rw [(kernel form len).1]
  exact ⟨LinearMap.mem_ker.mpr (funext fun q => (both q).1),
    LinearMap.mem_ker.mpr (funext fun q => (both q).2)⟩

end CubicWords425
end
