import Binary425Exact.Wedge

/-!
# The lower endpoint of second growth

If the residual vanishes on all alternating columns, the second product
contains every word supported on positions of left rank two. Off those
positions, squaring the left pencil just rescales each coordinate. This
bounds the number of rank-two positions. In particular the endpoint 20
requires at most eight such positions. The single finite condition
Projection425.NoEight rules it out.
-/

noncomputable section
namespace Endpoint425
open Binary425 BinaryGrowth425 Module WordGrowth425 Wedge425 ResidualWords425
open LastDimension425
open scoped Classical

variable {J : Type} [Fintype J]
variable {a : J → Left} {b : J → Right} {p : J → Out}

omit [Fintype J] in
theorem scale (a : J → Left) (j : J) (n : ¬ Wedge425.full a j) :
    ∃ d : R, d ≠ 0 ∧ ∀ i, leftWord a i j ^ 2 = d * leftWord a i j := by
  have e (i : Fin 4) : leftWord a i j =
      algebraMap F R (A a 0 i j) + t * algebraMap F R (A a 1 i j) := rfl
  unfold Wedge425.full Projection425.full at n
  push Not at n
  by_cases x : Projection425.cols a 0 j = 0
  · refine ⟨t,fun h => t_valid (by simp [h]),fun i => ?_⟩
    have h : A a 0 i j = 0 := congrFun x i
    rw [e,h,map_zero,zero_add,mul_pow,bit_sq,sq t,mul_assoc]
  by_cases y : Projection425.cols a 1 j = 0
  · refine ⟨1,one_ne_zero,fun i => ?_⟩
    have h : A a 1 i j = 0 := congrFun y i
    rw [e,h,map_zero,mul_zero,add_zero,bit_sq,one_mul]
  refine ⟨1+t,fun h => t_valid (by rw [sq,add_comm (t*t) t,← one_add_mul,h,zero_mul]),fun i => ?_⟩
  have z : A a 0 i j + A a 1 i j = 0 := congrFun (n x y) i
  have h : A a 1 i j = A a 0 i j := add_left_cancel (z.trans (ZModModule.add_self _).symm)
  rw [e,h,← one_add_mul,mul_pow,bit_sq,sq (1+t),mul_assoc]

theorem count (form : valid a b p) (len : Fintype.card J = 32)
    (allWords : supported (Wedge425.full a) ≤ space a b) :
    Projection425.size (Wedge425.full a) + 32 ≤ 2 * finrank R (space a b) := by
  let I := Wedge425.full a
  let D := FirstProduct425.products (leftWord a) (rightWord b)
  let T := space a b
  have aux (j : J) : ∃ d : R, ¬ I j → d ≠ 0 ∧ ∀ i, leftWord a i j ^ 2 = d * leftWord a i j := by
    by_cases hj : I j
    · exact ⟨1,fun h => False.elim (h hj)⟩
    · obtain ⟨d,h⟩ := scale a j hj
      exact ⟨d,fun _ => h⟩
  choose v hv using aux
  have inc : D.map (diagonal v) ≤ T := by
    apply Submodule.map_le_iff_le_comap.mpr
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨i,l⟩,rfl⟩
    apply Submodule.mem_comap.mpr
    let w := leftWord a i ^ 2 * rightWord b l
    have h : diagonal v (leftWord a i * rightWord b l) - w ∈ supported I := by
      intro j hj
      change v j * (leftWord a i j * rightWord b l j) - leftWord a i j ^ 2 * rightWord b l j = 0
      rw [(hv j hj).2 i,mul_assoc,sub_self]
    have m : w ∈ T := square_mem _ _ _ _
    simpa only [sub_add_cancel] using T.add_mem (allWords h) m
  have k := LastDimension425.restrict (I:=I) v (fun j hj => (hv j hj).1) allWords inc
  obtain ⟨eq,dim⟩ := kernel form len
  change D = _ at eq
  change finrank R D = 12 at dim
  rw [dim,inf_comm,eq] at k
  have h := (growth form len).1
  change Fintype.card {j // I j} + 32 ≤ _
  omega

theorem twenty (form : valid a b p) (len : Fintype.card J = 32)
    (small : finrank R (space a b) = 20) :
    Projection425.size (Wedge425.full a) ≤ 8 := by
  have allWords := support form len (fun i k l j => zero_of_twenty form len small _
    (wedge form len i k l j))
  have := count form len allWords
  omega

theorem nine (eight : Projection425.NoEight) (form : valid a b p) (len : Fintype.card J = 32) :
    9 ≤ Projection425.size (Wedge425.full a) := by
  let x := Projection425.cols a 0
  let y := Projection425.cols a 1
  let u := Projection425.rows b 1
  let v := Projection425.rows b 0
  have lo : 13 ≤ finrank Projection425.F (Projection425.joint x y u v) := by
    by_contra! lt
    obtain ⟨f,h⟩ := Projection425.extract x y u v (Projection425.realize a b p form)
      (n:=8) (by omega)
    exact eight _ _ _ _ h
  have hi := Projection425.joint_le_total x y u v
  have h : Projection425.total x y u v ≤ 4 + Projection425.size (Wedge425.full a) :=
    (Projection425.matrix_multiplication a b p form len).1
  omega

theorem lower (eight : Projection425.NoEight) (form : valid a b p) (len : Fintype.card J = 32) :
    21 ≤ finrank R (space a b) := by
  have := (growth form len).1
  by_contra! lt
  exact Nat.not_le_of_gt (nine eight form len) (twenty form len (by omega))

/-- At dimension at most 21, eleven rank-two positions force a nonzero alternating residual. -/
theorem nonzero (form : valid a b p) (len : Fintype.card J = 32)
    (many : 11 ≤ Projection425.size (Wedge425.full a))
    (small : finrank R (space a b) ≤ 21) :
    ∃ i k l j, residual a b p (bitWord (columns a b i k l j)) ≠ 0 := by
  by_contra! h
  have := count form len (support form len h)
  omega

end Endpoint425
end
