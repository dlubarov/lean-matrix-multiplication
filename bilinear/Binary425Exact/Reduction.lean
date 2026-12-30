import Binary425Exact.Separation

/-!
# Reduction of rank 33 to the scaled case and three finite exclusions

The alternating columns and the eight multiples of the generator
coefficients span all words supported on the full positions. The
dimension count then contradicts the lower bound of eleven such
positions at second dimension 21. The remaining alternative is a scaled
copy on the list enlarged by all nonzero lifts.
-/

set_option autoImplicit false
noncomputable section
namespace Reduction425
open Binary425 BinaryGrowth425 Labels425 Moments425 Separation425 ResidualWords425
open Module Finset
open scoped Classical

variable {J : Type} [Fintype J] {a : J → Left} {b : J → Right} {p : J → Out}
variable {g h : J → F}

def fullSet (a : J → Left) := univ.filter (Wedge425.full a)

def word (a : J → Left) (b : J → Right) (g h : J → F) (c : Index) (j : J) : R :=
  ev (pencil a b g h j c)

omit [Fintype J] in
theorem alternating (a : J → Left) (b : J → Right) (g h : J → F) (c : CrossRows425.Index) :
    word a b g h (.inl c) = bitWord (CubicWords425.H a b c) := by
  funext j
  rw [word,pencil,CubicWords425.constant]
  rfl

omit [Fintype J] in
theorem extra (a : J → Left) (b : J → Right) (g h : J → F) (i : Fin 4) (k : Bool) :
    word a b g h (.inr (k,i)) = leftWord a i * bitWord (if k then h else g) := by
  funext j
  rw [word,pencil,lin,map_mul,map_add,map_mul,CubicWords425.constant,CubicWords425.constant,
    CubicWords425.constant]
  cases k <;> rfl

theorem mem (form : valid a b p) (len : Fintype.card J = 32)
    (supp : ∀ j, ¬ Wedge425.full a j → g j = 0 ∧ h j = 0)
    (mg : bitWord g ∈ FirstProduct425.products (leftWord a) (rightWord b))
    (mh : bitWord h ∈ FirstProduct425.products (leftWord a) (rightWord b))
    (c : Index) : word a b g h c ∈
      (LastDimension425.supported (Wedge425.full a) ⊓ space a b : Submodule R (J → R)) := by
  rcases c with c|⟨k,i⟩
  · rw [alternating]
    refine ⟨?_,Wedge425.wedge form len c.1 c.2.1 c.2.2.1 c.2.2.2⟩
    intro j hj
    simp [bitWord,CubicWords425.H_zero _ _ j hj]
  · rw [extra]
    constructor
    · intro j hj
      obtain ⟨z,f⟩ := supp j hj
      cases k <;> simp [bitWord,z,f]
    · exact Directions425.act_mem _ _ i (by cases k; exact mg; exact mh)

theorem fill (form : valid a b p) (len : Fintype.card J = 32) (clean : Minimal425.Clean a b)
    (dim : finrank R (space a b) = 21) (rank : 3 ≤ CubicWords425.δ a b p)
    (unique : EqualRows425.NoPair a b) :
    LastDimension425.supported (Wedge425.full a) ≤ space a b := by
  obtain ⟨g,h,_,_,f,supp,mg,mh⟩ := CubicWords425.generator form len dim rank
  choose q eq using f
  have data := calculation q eq
  let U := fullSet a
  have ok : Good a b U := good form len clean unique (fun _ hj => (mem_filter.mp hj).2)
  have span := LastDimension425.specialize (M a b g h U) (inj data ok)
  intro v hv
  obtain ⟨z,hz⟩ := span (fun j => v j.val)
  have eqv : ∑ c, z c • word a b g h c = v := by
    funext j
    rw [Finset.sum_apply]
    by_cases hj : Wedge425.full a j
    · have ju : j ∈ U := mem_filter.mpr ⟨mem_univ _,hj⟩
      have H := congrFun hz ⟨j,ju⟩
      change ∑ c, word a b g h c j * z c = v j at H
      refine Eq.trans ?_ H
      apply sum_congr rfl
      intro c _
      exact mul_comm _ _
    · rw [show v j = 0 from hv j hj]
      apply sum_eq_zero
      intro c _
      rw [Pi.smul_apply,show word a b g h c j = 0 from
        (mem form len supp mg mh c).1 j hj,smul_zero]
  rw [← eqv]
  exact Submodule.sum_mem _ fun c _ => Submodule.smul_mem _ _ (mem form len supp mg mh c).2

variable (eight : Projection425.NoEight) (seven : Projection425.NoSmallThirteen)
    (six : Projection425.NoDirectFourteen)
include eight seven six

theorem scaled (form : valid a b p) (len : Fintype.card J = 32) (clean : Minimal425.Clean a b) :
    Lifts425.Large a b := by
  by_contra small
  obtain ⟨dim,rank,pair⟩ := Small425.reduction eight seven six form len clean small
  have high := Endpoint425.count form len (fill form len clean dim rank pair)
  have low : 11 ≤ Projection425.size (Wedge425.full a) :=
    (Projection425.eleven eight seven six a b p form len).2.1
  omega

/-- The last algebraic case is a scaled copy on the enlarged list.
The three projection exclusions are separate hypotheses. -/
def NoScaled : Prop :=
  ¬ ∃ (a : Fin 32 → Left) (b : Fin 32 → Right) (p : Fin 32 → Out),
    valid a b p ∧ Minimal425.Clean a b ∧ Lifts425.Large a b

theorem rank_eq_33_iff :
    Binary425Exact.rank F = 33 ↔ NoScaled := by
  rw [Minimal425.rank_eq_33_iff_no_clean]
  constructor
  · rintro no ⟨a,b,p,f,clean,_⟩
    exact no ⟨a,b,p,f,clean⟩
  · rintro no ⟨a,b,p,f,clean⟩
    exact no ⟨a,b,p,f,clean,scaled eight seven six f (Fintype.card_fin _) clean⟩

theorem exact_ranks (exclude : NoScaled) :
    Binary425Exact.rank F = 33 ∧ Binary425Exact.rank ℤ = 33 := by
  have binary := (rank_eq_33_iff eight seven six).mpr exclude
  exact ⟨binary,Binary425Exact.integer_of_binary binary⟩

end Reduction425
end
