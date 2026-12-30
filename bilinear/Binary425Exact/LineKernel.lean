import Binary425Exact.LineReduction

/-!
# The vertical line in the final pattern

The missing edge already uses the one extra position in the budget.
Neither of the two missing vertex points may be recovered. In each
of the corresponding blocks, the two surviving recovery plans have
different nonzero directions with first bit one. Their difference
generates the vertical line. The third block vanishes on that line
because a pure product is required.
-/

set_option autoImplicit false
noncomputable section
namespace LineKernel425
open Module Projection425 ColumnProjection425 FifthColumn425 FifthBudget425
open Forty425 FortyCode425 FortyGrid425 FortyTypes425 FortySection425
open FortyReduction425 FortyCount425 LinePlans425 LineRecover425 LineReduction425

variable {n : ℕ} {W : Space} {b : Fin n → Z × D} {f : Fin n → Index}

theorem absent (eight : NoEight) (seven : NoSmallThirteen) (six : NoDirectFourteen)
    (w : Witness 1 0x3f00 n W b f) (e : chosen f = keep) {i : Index}
    (m : i = 0 ∨ i = 14) : ¬paid W i := by
  intro y
  let T := insert i (insert 17 keep)
  have extra : T.card = 33 ∧ T ⊆ allowed := by
    dsimp [T]
    rcases m with rfl|rfl <;> decide +kernel
  have h := LineBudget425.extra eight seven six w T extra.2 (by
    intro j t
    simp only [T,Finset.mem_insert] at t
    rcases t with rfl|rfl|a
    · exact y
    · exact .inl rfl
    rw [← e] at a
    exact selected_paid (covers w) a)
  have sz := amount
  rw [extra.1] at h
  rw [← e,card w.distinct] at sz
  omega

theorem two_plans (c : Covers keep W) {i : Index} (m : i = 0 ∨ i = 14) :
    Over W i 25 ∧ Over W i 33 := by
  rcases m with rfl|rfl
  · exact ⟨add_three c (s:=5) (b:=24) (by decide) (by decide) (by decide)
        (by unfold works; decide +kernel),
      add_three c (s:=7) (b:=32) (by decide) (by decide) (by decide)
        (by unfold works; decide +kernel)⟩
  exact ⟨add_three c (s:=27) (b:=5) (by decide) (by decide) (by decide)
      (by unfold works; decide +kernel),
    add_three c (s:=36) (b:=7) (by decide) (by decide) (by decide)
      (by unfold works; decide +kernel)⟩

theorem pattern (c : Covers keep W) (k : finrank F (vertical W) = 1)
    {i : Index} (m : i = 0 ∨ i = 14) (h : ¬paid W i) :
    ∀ u ∈ vertical W, u ≠ 0 → valAt u (axisOf i) 0 = 0 ∧ valAt u (axisOf i) 2 = 1 := by
  have n : kind i ≠ 3 := by rcases m with rfl|rfl <;> decide
  obtain ⟨⟨x,u,p,a⟩,⟨y,v,t,b⟩⟩ := two_plans c m
  have eq₁ := a.resolve_left fun z => h (zero_axis n u p z)
  have eq₂ := b.resolve_left fun z => h (zero_axis n v t z)
  have w : x+y ∈ vertical W :=
    ⟨W.add_mem u v,LinearMap.mem_ker.mpr (by rw [map_add,p,t,ZModModule.add_self])⟩
  have pat : valAt (x+y) (axisOf i) 0 = 0 ∧ valAt (x+y) (axisOf i) 2 = 1 := by
    rw [val_add,eq₁,eq₂]
    rcases m with rfl|rfl <;> decide +kernel
  have ne : x+y ≠ 0 := by
    intro t
    have f := pat.2
    rw [t] at f
    simp [valAt] at f
  intro d a nd
  have aux (t) (s : t ∈ vertical W) : defects4 takeFour t = 0 := LinearMap.mem_ker.mp s.2
  rcases two k a.1 w.1 W.zero_mem ((aux _ a).trans (aux _ w).symm)
      ((aux _ a).trans (map_zero _).symm) with r|r|r
  · rwa [r]
  · exact (nd r).elim
  exact (ne r).elim

structure Shape (W : Space) : Prop where
  first : ∀ u ∈ vertical W, p u = 0
  second : ∀ u ∈ vertical W, q u 0 4 = 0
  third : ∀ u ∈ vertical W, r u 0 4 = 0

theorem shape (eight : NoEight) (seven : NoSmallThirteen) (six : NoDirectFourteen)
    (w : Witness 1 0x3f00 n W b f) (e : chosen f = keep) : Shape W := by
  have c : Covers keep W := e ▸ covers w
  have y : ∀ d ∈ vertical W, d ≠ 0 → q d 0 4 = 0 ∧ q d 2 4 = 1 :=
    pattern c w.vert (i:=0) (.inl rfl) (absent eight seven six w e (.inl rfl))
  have z : ∀ d ∈ vertical W, d ≠ 0 → r d 0 4 = 0 ∧ r d 2 4 = 1 :=
    pattern c w.vert (i:=14) (.inr rfl) (absent eight seven six w e (.inr rfl))
  have bot (a : FifthBudget425.Map) (u : ∀ d ∈ vertical W, d ≠ 0 → a d 2 4 = 1) :
      null (vertical W) a = ⊥ := by
    apply eq_bot_iff.mpr
    intro d m
    rw [Submodule.mem_bot]
    by_contra t
    have v := u d m.1 t
    rw [LinearMap.mem_ker.mp m.2] at v
    exact zero_ne_one v
  have h := pure_sum W
  rw [bot q (fun d s m => (y d s m).2),bot r (fun d s m => (z d s m).2),finrank_bot] at h
  have sz := w.size
  have len := amount
  rw [← e,card w.distinct] at len
  have eq : null (vertical W) p = vertical W :=
    Submodule.eq_of_le_of_finrank_le inf_le_left (by rw [w.vert]; omega)
  refine ⟨fun d m => LinearMap.mem_ker.mp ((show d ∈ null (vertical W) p by rwa [eq]).2),
    fun d m => ?_,fun d m => ?_⟩
  · by_cases k : d = 0
    · rw [k,map_zero]; rfl
    exact (y d m k).1
  by_cases k : d = 0
  · rw [k,map_zero]; rfl
  exact (z d m k).1

end LineKernel425
end
