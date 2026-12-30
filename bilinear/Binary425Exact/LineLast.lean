import Binary425Exact.LineEquation

/-!
# Exclusion of the final fifth-column pattern

Only seven of these 31 points have a nonzero first row in x.
The five scalar equations determine the last output entry there by
linear interpolation from the first four. The same prediction holds
on pure products, contrary to spanning all outputs with zero defect.
-/

set_option autoImplicit false
noncomputable section
namespace LineLast425
open Module Projection425 ColumnProjection425 FifthColumn425 Forty425 FortyPerm425
open FortyReduction425 FortyCount425 LineReduction425 LineKernel425 LineEquation425

theorem cell_apply (r : Fin 4) (c : Fin 5) (A : Z) : cell r c A = A r c := rfl

def predict (u v w s : F) : Z →ₗ[F] F :=
  (u+v+w) • cell 0 0 + (u+v+w+s) • cell 0 1 + (v+w) • cell 0 2 + (u+w) • cell 0 3

def law (t : Index → F) : Z →ₗ[F] F := cell 0 4 - predict (t 18) (t 27) (t 36) (t 1)

theorem seven : ∀ i : Index, i ∈ keep → x i 0 ≠ 0 →
    i = 1 ∨ i = 3 ∨ i = 5 ∨ i = 7 ∨ i = 18 ∨ i = 27 ∨ i = 36 := by decide +kernel

theorem interpolate (t : Index → F) (h : Equations t) (i : Index)
    (m : i ∈ keep) (a : x i 0 ≠ 0) : predict (t 18) (t 27) (t 36) (t 1)
      (ProductSpan425.product (rep i)).1 = t i := by
  have identities : ∀ (u v w s : F),
      let g := fun i => predict u v w s (ProductSpan425.product (rep i)).1
      g 1 = s ∧ g 3 = s + v + w ∧ g 5 = s + u + w ∧ g 7 = s + u + v ∧
        g 18 = u ∧ g 27 = v ∧ g 36 = w := by decide +kernel
  have sums : ∀ (a b u v w s x y z : F), a+u+s=0 → a+v+z=0 → a+w+y=0 →
      b+v+s=0 → b+w+x=0 → s+v+w=x ∧ s+u+w=y ∧ s+u+v=z := by decide +kernel
  obtain ⟨q,r,s,d,e⟩ := h
  obtain ⟨p₁,p₂,p₃⟩ := sums _ _ _ _ _ _ _ _ _ q r s d e
  obtain ⟨k₁,k₃,k₅,k₇,l₁,l₂,l₃⟩ := identities (t 18) (t 27) (t 36) (t 1)
  rcases seven i m a with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact k₁
  · exact k₃.trans p₁
  · exact k₅.trans p₂
  · exact k₇.trans p₃
  · exact l₁
  · exact l₂
  exact l₃

theorem first_four {A B : Z} (e : project takeFour A = project takeFour B)
    (u v w s : F) : predict u v w s A = predict u v w s B := by
  have eq (j : Fin 4) : cell 0 j.castSucc A = cell 0 j.castSucc B := by
    change A 0 j.castSucc = B 0 j.castSucc
    rw [← project_apply A,← project_apply B,e]
  simp only [predict,LinearMap.add_apply,LinearMap.smul_apply,show cell 0 0 A = _ from eq 0,
    show cell 0 1 A = _ from eq 1,show cell 0 2 A = _ from eq 2,show cell 0 3 A = _ from eq 3]
  rfl

variable {n : ℕ} {W : Space} {b : Fin n → Z × D} {f : Fin n → Index}

theorem holds (w : Witness 1 0x3f00 n W b f) (e : chosen f = keep)
    {t : Index → F} (l : Rule W t) (j : Fin n) : law t (b j).1 = 0 := by
  rw [law,LinearMap.sub_apply,sub_eq_zero]
  have m : f j ∈ keep := e ▸ selected.mpr (Set.mem_range_self j)
  by_cases h : x (f j) 0 = 0
  · obtain ⟨u,v,z⟩ := FortyTypes425.left (w.terms j) (w.projected j)
    rw [z]
    simp [predict,cell_apply,blocks,outer,h]
  have H : project takeFour (b j).1 =
      project takeFour (ProductSpan425.product (rep (f j))).1 :=
    congrArg Prod.fst ((w.projected j).symm.trans (point_eq _))
  rw [first_four H,interpolate _ (equations w e l) _ m h]
  exact (behavior w e l j).2 h

theorem pure (h : Shape W) (t : Index → F) {a : Z × D} (m : a ∈ lifts (vertical W)) :
    law t a.1 = 0 := by
  have z := outside m
  obtain ⟨k,x,y,u,v,rfl⟩ := m
  have a : (blocks x y u v).1 0 4 = 0 := by
    have c : ∀ x y u v : F, x*u = 0 → y*v = 0 → (x+y)*(u+v) = 0 → x*v = 0 := by decide
    exact c _ _ _ _ (congrArg (fun M : Z => M 0 4) (h.first _ k))
      (h.second _ k) (h.third _ k)
  have b : project takeFour (blocks x y u v).1 = project takeFour 0 := by
    ext i j
    rw [project_apply,map_zero]
    exact (z i j.castSucc (Fin.castSucc_ne_last j)).2.2.2
  rw [law,LinearMap.sub_apply,first_four b,map_zero,sub_zero]
  exact a

theorem all_rows (w : Witness 1 0x3f00 n W b f) (L : Z →ₗ[F] F)
    (a : ∀ j, L (b j).1 = 0) (p : ∀ x ∈ lifts (vertical W), L x.1 = 0)
    (M : Z) : L M = 0 := by
  let T := L.comp (LinearMap.fst F Z D)
  have van : FifthBasis425.target W ≤ T.ker := by
    rw [← w.full]
    apply sup_le
    · apply Submodule.span_le.mpr
      rintro _ ⟨j,rfl⟩
      exact LinearMap.mem_ker.mpr (a j)
    apply Submodule.span_le.mpr
    exact fun x m => LinearMap.mem_ker.mpr (p x m)
  have m : (M,(0 : D)) ∈ FifthBasis425.target W := ⟨Submodule.mem_top,W.zero_mem⟩
  exact LinearMap.mem_ker.mp (van m)

def last : Z := Matrix.of fun _ j => if j = 4 then (1 : F) else 0

theorem fails (t : Index → F) : law t last ≠ 0 := by
  have p : project takeFour last = project takeFour 0 := by
    ext i j
    rw [project_apply,map_zero]
    exact ite_eq_right (Fin.castSucc_ne_last j)
  rw [law,LinearMap.sub_apply,first_four p,map_zero,sub_zero]
  exact one_ne_zero

theorem exclude (eight : NoEight) (seven : NoSmallThirteen) (six : NoDirectFourteen) :
    ¬ Last := by
  rintro ⟨n,W,b,f,w,e⟩
  have h := shape eight seven six w e
  obtain ⟨t,l⟩ := descend w e h
  exact fails t (all_rows w (law t) (holds w e l) (fun _ m => pure h t m) last)

end LineLast425
end
