import Binary425Exact.Projection

/-!
# Forgetting the matchings in the independent-cross problem

A pair of planes contributes a rectangle with four corners. A private
functional vanishes on the other rectangles and induces an invertible
two-by-two matrix on this one. The existence of such functionals is
independent of the choices of bases and requires no matching data.

For the reverse implication the private functional chooses the matching
on its own rectangle. These choices can be made independently.
-/

set_option autoImplicit false
noncomputable section
namespace Rectangles425
open Module Projection425

structure Box where
  x : X
  y : X
  u : Y
  v : Y

def rectangle {J : Type} (x y : J → X) (u v : J → Y) (i : J) : Box :=
  ⟨x i,y i,u i,v i⟩

def ZeroOn (φ : Dual F Z) (t : Box) : Prop :=
  φ (outer t.x t.u) = 0 ∧ φ (outer t.x t.v) = 0 ∧
  φ (outer t.y t.u) = 0 ∧ φ (outer t.y t.v) = 0

def det (φ : Dual F Z) (t : Box) : F :=
  φ (outer t.x t.u) * φ (outer t.y t.v) + φ (outer t.x t.v) * φ (outer t.y t.u)

variable {J : Type}

def Private (t : J → Box) (i : J) (φ : Dual F Z) : Prop :=
  det φ (t i) = 1 ∧ ∀ j, j ≠ i → ZeroOn φ (t j)

def Separated (t : J → Box) : Prop :=
  ∀ i, ∃ φ, Private t i φ

theorem corner_sum (x y : X) (u v : Y) :
    outer (x+y) (u+v) = outer x u + outer y v + (outer x v + outer y u) := by
  ext
  simp only [outer,Matrix.of_apply,Pi.add_apply,Matrix.add_apply]
  ring

theorem right (x : X) (u v : Y) (a b : F) :
    outer x (a • u + b • v) = a • outer x u + b • outer x v := by
  ext
  simp only [outer,Matrix.of_apply,Pi.add_apply,Pi.smul_apply,Matrix.add_apply,
    Matrix.smul_apply,smul_eq_mul]
  ring

variable [Fintype J] {x y : J → X} {u v : J → Y}

theorem duals [DecidableEq J] (ind : IndependentCrosses x y u v) (i : J) :
    ∃ φ : Dual F Z, joint x y u v ≤ φ.ker ∧
      ∀ j, φ (prod x v j) = if j = i then 1 else 0 := by
  let E := joint x y u v
  let c := E.mkQ ∘ prod x v
  have li : LinearIndependent F c := ind
  let B := Basis.span li
  obtain ⟨f,hf⟩ := LinearMap.exists_extend (B.coord i)
  refine ⟨f.comp E.mkQ,?_,?_⟩
  · intro w hw
    rw [LinearMap.mem_ker,LinearMap.comp_apply,
      show E.mkQ w = 0 from (Submodule.Quotient.mk_eq_zero E).mpr hw,map_zero]
  intro j
  have eq : f (c j) = B.coord i (B j) := by
    simpa only [B,Basis.span_apply,LinearMap.comp_apply,Submodule.subtype_apply] using
      DFunLike.congr_fun hf (B j)
  exact eq.trans (by simp [Basis.coord_apply, Finsupp.single_apply,eq_comm])

theorem separated (ind : IndependentCrosses x y u v) :
    Separated (rectangle x y u v) := by
  classical
  intro i
  obtain ⟨φ,h,f⟩ := duals ind i
  have at_corner (j : J) :
      φ (outer (x j) (u j)) = 0 ∧ φ (outer (y j) (v j)) = 0 ∧
      φ (outer (x j) (v j)) = φ (outer (y j) (u j)) := by
    have mem (g : J → Z) : g j ∈ (combine g).range :=
      ⟨Pi.single j 1,by simp [combine,Pi.single_apply,ite_smul]⟩
    have p : φ (outer (x j) (u j)) = 0 := LinearMap.mem_ker.mp
      (h (Submodule.mem_sup_left (Submodule.mem_sup_left (mem (prod x u)))))
    have q : φ (outer (y j) (v j)) = 0 := LinearMap.mem_ker.mp
      (h (Submodule.mem_sup_left (Submodule.mem_sup_right (mem (prod y v)))))
    have r : φ (outer (x j+y j) (u j+v j)) = 0 := LinearMap.mem_ker.mp
      (h (Submodule.mem_sup_right (mem (prod (x+y) (u+v)))))
    rw [corner_sum,map_add,map_add,map_add,p,q,zero_add,zero_add] at r
    exact ⟨p,q,add_right_cancel (r.trans (ZModModule.add_self _).symm)⟩
  change ∀ j, φ (outer (x j) (v j)) = _ at f
  refine ⟨φ,?_,?_⟩
  · obtain ⟨p,q,r⟩ := at_corner i
    simp [det,rectangle,p,q,← r,f]
  intro j ne
  obtain ⟨p,q,r⟩ := at_corner j
  simp [ZeroOn,rectangle,p,q,← r,f,ne]

theorem match_independent [DecidableEq J] (φ : J → Dual F Z)
    (test : ∀ i j, φ i (prod x u j) = 0 ∧ φ i (prod y v j) = 0 ∧
      φ i (prod x v j) = (if j = i then 1 else 0) ∧ φ i (prod y u j) = φ i (prod x v j)) :
    IndependentCrosses x y u v := by
  rw [IndependentCrosses,Fintype.linearIndependent_iff]
  intro w h i
  have kill (g : J → Z) (a : ∀ j, φ i (g j) = 0) :
      (combine g).range ≤ (φ i).ker := by
    rintro _ ⟨l,rfl⟩
    simp [LinearMap.mem_ker,combine,map_sum,a]
  have le : joint x y u v ≤ (φ i).ker := by
    refine sup_le (sup_le (kill _ fun j => (test i j).1) (kill _ fun j => (test i j).2.1))
      (kill _ ?_)
    intro j
    have eq : prod (x+y) (u+v) j =
        prod x u j + prod y v j + (prod x v j + prod y u j) :=
      corner_sum (x j) (y j) (u j) (v j)
    obtain ⟨p,q,_,r⟩ := test i j
    rw [eq,map_add,map_add,map_add,p,q,r,zero_add,zero_add,ZModModule.add_self]
  have h' := congrArg ((joint x y u v).liftQ (φ i) le) h
  simpa [map_sum,fun j => (test i j).2.2.1] using h'

def first (φ : Dual F Z) (t : Box) : Y :=
  φ (outer t.x t.v) • t.u + φ (outer t.x t.u) • t.v

def second (φ : Dual F Z) (t : Box) : Y :=
  φ (outer t.y t.v) • t.u + φ (outer t.y t.u) • t.v

theorem orient {t : J → Box} (h : Separated t) :
    ∃ u v : J → Y, IndependentCrosses (fun i => (t i).x) (fun i => (t i).y) u v := by
  classical
  choose φ f using h
  refine ⟨fun i => first (φ i) (t i),fun i => second (φ i) (t i),match_independent φ ?_⟩
  intro i j
  change φ i (outer (t j).x (first (φ j) (t j))) = 0 ∧
    φ i (outer (t j).y (second (φ j) (t j))) = 0 ∧
    φ i (outer (t j).x (second (φ j) (t j))) = _ ∧
    φ i (outer (t j).y (first (φ j) (t j))) = φ i (outer (t j).x (second (φ j) (t j)))
  simp only [first,second,right,map_add,map_smul,smul_eq_mul]
  by_cases e : j = i
  · subst j
    have p := (f i).1
    unfold det at p
    simp only [↓reduceIte]
    refine ⟨?_,?_,?_,?_⟩
    · rw [mul_comm,ZModModule.add_self]
    · rw [mul_comm,ZModModule.add_self]
    · exact Eq.trans (by ring) p
    · ring
  obtain ⟨a,b,c,d⟩ := (f i).2 j e
  simp [a,b,c,d,e]

def NoBoxes : Prop := ∀ t : Fin 8 → Box, ¬ Separated t

theorem noEight_iff : NoEight ↔ NoBoxes := by
  constructor
  · intro n t s
    obtain ⟨u,v,h⟩ := orient s
    exact n _ _ u v h
  exact fun n x y u v h => n _ (separated h)

end Rectangles425
end
