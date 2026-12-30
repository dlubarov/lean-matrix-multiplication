import Binary425Exact.LineKernel

/-!
# A scalar equation on the last thirty-one positions

On the vertical line the functional P₁ + Q₀ + R₀ on the last columns
vanishes. It therefore descends to projected defects. It vanishes on
triples and, whenever the first row of the left factor x is one,
gives the last entry of the first output row.
-/

set_option autoImplicit false
noncomputable section
namespace LineEquation425
open Module Projection425 ColumnProjection425 FifthColumn425 Forty425 FortyCode425
open FortyPerm425 FortyGrid425 FortyTypes425 FortyReduction425 FortyCount425
open LineReduction425 LineKernel425

def cell (i : Fin 4) (j : Fin 5) : Z →ₗ[F] F where
  toFun z := z i j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def psi : D →ₗ[F] F := (cell 1 4).comp p + (cell 0 4).comp q + (cell 0 4).comp r

theorem on_line {W : Space} (h : Shape W) {d : D} (m : d ∈ vertical W) :
    psi d = 0 := by
  change (p d 1 4 + q d 0 4 + r d 0 4 : F) = 0
  rw [h.first _ m,h.second _ m,h.third _ m,add_zero,add_zero]
  rfl

def read (i : Index) (u v : F) : F :=
  x i 1 * u + y i 0 * v + (x i 0 + y i 0) * (u+v)

theorem coordinates : ∀ i : Index, i ∈ keep → ∀ u v : F,
    (kind i = 3 → read i u v = 0) ∧
    (x i 0 ≠ 0 → x i 0 * v = read i u v) := by decide +kernel

variable {n : ℕ} {W : Space} {b : Fin n → Z × D} {f : Fin n → Index}

def Rule (W : Space) (t : Index → F) :=
  ∀ i ∈ keep, ∀ d ∈ W, defects4 takeFour d = (point i).2 → psi d = t i

theorem descend (w : Witness 1 0x3f00 n W b f) (e : chosen f = keep) (h : Shape W) :
    ∃ t, Rule W t := by
  classical
  have a (i : Index) (m : i ∈ keep) : ∃ d ∈ W, defects4 takeFour d = (point i).2 := by
    rw [← e] at m
    obtain ⟨j,rfl⟩ := selected.mp m
    exact ⟨_,(w.terms j).1,congrArg Prod.snd (w.projected j).symm⟩
  refine ⟨fun i => if m : i ∈ keep then psi (a i m).choose else 0,?_⟩
  intro i m d g p
  simp only [dite_eq_left m]
  have r := (a i m).choose_spec
  have z : d - (a i m).choose ∈ vertical W :=
    ⟨W.sub_mem g r.1,LinearMap.mem_ker.mpr (by rw [map_sub,p,r.2,sub_self])⟩
  exact sub_eq_zero.mp ((map_sub psi _ _).symm.trans (on_line h z))

theorem behavior {t : Index → F} (w : Witness 1 0x3f00 n W b f) (e : chosen f = keep)
    (l : Rule W t) (j : Fin n) :
    (kind (f j) = 3 → t (f j) = 0) ∧ (x (f j) 0 ≠ 0 → (b j).1 0 4 = t (f j)) := by
  have m : f j ∈ keep := e ▸ selected.mpr (Set.mem_range_self j)
  rw [← l _ m _ (w.terms j).1 (congrArg Prod.snd (w.projected j).symm)]
  obtain ⟨u,v,r⟩ := FortyTypes425.left (w.terms j) (w.projected j)
  rw [r]
  exact coordinates _ m (u 4) (v 4)

theorem triple {t : Index → F} (w : Witness 1 0x3f00 n W b f) (e : chosen f = keep)
    (l : Rule W t) (i j k a : Index) (m : i ∈ keep) (r : j ∈ keep)
    (s : k ∈ keep) (h : a ∈ keep) (q : kind a = 3)
    (rel : (point i).2 + (point j).2 + (point k).2 = (point a).2) :
    t i + t j + t k = 0 := by
  have lift (u : Index) (m : u ∈ keep) : ∃ d ∈ W, defects4 takeFour d = (point u).2 := by
    rw [← e] at m
    obtain ⟨p,rfl⟩ := selected.mp m
    exact ⟨_,(w.terms p).1,congrArg Prod.snd (w.projected p).symm⟩
  obtain ⟨x,u,v⟩ := lift i m
  obtain ⟨y,g,d⟩ := lift j r
  obtain ⟨z,o,p⟩ := lift k s
  have b := l a h _ (W.add_mem (W.add_mem u g) o) (by rw [map_add,map_add,v,d,p,rel])
  rw [map_add,map_add,l _ m _ u v,l _ r _ g d,l _ s _ o p] at b
  rw [b]
  rw [← e] at h
  obtain ⟨p,rfl⟩ := selected.mp h
  exact (behavior w e l p).1 q

def Equations (t : Index → F) :=
  t 2 + t 18 + t 1 = 0 ∧ t 2 + t 27 + t 7 = 0 ∧ t 2 + t 36 + t 5 = 0 ∧
  t 4 + t 27 + t 1 = 0 ∧ t 4 + t 36 + t 3 = 0

theorem equations {t : Index → F} (w : Witness 1 0x3f00 n W b f) (e : chosen f = keep)
    (l : Rule W t) : Equations t := by
  refine ⟨triple w e l 2 18 1 19 ?_ ?_ ?_ ?_ ?_ ?_,
    triple w e l 2 27 7 26 ?_ ?_ ?_ ?_ ?_ ?_,
    triple w e l 2 36 5 34 ?_ ?_ ?_ ?_ ?_ ?_,
    triple w e l 4 27 1 28 ?_ ?_ ?_ ?_ ?_ ?_,
    triple w e l 4 36 3 35 ?_ ?_ ?_ ?_ ?_ ?_⟩
  all_goals decide +kernel

end LineEquation425
end
