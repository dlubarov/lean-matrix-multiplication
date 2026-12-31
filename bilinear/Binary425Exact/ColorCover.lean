import Binary425Exact.ColorCatalog
import Binary425Exact.ColorAction

/-!
# A finite list of possible first projections

A projection of dimension four admits a basis of four simple
matrices. The two factor lists each span at least three dimensions.
Sort their binary dependencies together and change outer coordinates.
-/

set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Color425.Frame
open Module Projection425

variable {V : Type} [AddCommGroup V] [Module F V]

theorem Code.reindex {a : I → V} {r : X} (h : Code a r) (e : Equiv.Perm I) :
    Code (a ∘ e) (r ∘ e) := by
  intro x
  have m : lin (a ∘ e) x = lin a (x ∘ e.symm) := by
    refine Fintype.sum_equiv e (fun i => x i • (a ∘ e) i) (fun i => (x ∘ e.symm) i • a i) ?_
    intro i
    simp
  have u (y : X) : x ∘ e.symm = y ↔ x = y ∘ e := by
    constructor
    · intro g
      funext i
      simpa using congrFun g (e i)
    intro g
    rw [g]
    funext i
    simp
  rw [m,h,u,u]
  rfl

theorem Code.nonunit {a : I → V} {r : X} (c : Code a r) (i : I) (n : a i ≠ 0) :
    r ≠ unit i := by
  intro h
  exact n (by simpa only [lin_unit] using (c (unit i)).mpr (.inr h.symm))

theorem Code.repeated {a : I → V} {r : X} (c : Code a r) {i j : I}
    (h : r = unit i + unit j) : a i = a j := by
  have e := (c _).mpr (.inr h.symm)
  rw [map_add,lin_unit,lin_unit] at e
  exact add_right_cancel (e.trans (ZModModule.add_self (a j)).symm)

theorem member {a : I → X} {b : I → Y} {r s : X}
    (c : Code a r) (d : Code b s) (m : Monotone (key r s))
    (li : LinearIndependent F (fun i => outer (a i) (b i))) : (r,s) ∈ frames := by
  apply listed m
  · intro i
    apply c.nonunit
    intro h
    exact li.ne_zero i (by simp only [h]; ext; simp [outer])
  · intro i
    apply d.nonunit
    intro h
    exact li.ne_zero i (by simp only [h]; ext; simp [outer])
  intro i j ne x y
  exact ne (li.injective (congrArg₂ outer (c.repeated x) (d.repeated y)))

def Covered (l : List (X × X)) (j k : ℕ) : Prop :=
  ∃ t ∈ l, Fixed (pattern t.1 t.2) j k

theorem Covered.forget {l : List (X × X)} {j k : ℕ} (p : Covered l j k) :
    ExistsWith 4 j k := by
  obtain ⟨_,_,q⟩ := p
  exact q.forget

theorem cover {j k : ℕ} (h : ExistsWith 4 j k) : Covered frames j k := by
  obtain ⟨W,x,f,p,q,v⟩ := h
  obtain ⟨a,b,sp,li,_⟩ := one.simple_basis f (k := 4) p
  obtain ⟨l,t⟩ := View.widths f sp
  have y := one.target_lower W x
  change 8 + finrank F (first W) ≤ finrank F (one.Target W) at y
  have w : 3 ≤ finrank F (support a) ∧ 3 ≤ finrank F (support b) := by omega
  obtain ⟨r,c⟩ := has_code w.1
  obtain ⟨s,d⟩ := has_code w.2
  let e := Tuple.sort (key r s)
  have m : Monotone (key (r ∘ e) (s ∘ e)) := Tuple.monotone_sort (key r s)
  have inj : LinearIndependent F (fun i => outer ((a ∘ e) i) ((b ∘ e) i)) :=
    li.comp e e.injective
  refine ⟨(r ∘ e,s ∘ e),member (c.reindex e) (d.reindex e) m inj,?_⟩
  apply standardize _ (c.reindex e) (d.reindex e)
  refine ⟨W,x,f,?_,p,q,v⟩
  change first W = support ((fun i => outer (a i) (b i)) ∘ e)
  rw [support,Set.range_comp,Set.range_eq_univ.mpr e.surjective,Set.image_univ]
  exact sp.symm

theorem cover_iff (j k : ℕ) : ExistsWith 4 j k ↔ Covered frames j k :=
  ⟨cover,Covered.forget⟩

end Color425.Frame
end
