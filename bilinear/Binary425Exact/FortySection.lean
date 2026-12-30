import Binary425Exact.FortyGrid

/-!
# The section over the twelve vertices

With zero vertical kernel, a projected defect has a unique preimage
in W. Choose the twelve vertex preimages. Each selected edge then
lifts to the sum of the three corresponding vectors.
-/

set_option autoImplicit false
noncomputable section
namespace FortySection425
open Module Projection425 ColumnProjection425 FifthColumn425 Forty425
open FortyCode425 FortyGrid425 FortyReduction425

abbrev Family := Slot → D
abbrev Values := Slot → Axis → X

def values (v : Family) : Values := fun j => valAt (v j)
def On (u z : X) := z = 0 ∨ z = u

def present {n : ℕ} (f : Fin n → Index) (i : Index) := i ∈ Set.range f

structure Fits (S : Index → Prop) (z : Values) : Prop where
  units : ∀ j b, S (unit j b) → ∀ a, On (input (unit j b) a) (z j a)
  edges : ∀ e, S (edge e) → ∀ a, On (vec (vertex e a)) (∑ t, z (vertex e t) a)

structure Section (W : Space) (v : Family) : Prop where
  mem : ∀ j, v j ∈ W
  project : ∀ j, defects4 takeFour (v j) = FortyGrid425.sq j
  span : W = Submodule.span F (Set.range v)
  unique : ∀ {u t : D}, u ∈ W → t ∈ W → defects4 takeFour u = defects4 takeFour t → u = t

theorem spanned (i : Index) : (point i).2 ∈ Submodule.span F (Set.range FortyGrid425.sq) := by
  have m (j : Slot) : FortyGrid425.sq j ∈ Submodule.span F (Set.range FortyGrid425.sq) :=
    Submodule.subset_span (Set.mem_range_self j)
  obtain ⟨⟨j,b⟩|e,rfl⟩ := bij.surjective i
  · rw [index,unit_sq]; exact m _
  · rw [index,edge_sq]
    exact Submodule.add_mem _ (Submodule.add_mem _ (m _) (m _)) (m _)

variable {n : ℕ} {W : Space} {b : Fin n → Z × D} {f : Fin n → Index}

theorem all_vertices (w : Witness 0 0 n W b f) :
    W.map (defects4 takeFour) = Submodule.span F (Set.range FortyGrid425.sq) := by
  apply Submodule.eq_of_le_of_finrank_le
  · have s := FifthBasis425.projected_span w.full
    rw [show all4 takeFour ∘ b = point ∘ f from funext fun i => (w.projected i).symm] at s
    let P := Submodule.span F (Set.range FortyGrid425.sq)
    have le : Submodule.span F (Set.range (point ∘ f)) ≤ (⊤ : Submodule F Q).prod P := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      exact ⟨Submodule.mem_top,spanned _⟩
    rw [s] at le
    exact fun a h => (le (show ((0 : Q),a) ∈ _ from ⟨Submodule.mem_top,h⟩)).2
  have t : finrank F (Submodule.span F (Set.range FortyGrid425.sq)) ≤ 12 := by
    exact (finrank_range_le_card (R:=F) FortyGrid425.sq).trans (by simp [Slot])
  have r := vertical_dim W
  rw [w.vert,w.dim] at r
  exact t.trans (by omega)

theorem choose_section (w : Witness 0 0 n W b f) : ∃ v, Section W v := by
  have m (j : Slot) : ∃ d ∈ W, defects4 takeFour d = FortyGrid425.sq j := by
    change FortyGrid425.sq j ∈ W.map (defects4 takeFour)
    rw [all_vertices w]
    exact Submodule.subset_span (Set.mem_range_self _)
  choose v mem pr using m
  have inj : ∀ {u t : D}, u ∈ W → t ∈ W → defects4 takeFour u = defects4 takeFour t → u = t := by
    intro u t a b e
    have m : u-t ∈ vertical W :=
      ⟨W.sub_mem a b,LinearMap.mem_ker.mpr (by rw [map_sub,e,sub_self])⟩
    rw [Submodule.finrank_eq_zero.mp w.vert,Submodule.mem_bot] at m
    exact sub_eq_zero.mp m
  refine ⟨v,mem,pr,?_,inj⟩
  have le : Submodule.span F (Set.range v) ≤ W := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact mem i
  refine le_antisymm (fun u a => ?_) le
  have h : defects4 takeFour u ∈ (Submodule.span F (Set.range v)).map (defects4 takeFour) := by
    rw [Submodule.map_span,← Set.range_comp,show defects4 takeFour ∘ v = FortyGrid425.sq from funext pr,
      ← all_vertices w]
    exact ⟨u,a,rfl⟩
  obtain ⟨t,mt,e⟩ := h
  rwa [← inj (le mt) a e]

theorem value_on {i : Index} {d : Z × D} (m : d ∈ lifts W)
    (h : point i = all4 takeFour d) (a : Axis) : On (input i a) (valAt d.2 a) := by
  obtain ⟨u,v,rfl⟩ := FortyTypes425.left m h
  let t : Axis → F := ![u 4,v 4,u 4 + v 4]
  have e : valAt (blocks (FortyPerm425.x i) (FortyPerm425.y i) u v).2 a =
      fun j => input i a j * t a := by
    funext j
    fin_cases a <;> rfl
  rw [e]
  rcases (show ∀ z : F, z = 0 ∨ z = 1 by decide) (t a) with k|k
  · exact .inl (by funext j; simp [k])
  exact .inr (by funext j; simp [k])

theorem fits {v : Family} (w : Witness 0 0 n W b f) (s : Section W v) :
    Fits (present f) (values v) := by
  have aux {i : Index} {d : D} (h : present f i) (m : d ∈ W)
      (pr : defects4 takeFour d = (point i).2) (a : Axis) : On (input i a) (valAt d a) := by
    obtain ⟨l,rfl⟩ := h
    have e := s.unique m (w.terms l).1 (pr.trans (congrArg Prod.snd (w.projected l)))
    rw [e]
    exact value_on (w.terms l) (w.projected l) _
  constructor
  · intro j t h a
    exact aux h (s.mem _) ((s.project _).trans (unit_sq _ _).symm) a
  · intro e h a
    have z := aux h (W.add_mem (W.add_mem (s.mem (vertex e 0)) (s.mem (vertex e 1)))
      (s.mem (vertex e 2))) (by rw [map_add,map_add,s.project,s.project,s.project,edge_sq]) a
    rw [edge_input,val_add,val_add] at z
    simpa only [Axis,Fin.sum_univ_three,values] using z

end FortySection425
end
