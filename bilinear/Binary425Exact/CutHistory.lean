import Binary425Exact.CutRank

/-!
# Comparing all lifts of a cut with the earlier minima

Fix any natural-valued tie breaker, for example the mask of the deleted
products. A minimum at an ancestor can be compared with every equation
agreeing with a new cut on the current space. These extensions all
vanish on the hidden space and none vanishes on the ancestor.
-/

set_option autoImplicit false
noncomputable section
namespace CutHistory425
open Binary425 Module ProductSpan425 Finset CutWeight425 CutRank425
open Projection425 (Z D Space)
open Truth425 (Case)
open scoped Classical

abbrev Tie := Space → Equation → ℕ
abbrev History := List (Space × Equation)

def priority (z : Case) (tie : Tie) (U : Space) (f g : Equation) :=
  weight z U f ≤ weight z U g ∧ (weight z U f = weight z U g → tie U f ≤ tie U g)

def best (z : Case) (tie : Tie) (W U : Space) (f : Equation) :=
  f ∈ cuts W U ∧ ∀ g ∈ cuts W U, priority z tie U f g

def respects (z : Case) (tie : Tie) (past : History) (U : Space) (f : Equation) :=
  ∀ a ∈ past, ∀ g : Equation, (∀ x ∈ U, g x = f x) → priority z tie a.1 a.2 g

def consistent (z : Case) (tie : Tie) (W U : Space) (past : History) :=
  ∀ a ∈ past, U ≤ a.1 ∧ best z tie W a.1 a.2

variable {z : Case} {W U : Space} {f : Equation} {past : History} {tie : Tie}

theorem best.least (s : best z tie W U f) : Least z W U f :=
  ⟨s.1,fun g m => (s.2 g m).1⟩

theorem choose_best (z : Case) (tie : Tie) {t : ℕ} (h : W ≤ U)
    (d : finrank F U = finrank F W + (t+1)) : ∃ f, best z tie W U f := by
  obtain ⟨g,s⟩ := least z h d
  let l := (cuts W U).filter fun p => weight z U p = weight z U g
  have m : l.Nonempty := ⟨g,mem_filter.mpr ⟨s.1,rfl⟩⟩
  obtain ⟨f,j,k⟩ := exists_min_image l (tie U) m
  obtain ⟨j,e⟩ := mem_filter.mp j
  exact ⟨f,j,fun p n => ⟨e.le.trans (s.2 p n),
    fun r => k _ (mem_filter.mpr ⟨n,r.symm.trans e⟩)⟩⟩

theorem extend (prev : consistent z tie W U past) (s : best z tie W U f) :
    consistent z tie W (child U f) ((U,f) :: past) := by
  intro a m
  rcases List.mem_cons.mp m with rfl|m
  · exact ⟨inf_le_left,s⟩
  · exact ⟨le_trans inf_le_left (prev a m).1,(prev a m).2⟩

theorem compare_all (h : W ≤ U) (prev : consistent z tie W U past) (s : best z tie W U f) :
    respects z tie past U f := by
  intro a m g eq
  obtain ⟨sub,b⟩ := prev a m
  obtain ⟨w,n⟩ := mem_sdiff.mp s.1
  apply b.2
  apply mem_sdiff.mpr
  refine ⟨mem_forms.mpr (fun x p => (eq x (h p)).trans (mem_forms.mp w x p)),?_⟩
  exact fun g0 => n (mem_forms.mpr fun x p => (eq x p).symm.trans (mem_forms.mp g0 x (sub p)))

/-- The initial defect space is the projection of the span of the whole list. -/
def initial (z : Case) : Space :=
  (Submodule.span F (available z)).map (LinearMap.snd F Z D)

theorem included (s : complete z W) : W ≤ initial z := by
  have sub : (⊤ : Submodule F Z).prod W ≤ Submodule.span F (available z) := by
    rw [← s]
    exact Submodule.span_mono fun _ m => m.1
  exact fun x m => ⟨((0:Z),x),sub ⟨Submodule.mem_top,m⟩,rfl⟩

theorem initial_complete (s : complete z W) : complete z (initial z) := by
  let U := initial z
  have inside : available z ⊆ active z U :=
    fun a m => ⟨m,a,Submodule.subset_span m,rfl⟩
  have sub : (⊤ : Submodule F Z).prod W ≤ Submodule.span F (active z U) := by
    rw [← s]
    exact Submodule.span_mono (active_mono z (included s))
  apply le_antisymm (span_le _ _)
  rintro ⟨a,x⟩ ⟨_,y,m,rfl⟩
  have point := Submodule.span_mono (R:=F) inside m
  have e : ((a,(LinearMap.snd F Z D) y) : Z × D) = (a-y.1,0) + y := by ext <;> simp
  rw [e]
  exact Submodule.add_mem _ (sub ⟨Submodule.mem_top,W.zero_mem⟩) point

end CutHistory425
end
