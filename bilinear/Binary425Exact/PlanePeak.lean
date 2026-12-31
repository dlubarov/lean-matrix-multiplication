import Binary425Exact.PlaneGraph
import Binary425Exact.PlaneShort

/-!
# Verifying a maximum quadruple

A certificate consists of the screen for possible fifth rectangles,
individual exclusions, the compatibility graph and one obstruction
for each four-clique of that graph.
-/

set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace PlanePairs425
open Data Projection425 Rectangles425

structure PeakTest where
  screen : Screen
  singles : List (Code × ℕ)
  vertices : List Vertex
  final : List ℕ

def PeakTest.check (k : PeakTest) (s : List Code) :=
  decide s.Nodup &&
  k.screen.check s (k.singles.map Prod.fst ++ k.vertices.map Vertex.code) &&
  dead s k.singles && graph s k.screen.cap k.vertices &&
  closeAll s (cliques (fun _ => true) 4 k.vertices) k.final

theorem dead_hits {t : Index → Code} {m : ℕ} {s : List Code} {a : List (Code × ℕ)}
    (h : Fits t m s) (d : dead s a = true) : hits t (a.map Prod.fst) = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro p f
  obtain ⟨u,b⟩ := hits_mem.mp f
  obtain ⟨⟨x,w⟩,e,j⟩ := List.mem_map.mp u
  change x = p at j
  subst x
  rw [dead,List.all_eq_true] at d
  exact wide_sound (s := p :: s) (w := w) (d _ e) (h.cons b).possible

def NeverMax (s : List Code) : Prop := ∀ q, ¬ Chosen (maximal q) s

theorem PeakTest.sound {k : PeakTest} {s : List Code} (c : k.check s = true) : NeverMax s := by
  intro q h
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at c
  obtain ⟨⟨⟨⟨nd,z⟩,a⟩,b⟩,u⟩ := c
  have sz : s.length = 4 := by
    simp only [Screen.check,Bool.and_eq_true,beq_iff_eq] at z
    exact z.1.1.1.1.1
  obtain ⟨t,g,y⟩ := Screen.sound (chosen_peak h sz nd) z
  have eq (l r : List Code) : hits t (l ++ r) = hits t l ++ hits t r := by
    rw [hits,List.filter_append]
    rfl
  rw [eq,dead_hits g a,List.nil_append] at y
  obtain ⟨l,e,m⟩ := cliques_cover (keep := fun _ => true) g b (fun _ _ _ => rfl) y
  exact closeAll_sound g u e m

def peakBatch (a : List (ℕ × PeakTest)) :=
  a.all fun p => p.2.check (entry level4 p.1)

def MarkedOut (v : ℕ) := ∀ i, v.testBit i = true → NeverMax (entry level4 i)

theorem peakBatch_sound {a : List (ℕ × PeakTest)} (v : peakBatch a = true) :
    MarkedOut (labelsOf (a.map Prod.fst)) := by
  suffices h : ∀ l : List ℕ, (∀ i ∈ l, NeverMax (entry level4 i)) → MarkedOut (labelsOf l) by
    apply h
    intro i e
    obtain ⟨p,g,rfl⟩ := List.mem_map.mp e
    exact PeakTest.sound (List.all_eq_true.mp v p g)
  intro l x i m
  induction l with
  | nil => simp [labelsOf] at m
  | cons j l ih =>
    rw [labelsOf,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_two_pow,decide_eq_true_eq] at m
    rcases m with rfl|e
    · exact x _ List.mem_cons_self
    exact ih (fun _ z => x _ (List.mem_cons_of_mem _ z)) e

theorem MarkedOut.join {a b : ℕ} (x : MarkedOut a) (y : MarkedOut b) : MarkedOut (a ||| b) := by
  intro i m
  rw [Nat.testBit_or,Bool.or_eq_true] at m
  exact m.elim (x i) (y i)

theorem noEight_of_marked {v : ℕ} (h : MarkedOut v) (c : shortList.all v.testBit = true) :
    NoEight := by
  apply PlanePairs425.noEight_iff.mpr
  rintro ⟨t,a⟩
  obtain ⟨q,k⟩ := maximum_exists t
  obtain ⟨i,b,e⟩ := shortList_of_hit (cover (I := maximal q) a k)
  exact h i (List.all_eq_true.mp c i b) q e

end PlanePairs425
end
