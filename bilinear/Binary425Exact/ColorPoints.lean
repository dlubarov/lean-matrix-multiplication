import Binary425Exact.ColorSix

/-!
# The simple points of the six surviving projections

Every sum of at least two generators has a nonzero minor of order two.
This is checked on the generators before any choice of the other two
projections or of the space W.
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option synthInstance.maxSize 12000
noncomputable section
namespace Color425.Frame
open Module Projection425

def Single (a b d e : F) : Prop :=
  (a = 0 ∧ b = 0 ∧ d = 0 ∧ e = 0) ∨
  (a = 1 ∧ b = 0 ∧ d = 0 ∧ e = 0) ∨
  (a = 0 ∧ b = 1 ∧ d = 0 ∧ e = 0) ∨
  (a = 0 ∧ b = 0 ∧ d = 1 ∧ e = 0) ∨
  (a = 0 ∧ b = 0 ∧ d = 0 ∧ e = 1)

theorem minors : ∀ p ∈ six, ∀ a b d e : F,
    let z := word p.1 p.2 a b d e
    Single a b d e ∨ ∃ i j k l : Fin 4,
    (z i j.castSucc * z k l.castSucc == z k j.castSucc * z i l.castSucc) = false := by
  unfold Single
  decide +kernel

theorem simple {p : X × X} (h : p ∈ six) {x : X} {u : Y} (n : outer x u ≠ 0)
    (m : outer x u ∈ pattern p.1 p.2) : ∃ i, outer x u = gen p.1 p.2 i := by
  change outer x u ∈ support (gen p.1 p.2) at m
  obtain ⟨w,e⟩ := (Submodule.mem_span_range_iff_exists_fun F).mp m
  rw [Fin.sum_univ_four] at e
  change word p.1 p.2 (w 0) (w 1) (w 2) (w 3) = outer x u at e
  have y := minors p h (w 0) (w 1) (w 2) (w 3)
  dsimp only at y
  rw [e] at y
  rcases y with a|⟨i,j,k,l,t⟩
  · rw [← e]
    rcases a with ⟨a,b,d,f⟩|⟨a,b,d,f⟩|⟨a,b,d,f⟩|⟨a,b,d,f⟩|⟨a,b,d,f⟩
    · exact (n (by simp [← e,word,a,b,d,f])).elim
    · exact ⟨0,by simp [word,a,b,d,f]⟩
    · exact ⟨1,by simp [word,a,b,d,f]⟩
    · exact ⟨2,by simp [word,a,b,d,f]⟩
    exact ⟨3,by simp [word,a,b,d,f]⟩
  have q : outer x u i j.castSucc * outer x u k l.castSucc =
      outer x u k j.castSucc * outer x u i l.castSucc := by
    simp only [outer,Matrix.of_apply]
    ac_rfl
  simp [q] at t

theorem distinct : ∀ p ∈ six,
    (∀ i, ∃ j k, (gen p.1 p.2 i j k == 0) = false) ∧
    (∀ i i', i ≠ i' → ∃ j k, (gen p.1 p.2 i j k == gen p.1 p.2 i' j k) = false) := by
  decide +kernel

theorem four_points {p : X × X} (h : p ∈ six) :
    Function.Injective (gen p.1 p.2) ∧
    {z ∈ pattern p.1 p.2 | z ≠ 0 ∧ ∃ x u, z = outer x u} = Set.range (gen p.1 p.2) := by
  obtain ⟨n,t⟩ := distinct p h
  constructor
  · intro i j e
    by_contra ne
    obtain ⟨a,b,k⟩ := t i j ne
    simp [e] at k
  ext z
  constructor
  · rintro ⟨m,y,x,u,rfl⟩
    obtain ⟨i,d⟩ := simple h y m
    exact ⟨i,d.symm⟩
  rintro ⟨i,rfl⟩
  refine ⟨Submodule.subset_span ⟨i,rfl⟩,?_,_,_,rfl⟩
  intro e
  obtain ⟨a,b,k⟩ := n i
  simp [e] at k

end Color425.Frame
end
