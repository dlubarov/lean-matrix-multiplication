import Binary425Exact.CutSymmetry

/-!
# Keeping only minimal cuts under stabilizers

At every node choose a minimum over all cuts that retain *some* complete
twelve-space. This choice gives the same minimum for every solution
inside the chosen child. Thus an alternative solution at a later step
does not invalidate any earlier comparison.
-/

set_option autoImplicit false
noncomputable section
namespace CanonicalCuts425
open Binary425 Module ProductSpan425 CutWeight425 CutRank425 CutHistory425
open CutSearch425 CutSymmetry425
open Projection425 (Z D Space)
open Truth425 (Case)
open scoped Classical

def minimum (z : Case) (tie : Tie) (U : Space) (f : Equation) :=
  feasible z U f ∧ ∀ g, feasible z U g → priority z tie U f g

def canonical (z : Case) (tie : Tie) (path : History) :=
  ∀ a ∈ path, ∀ s : Symmetry z, s.fixes a.1 → tie a.1 a.2 ≤ tie a.1 (s.send a.2)

def uniform (z : Case) (tie : Tie) (U : Space) (path : History) :=
  ∀ W : Space, W ≤ U → finrank F W = 12 → complete z W → consistent z tie W U path

variable {z : Case} {tie : Tie} {W U : Space} {f : Equation} {past : History}

theorem pick {P : Equation → Prop} (exists_p : ∃ f, P f) (m : Equation → ℕ) :
    ∃ f, P f ∧ ∀ g, P g → m f ≤ m g := by
  have h : ∃ n, ∃ f, P f ∧ m f = n := by
    obtain ⟨f,s⟩ := exists_p
    exact ⟨_,f,s,rfl⟩
  obtain ⟨f,s,k⟩ := Nat.find_spec h
  exact ⟨f,s,fun g u => k.symm ▸ Nat.find_min' h ⟨_,u,rfl⟩⟩

theorem choose_min (tie : Tie) (h : W ≤ U) (d : finrank F W = 12) (w : complete z W)
    {t : ℕ} (du : finrank F U = 12 + (t+1)) : ∃ f, minimum z tie U f := by
  have e : ∃ g, feasible z U g := by
    obtain ⟨g,k⟩ := available_cut h (t:=t) (by omega)
    exact ⟨g,(Finset.mem_sdiff.mp k).2,W,retain h k,d,w⟩
  obtain ⟨a,m,least⟩ := pick e (weight z U)
  have q : ∃ g, feasible z U g ∧ weight z U g = weight z U a := ⟨a,m,rfl⟩
  obtain ⟨f,⟨p,n⟩,chosen⟩ := pick q (tie U)
  exact ⟨f,p,fun g k => ⟨n.le.trans (least g k),fun eq => chosen g ⟨k,eq.symm.trans n⟩⟩⟩

theorem minimum.best_for (m : minimum z tie U f)
    (j : W ≤ child U f) (d : finrank F W = 12) (w : complete z W) :
    best z tie W U f := by
  have n : f ∈ forms W :=
    mem_forms.mpr fun x k => LinearMap.mem_ker.mp (j k).2
  refine ⟨Finset.mem_sdiff.mpr ⟨n,m.1.1⟩,fun g k => m.2 g ?_⟩
  exact ⟨(Finset.mem_sdiff.mp k).2,W,retain (le_trans j inf_le_left) k,d,w⟩

theorem minimum.keep (m : minimum z tie U f) (c : canonical z tie past) :
    canonical z tie ((U,f) :: past) := by
  intro a h
  rcases List.mem_cons.mp h with rfl|h
  · intro s fix
    exact (m.2 _ (s.preserves fix m.1)).2 (s.same_weight fix f)
  · exact c a h

theorem minimum.next (m : minimum z tie U f) (p : uniform z tie U past) :
    uniform z tie (child U f) ((U,f) :: past) :=
  fun _ j d w => extend (p _ (le_trans j inf_le_left) d w) (m.best_for j d w)

theorem descend {t : ℕ} (du : finrank F U = 12 + t) (r : Reached z tie U past)
    (c : canonical z tie past) (p : uniform z tie U past)
    (h : W ≤ U) (d : finrank F W = 12) (w : complete z W) :
    ∃ (V : Space) (path : History), finrank F V = 12 ∧ Reached z tie V path ∧ canonical z tie path := by
  induction t generalizing W U past with
  | zero => exact ⟨U,past,du,r,c⟩
  | succ t ih =>
    obtain ⟨f,m⟩ := choose_min tie h d w du
    obtain ⟨n,V,j,dv,v⟩ := m.1
    have k : V ≤ U := le_trans j inf_le_left
    have s := m.best_for j dv v
    have pos : 0 < 2^(t+1) - 1 := by
      have : 0 < (2:ℕ)^t := by positivity
      rw [pow_succ]
      omega
    have a := (Nat.le_div_iff_mul_le pos).mpr (light k dv du v s.least)
    have next := r.step du f n a (compare_all k (p V k dv v) s)
      (full_rank k r.complete_at v s.least du)
    exact ih (by have := drop n; omega) next (m.keep c) (m.next p) j dv v

theorem reachable_iff (z : Case) (tie : Tie) :
    SeparatorReduction425.Solves z ↔
      ∃ (V : Space) (path : History), finrank F V = 12 ∧ Reached z tie V path ∧ canonical z tie path := by
  rw [solves_iff]
  constructor
  · rintro ⟨W,d,w⟩
    have h := included w
    have le : finrank F W ≤ finrank F (initial z) := Submodule.finrank_mono h
    exact descend (t:=finrank F (initial z) - 12) (by omega)
      (Reached.start (initial_complete w)) (by simp [canonical]) (by simp [uniform,consistent]) h d w
  · rintro ⟨W,path,d,m,_⟩
    exact ⟨W,d,m.complete_at⟩

end CanonicalCuts425
end
