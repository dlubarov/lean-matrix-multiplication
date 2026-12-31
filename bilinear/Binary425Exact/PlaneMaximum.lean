import Binary425Exact.PlaneLow

/-!
# Marking a quadruple of maximum dimension

A simultaneous change of coordinates preserves the dimension of the
corner span. Choose the marked positions to maximize this dimension
among all quadruples, and retain this condition during the reduction
to representatives.
-/

set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace PlanePairs425
open Module Projection425 Rectangles425

theorem grid_injective {a : X →ₗ[F] X} {b : Y →ₗ[F] Y}
    (x : Function.Injective a) (y : Function.Injective b) :
    Function.Injective (grid a b) := by
  intro M N h
  have col (j : Fin 5) : (fun k => b (M k) j) = (fun k => b (N k) j) :=
    x (funext fun i => congrArg (fun P : Z => P i j) h)
  exact funext fun k => y (funext fun j => congrFun (col j) k)

theorem rank_send {f g : ℕ} (x : checks 4 f = true) (y : checks 5 g = true)
    {s : List Code} (h : ∀ p ∈ s, Legal p) : rank (s.map (send f g)) = rank s := by
  let a := lin 4 f
  let b := lin 5 g
  let e := LinearEquiv.ofInjectiveEndo (grid a b)
    (grid_injective (injective width4 x) (injective width5 y))
  let A := (spanOf (s.map (send f g))).dualAnnihilator
  let B := (spanOf s).dualAnnihilator
  have eq (φ : Dual F Z) : φ ∈ A ↔ e.dualMap φ ∈ B := by
    unfold A B
    rw [dual_mem,dual_mem,vanishes_iff,vanishes_iff]
    simp only [List.forall_mem_map]
    apply forall_congr'
    intro p
    apply forall_congr'
    intro m
    have u := (decoded x y (h p m) φ).2
    rw [← u]
    change ZeroOn φ (liftBox a b (decode p)) ↔ ZeroOn (φ.comp (grid a b)) (decode p)
    simp only [ZeroOn,liftBox,LinearMap.comp_apply,grid_outer]
  have p : A.map e.dualMap.toLinearMap = B := by
    ext φ
    obtain ⟨ψ,rfl⟩ := e.dualMap.surjective φ
    rw [← eq]
    constructor
    · rintro ⟨z,k,r⟩
      exact e.dualMap.injective r ▸ k
    exact fun k => ⟨_,k,rfl⟩
  have d := (e.dualMap.ofSubmodules A B p).finrank_eq
  have m := Extra.dimension (s := s.map (send f g))
  have n := Extra.dimension (s := s)
  unfold A B at d
  omega

abbrev Mark := Fin 4 ↪ Index

def marked (t : Index → Code) (q : Mark) := List.ofFn (t ∘ q)

def maximal (q : Mark) : Focus where
  pick := q
  unique := q.injective
  keep t := ∀ e : Mark, rank (marked t e) ≤ rank (marked t q)
  stable := by
    intro f g t x y h k e
    have same (z : Mark) : rank (marked (send f g ∘ t) z) = rank (marked t z) := by
      have leg : ∀ p ∈ marked t z, Legal p := by
        intro p m
        obtain ⟨j,rfl⟩ := List.mem_ofFn.mp m
        exact h.1 _
      simpa only [marked,List.map_ofFn,Function.comp_assoc] using rank_send x y leg
    rw [same,same]
    exact k e

theorem maximum_exists (t : Index → Code) :
    ∃ q : Mark, (maximal q).keep t := by
  classical
  obtain ⟨q,_,m⟩ := Finset.exists_max_image Finset.univ (fun q : Mark => rank (marked t q))
    ⟨⟨initial.pick,initial.unique⟩,Finset.mem_univ _⟩
  exact ⟨q,fun r => m r (Finset.mem_univ _)⟩

def Cap (t : Index → Code) (n : ℕ) :=
  ∀ l : List Code, l.length = 4 → l.Nodup → (∀ p ∈ l, p ∈ Set.range t) → rank l ≤ n

def Peak (s : List Code) :=
  ∃ t, Arrangement t ∧ Cap t (rank s) ∧ ∀ p ∈ s, p ∈ Set.range t

theorem rank_ext {s t : List Code} (h : ∀ p, p ∈ s ↔ p ∈ t) : rank s = rank t := by
  have e : {p | p ∈ s} = {p | p ∈ t} := Set.ext h
  rw [rank,rank,spanOf,spanOf,e]

theorem chosen_peak {q : Mark} {s : List Code} (h : Chosen (maximal q) s)
    (len : s.length = 4) (nd : s.Nodup) : Peak s := by
  classical
  obtain ⟨t,k,b,c⟩ := h
  have subset : s.toFinset ⊆ (marked t q).toFinset := by
    intro p m
    exact List.mem_toFinset.mpr (List.mem_ofFn.mpr (c p (List.mem_toFinset.mp m)))
  have eq : s.toFinset = (marked t q).toFinset :=
    Finset.eq_of_subset_of_card_le subset ((List.toFinset_card_le _).trans (by
      rw [List.toFinset_card_of_nodup nd,len,marked,List.length_ofFn]))
  have r : rank s = rank (marked t q) := by
    apply rank_ext
    intro p
    simpa only [List.mem_toFinset] using (show p ∈ s.toFinset ↔ p ∈ (marked t q).toFinset by rw [eq])
  refine ⟨t,k,?_,?_⟩
  · intro l d n f
    let z : Fin 4 → Code := fun j => l.get (Fin.cast d.symm j)
    have zmem (j : Fin 4) : z j ∈ l := List.get_mem ..
    choose i hi using fun j => f (z j) (zmem j)
    have hi' : Function.Injective i := by
      intro j w u
      have e : z j = z w := by rw [← hi,← hi,u]
      exact Fin.ext (congrArg (@Fin.val l.length) (List.nodup_iff_injective_get.mp n e))
    let a : Mark := ⟨i,hi'⟩
    have same : l = marked t a := by
      have e : t ∘ a = z := funext hi
      rw [marked,e]
      exact (List.ofFn_get l).symm.trans (List.ofFn_congr d l.get)
    rw [r,same]
    exact b a
  intro p m
  obtain ⟨j,rfl⟩ := c p m
  exact ⟨q j,rfl⟩

end PlanePairs425
end
