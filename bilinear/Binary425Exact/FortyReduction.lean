import Binary425Exact.FortyOutput

/-!
# The exceptional search after projection

From a solution choose a quotient basis, then read the selected
projections as distinct indices among the forty. A kernel of dimension
k requires k equations vanishing on those points. At k = 2 the eighteen
output obstructions leave only the forty-eight cross-block pairs.
-/

set_option autoImplicit false
noncomputable section
namespace FortyReduction425
open Module Projection425 ColumnProjection425 FifthBasis425 ProductSpan425
open Forty425 FortyCode425 FortyShort425 FortyPlane425 FortyOutput425
open FortyWeight425 (capacity weight)
open FinalSearch425 (exceptional)

def catalog : ℕ → List ℕ
  | 0 => [0]
  | 1 => lines
  | 2 => planes
  | _ => []

theorem sizes : (catalog 0).length = 1 ∧ (catalog 1).length = 60 ∧
    (catalog 2).length = 48 := ⟨rfl,FortyShort425.counts.2⟩

theorem restrictions {k n : ℕ} (b : Fin n → Index) (inj : Function.Injective b)
    (dim : k ≤ 2) (len : 32 ≤ n + 2*k) (e : equations b k) (o : spans b) :
    ∃ x ∈ catalog k, avoids b x := by
  interval_cases k
  · exact ⟨0,by simp [catalog],fun _ => by simp⟩
  · exact line_case inj (by omega) e
  · obtain ⟨a,m,c,p,d,h⟩ := plane_case inj (by omega) e
    exact ⟨_,plane m p d h o,h⟩

/-- The labels are linear functions of defects. Only an upper bound
on the dimension of the image is needed to produce the equations. -/
theorem labels {W : Space} {n : ℕ} {b : Fin n → Z × D} {f : Fin n → Index}
    (d : finrank F W = 12) (a : ∀ i, b i ∈ lifts W)
    (e : ∀ i, point (f i) = all4 takeFour (b i)) :
    equations f (finrank F (vertical W)) := by
  let U := W.map (defects4 takeFour)
  refine ⟨U.map label,?_,fun i => ?_⟩
  · apply (Nat.add_le_add_right (Submodule.finrank_map_le label U) _).trans
    exact (vertical_dim W).trans d |>.le
  · rw [e]
    exact ⟨_,⟨_,(a i).1,rfl⟩,rfl⟩

/-- A witness has s pure terms and n other terms. The latter project
onto distinct listed points, outside the set of deleted positions x. -/
structure Witness (k x n : ℕ) (W : Space) (b : Fin n → Z × D) (f : Fin n → Index) : Prop where
  dim : finrank F W = 12
  vert : finrank F (vertical W) = k
  size : n + finrank F (pure W) = 32
  terms : ∀ i, b i ∈ lifts W
  projected : ∀ i, point (f i) = all4 takeFour (b i)
  distinct : Function.Injective f
  allowed : avoids f x
  full : Submodule.span F (Set.range b) ⊔ pure W = target W

def Extension (k x : ℕ) :=
  ∃ (n : ℕ) (W : Space) (b : Fin n → Z × D) (f : Fin n → Index), Witness k x n W b f

def Excluded := ∀ k, ∀ x ∈ catalog k, ¬ Extension k x

theorem reduce {W : Space} (d : finrank F W = 12) (v : viable exceptional W) :
    ∃ x ∈ catalog (finrank F (vertical W)), Extension (finrank F (vertical W)) x := by
  obtain ⟨k,s,b,m,n,j,sp,_⟩ := v
  choose f hf using fun i => index_of (m i).1 (n i)
  have inj : Function.Injective f := by
    intro i i' e
    exact j ((hf i).symm.trans ((congrArg point e).trans (hf i')))
  have o : spans f := by
    intro z
    have eq : point ∘ f = all4 takeFour ∘ b := funext hf
    rw [eq,projected_span sp]
    exact ⟨Submodule.mem_top,Submodule.zero_mem _⟩
  have a := fun i => real_product (m i)
  have e := labels d a hf
  obtain ⟨x,p,h⟩ := restrictions f inj k (by omega) e o
  exact ⟨x,p,_,W,b,f,d,rfl,by omega,a,hf,inj,h,sp⟩

variable {k x n : ℕ} {W : Space} {b : Fin n → Z × D} {f : Fin n → Index}

theorem Witness.complete (w : Witness k x n W b f) : Complete W := by
  change Submodule.span F (lifts W) = target W
  apply le_antisymm
  · exact Submodule.span_le.mpr fun _ h => ⟨Submodule.mem_top,h.1⟩
  rw [← w.full]
  apply sup_le
  · apply Submodule.span_mono
    rintro _ ⟨i,rfl⟩
    exact w.terms i
  exact Submodule.span_mono fun _ h => ⟨h.1.1,h.2⟩

theorem Witness.ranks (w : Witness k x n W b f) :
    let S := Submodule.span F (Set.range (point ∘ f))
    finrank F (S.map (LinearMap.snd F Q Defect)) + k = 12 ∧ finrank F S + k = 28 := by
  have h := projected_ranks w.dim w.full
  have eq : point ∘ f = all4 takeFour ∘ b := funext w.projected
  rwa [← eq,w.vert] at h

theorem Witness.bounds (w : Witness k x n W b f) :
    32 ≤ n + 2*k ∧ n + weight x ≤ 40 := by
  have p := FifthColumn425.pure_bound W
  change finrank F (pure W) ≤ _ at p
  rw [w.vert] at p
  have := w.size
  exact ⟨by omega,capacity f w.distinct x w.allowed⟩

theorem Witness.two (w : Witness 2 x n W b f) (p : x ∈ planes) :
    28 ≤ n ∧ n ≤ 29 ∧ 3 ≤ finrank F (pure W) := by
  obtain ⟨lo,hi⟩ := w.bounds
  have e : weight x = 11 := beq_iff_eq.mp (List.all_eq_true.mp FortyOutput425.counts.2 _ p)
  have := w.size
  omega

theorem exclude (h : Excluded) : FinalSearch425.Fifth := by
  rintro ⟨W,d,v⟩
  obtain ⟨x,p,e⟩ := reduce d v
  exact h _ x p e

theorem necessary (h : Binary425Exact.rank F = 33) : Excluded := by
  rintro k x _ ⟨_,W,_,_,w⟩
  exact Binary425Exact.rank_eq_33_iff.mp h ⟨W,w.dim,w.complete⟩

end FortyReduction425
end
