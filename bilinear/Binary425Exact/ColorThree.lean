import Binary425Exact.ColorDiagonal

/-!
# Three column spaces cannot fill an eleven-dimensional target

Each of three column maps has a four-dimensional domain. Its
contribution must land in a prescribed row space of dimension at
most five. Each row space also receives one specified vector from
each column. If the contributions filled eleven dimensions, there
would be at most one relation in the twelve-dimensional domain.
The rows receiving a whole column force incompatible relations.
-/

set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace Color425
open Module Projection425

namespace Three

abbrev I := Fin 3

variable {H : Type} [AddCommGroup H] [Module F H]

def sumMap (C : I → X →ₗ[F] H) : (I → X) →ₗ[F] H where
  toFun z := ∑ i, C i (z i)
  map_add' f g := by simp [Finset.sum_add_distrib]
  map_smul' r f := by simp [Finset.smul_sum]

def embed (U : I → Submodule F X) : ((i : I) → U i) →ₗ[F] (I → X) where
  toFun z i := z i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem embed_injective (U : I → Submodule F X) : Function.Injective (embed U) :=
  fun _ _ h => funext fun i => Subtype.ext (congrFun h i)

def allowed (C : I → X →ₗ[F] H) (R : I → Submodule F H) (i : I) := (R i).comap (C i)

def Fills (C : I → X →ₗ[F] H) (R : I → Submodule F H) :=
  Function.Surjective ((sumMap C).comp (embed (allowed C R)))

variable {C : I → X →ₗ[F] H} {R : I → Submodule F H} {a : I → X}

theorem X_dim : finrank F X = 4 := by simp [X]

theorem max_dim (U : Submodule F X) : finrank F U ≤ 4 :=
  U.finrank_le.trans_eq X_dim

theorem full_iff (U : Submodule F X) : finrank F U = 4 ↔ U = ⊤ := by
  constructor
  · intro h
    exact Submodule.eq_of_le_of_finrank_le le_top (by rw [finrank_top,X_dim,h])
  rintro rfl
  rw [finrank_top,X_dim]

def cross (a : I → X) (i j : I) : Submodule F X :=
  if i = j then ⊤ else Submodule.span F {a i}

theorem cross_dim (li : LinearIndependent F a) (i : I) :
    finrank F ((j : I) → cross a i j) = 6 := by
  rw [finrank_pi_fintype]
  have h : finrank F (Submodule.span F {a i}) = 1 := finrank_span_singleton (li.ne_zero i)
  have d (j : I) : finrank F (cross a i j) = if i = j then 4 else 1 := by
    by_cases e : i = j
    · have v : cross a i j = ⊤ := by simp [cross,e]
      rw [v,finrank_top,X_dim,ite_eq_left e]
    have v : cross a i j = Submodule.span F {a i} := by simp [cross,e]
    rw [v,h,ite_eq_right e]
  simp only [d]
  fin_cases i <;> decide

theorem cross_mem (link : ∀ i j, C j (a i) ∈ R i) {i : I}
    (u : allowed C R i = ⊤) (z : (j : I) → cross a i j) :
    sumMap C (embed _ z) ∈ R i := by
  change (∑ j, C j (z j).val) ∈ R i
  apply Submodule.sum_mem
  intro j _
  by_cases e : i = j
  · subst j
    change (z i).val ∈ allowed C R i
    rw [u]
    exact Submodule.mem_top
  have m := (z j).property
  change (z j).val ∈ (if i = j then (⊤ : Submodule F X) else Submodule.span F {a i}) at m
  split at m
  · contradiction
  obtain ⟨r,h⟩ := Submodule.mem_span_singleton.mp m
  change C j (z j).val ∈ R i
  rw [← h,map_smul]
  exact (R i).smul_mem _ (link i j)

theorem relation [FiniteDimensional F H] (li : LinearIndependent F a) (link : ∀ i j, C j (a i) ∈ R i)
    (small : ∀ i, finrank F (R i) ≤ 5) {i : I} (u : allowed C R i = ⊤) :
    ∃ z ∈ (sumMap C).ker, z ≠ 0 ∧ ∀ j, z j ∈ cross a i j := by
  let f := ((sumMap C).comp (embed (cross a i))).codRestrict (R i) (cross_mem link u)
  have m : ¬Function.Injective f := by
    intro o
    have l := LinearMap.finrank_le_finrank_of_injective o
    rw [cross_dim li] at l
    exact (by decide : ¬ 6 ≤ 5) (l.trans (small _))
  rw [Function.Injective] at m
  push Not at m
  obtain ⟨v,w,e,n⟩ := m
  refine ⟨embed _ (v-w),?_,?_,fun j => ((v-w) j).property⟩
  · rw [LinearMap.mem_ker,map_sub,map_sub,sub_eq_zero]
    exact congrArg Subtype.val e
  intro t
  exact n (sub_eq_zero.mp (embed_injective _ (t.trans (map_zero _).symm)))

theorem ker_dim (big : 11 ≤ finrank F H) (f : Fills C R) :
    finrank F (sumMap C).ker ≤ 1 := by
  have g : Function.Surjective (sumMap C) := by
    intro y
    obtain ⟨x,h⟩ := f y
    exact ⟨_,h⟩
  have e := (sumMap C).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr g,finrank_top,finrank_pi_fintype] at e
  simp only [X_dim,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] at e
  omega

theorem only (k : finrank F (sumMap C).ker ≤ 1) {z w : I → X}
    (u : z ∈ (sumMap C).ker) (uz : z ≠ 0) (v : w ∈ (sumMap C).ker) (vz : w ≠ 0) :
    z = w := by
  have sub : Submodule.span F {w} ≤ (sumMap C).ker :=
    Submodule.span_le.mpr (Set.singleton_subset_iff.mpr v)
  have eq := Submodule.eq_of_le_of_finrank_le sub (by rw [finrank_span_singleton vz]; exact k)
  rw [← eq] at u
  obtain ⟨r,rfl⟩ := Submodule.mem_span_singleton.mp u
  rcases (show ∀ r : F, r = 0 ∨ r = 1 by decide) r with rfl|rfl
  · exact (uz (zero_smul _ _)).elim
  exact one_smul _ _

theorem enough [FiniteDimensional F H] (big : 11 ≤ finrank F H) (f : Fills C R) :
    ∃ i, allowed C R i = ⊤ ∧ ∀ j, allowed C R j ≠ ⊤ → ∀ k, k ≠ j → allowed C R k = ⊤ := by
  have h := LinearMap.finrank_le_finrank_of_surjective f
  rw [finrank_pi_fintype,Fin.sum_univ_three] at h
  have q (i : I) := full_iff (allowed C R i)
  have a := max_dim (allowed C R 0)
  have b := max_dim (allowed C R 1)
  have c := max_dim (allowed C R 2)
  have pair (j k : I) (ne : k ≠ j) : allowed C R j = ⊤ ∨ allowed C R k = ⊤ := by
    rw [← q,← q]
    fin_cases j <;> fin_cases k <;> first | exact (ne rfl).elim | (simp only [Fin.zero_eta,Fin.mk_one,Fin.reduceFinMk]; omega)
  have some : ∃ i, allowed C R i = ⊤ := (pair 0 1 (by decide)).elim
    (fun m => ⟨_,m⟩) (fun m => ⟨_,m⟩)
  obtain ⟨i,e⟩ := some
  exact ⟨i,e,fun j m k n => (pair j k n).resolve_left m⟩

theorem cross_zero (li : LinearIndependent F a) {z : I → X} {j : I}
    (u : ∀ i, i ≠ j → z j ∈ cross a i j) : z j = 0 := by
  have s : ∀ j : I, ∃ i k : I, i ≠ j ∧ k ≠ j ∧ i ≠ k := by decide
  obtain ⟨i,k,r,p,n⟩ := s j
  have mem (i : I) (e : i ≠ j) : z j ∈ Submodule.span F {a i} := by
    simpa only [cross,e,↓reduceIte] using u i e
  by_contra ne
  have eq (i : I) (e : i ≠ j) : a i = z j := by
    obtain ⟨b,t⟩ := Submodule.mem_span_singleton.mp (mem i e)
    rcases (show ∀ r : F, r = 0 ∨ r = 1 by decide) b with rfl|rfl
    · rw [zero_smul] at t
      exact (ne t.symm).elim
    rwa [one_smul] at t
  exact n (li.injective ((eq i r).trans (eq k p).symm))

theorem impossible [FiniteDimensional F H] (li : LinearIndependent F a)
    (link : ∀ i j, C j (a i) ∈ R i)
    (small : ∀ i, finrank F (R i) ≤ 5) (big : 11 ≤ finrank F H) : ¬ Fills C R := by
  intro f
  obtain ⟨i,m,others⟩ := enough big f
  obtain ⟨z,p,n,_⟩ := relation li link small m
  have all (j : I) (u : allowed C R j = ⊤) (k : I) : z k ∈ cross a j k := by
    obtain ⟨w,v,r,b⟩ := relation li link small u
    rw [only (ker_dim big f) p n v r]
    exact b k
  have good (j : I) : z j ∈ allowed C R j := by
    by_cases g : allowed C R j = ⊤
    · rw [g]
      exact Submodule.mem_top
    have t : z j = 0 := cross_zero li (fun k ne => all k (others j g k ne) j)
    rw [t]
    exact Submodule.zero_mem _
  let G := (sumMap C).comp (embed (allowed C R))
  let w : (j : I) → allowed C R j := fun j => ⟨z j,good j⟩
  have v : w ∈ G.ker := p
  have wn : w ≠ 0 := fun e => n ((congrArg (embed _) e).trans (map_zero _))
  have pos : 1 ≤ finrank F G.ker := by
    apply Submodule.one_le_finrank_iff.mpr
    intro e
    rw [e,Submodule.mem_bot] at v
    exact wn v
  have dim := G.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr f,finrank_top,finrank_pi_fintype,Fin.sum_univ_three] at dim
  have eq (j : I) : allowed C R j = ⊤ := by
    rw [← full_iff]
    have a := max_dim (allowed C R 0)
    have b := max_dim (allowed C R 1)
    have c := max_dim (allowed C R 2)
    fin_cases j <;> simp only [Fin.zero_eta,Fin.mk_one,Fin.reduceFinMk] <;> omega
  exact n (funext fun j => cross_zero li (fun k _ => all k (eq k) j))

end Three
end Color425
end
