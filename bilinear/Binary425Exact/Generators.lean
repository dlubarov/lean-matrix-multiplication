import Binary425Exact.Degrees
import Binary425Exact.Interpolation

/-!
# Three of the four directions suffice

For a five-dimensional V with twelve-dimensional expansion W, consider
the three directions 1 - r c, a - r⁷ c, b - r¹¹ c. If these failed to
generate W for infinitely many r, the separating functionals would
interpolate to a polynomial-valued functional F. The leading degrees of
F(cV) force F(W) to be large, while expansion on the kernel forces it
to be small. This avoids any assumption of genericity.
-/

noncomputable section
namespace Generators425
open Binary425.Growth Polynomial Module Finset
open scoped Classical

variable {K E : Type} [Field K] [AddCommGroup E] [Module K E]

def triple (V : Submodule K E) (a b c : E →ₗ[K] E) (r : K) :=
  V.map (LinearMap.id - r • c) ⊔ V.map (a - r^7 • c) ⊔ V.map (b - r^11 • c)

theorem triple_le (V : Submodule K E) (a b c : E →ₗ[K] E) (r : K) :
    triple V a b c r ≤ step V a b c := by
  let W := step V a b c
  have z : V.map c ≤ W := le_sup_right
  have aux (f : E →ₗ[K] E) (k : K) (h : V.map f ≤ W) : V.map (f - k • c) ≤ W := by
    rintro _ ⟨v,m,rfl⟩
    exact W.sub_mem (h ⟨_,m,rfl⟩) (W.smul_mem k (z ⟨_,m,rfl⟩))
  refine sup_le (sup_le (aux _ _ ?_) (aux _ _ ?_)) (aux _ _ ?_)
  · rw [Submodule.map_id]
    exact le_sup_left.trans (le_sup_left.trans le_sup_left)
  · exact le_sup_right.trans (le_sup_left.trans le_sup_left)
  · exact le_sup_right.trans le_sup_left

private theorem separate {V : Submodule K E} {a b c : E →ₗ[K] E} {r : K}
    (bad : triple V a b c r ≠ step V a b c) :
    ∃ φ : Dual K E, (∃ v ∈ V, φ (c v) ≠ 0) ∧ ∀ v ∈ V,
      φ v = r * φ (c v) ∧ φ (a v) = r^7 * φ (c v) ∧ φ (b v) = r^11 * φ (c v) := by
  let W := step V a b c
  let T := triple V a b c r
  have sm : T.comap W.subtype < ⊤ := by
    apply lt_top_iff_ne_top.mpr
    exact fun e => bad (le_antisymm (triple_le V a b c r) (Submodule.comap_subtype_eq_top.mp e))
  obtain ⟨f,nz,ann⟩ := Submodule.exists_le_ker_of_lt_top _ sm
  obtain ⟨φ,e⟩ := LinearMap.exists_extend f
  have vanish (x : E) (h : x ∈ T) : φ x = 0 := by
    let w : W := ⟨x,triple_le V a b c r h⟩
    have m : w ∈ T.comap W.subtype := h
    exact (LinearMap.congr_fun e w).trans (LinearMap.mem_ker.mp (ann m))
  have equations (v : E) (m : v ∈ V) :
      φ v = r * φ (c v) ∧ φ (a v) = r^7 * φ (c v) ∧ φ (b v) = r^11 * φ (c v) := by
    have aux (g : E →ₗ[K] E) (k : K) (h : V.map (g - k • c) ≤ T) :
        φ (g v) = k * φ (c v) := by
      have z := vanish _ (h ⟨v,m,rfl⟩)
      simpa only [LinearMap.sub_apply,LinearMap.smul_apply,map_sub,map_smul,
        smul_eq_mul,sub_eq_zero] using z
    exact ⟨aux LinearMap.id _ (le_sup_left.trans le_sup_left),
      aux _ _ (le_sup_right.trans le_sup_left),aux _ _ le_sup_right⟩
  refine ⟨φ,?_,equations⟩
  by_contra! no
  have all : W ≤ φ.ker := by
    refine sup_le (sup_le (sup_le ?_ ?_) ?_) ?_
    · intro v h
      exact LinearMap.mem_ker.mpr (by rw [(equations v h).1,no v h,mul_zero])
    · rintro _ ⟨v,h,rfl⟩
      exact LinearMap.mem_ker.mpr (by rw [(equations v h).2.1,no v h,mul_zero])
    · rintro _ ⟨v,h,rfl⟩
      exact LinearMap.mem_ker.mpr (by rw [(equations v h).2.2,no v h,mul_zero])
    · rintro _ ⟨v,h,rfl⟩
      exact LinearMap.mem_ker.mpr (no v h)
  apply nz
  rw [← e]
  exact LinearMap.ext fun w => LinearMap.mem_ker.mp (all w.property)

variable [FiniteDimensional K E]

theorem dim_image {G : Type} [AddCommGroup G] [Module K G] (V : Submodule K E)
    (f : E →ₗ[K] G) :
    finrank K (V.map f) + finrank K (V ⊓ f.ker : Submodule K E) = finrank K V := by
  have e : (f.domRestrict V).ker.map V.subtype = V ⊓ f.ker := by
    ext y
    constructor
    · rintro ⟨x,m,rfl⟩
      exact ⟨x.property,m⟩
    exact fun h => ⟨⟨_,h.1⟩,h.2,rfl⟩
  rw [← e,Submodule.finrank_map_subtype_eq,← LinearMap.range_domRestrict,
    LinearMap.finrank_range_add_finrank_ker]

private theorem exclude {V : Submodule K E} {a b c : E →ₗ[K] E}
    (dv : finrank K V = 5) (dw : finrank K (step V a b c) = 12)
    (expands : ∀ U : Submodule K E, U ≤ V → 29 * finrank K U ≤ 14 * finrank K (step U a b c))
    (F : E →ₗ[K] K[X]) (nz : ∃ v ∈ V, F (c v) ≠ 0)
    (eq : ∀ v ∈ V, F v = X^1 * F (c v) ∧ F (a v) = X^7 * F (c v) ∧
      F (b v) = X^11 * F (c v)) : False := by
  let W := step V a b c
  let U := V ⊓ (F.comp c).ker
  let A := V.map (F.comp c)
  let D := W.map F
  have dims : finrank K A + finrank K U = 5 := (dim_image _ _).trans dv
  have dims' : finrank K D + finrank K (W ⊓ F.ker : Submodule K E) = 12 :=
    (dim_image _ _).trans dw
  have pos : 0 < finrank K A := by
    obtain ⟨v,h,n⟩ := nz
    apply finrank_pos_iff.mpr
    exact ⟨⟨⟨F (c v),v,h,rfl⟩,0,fun e => n (congrArg Subtype.val e)⟩⟩
  have big := Degrees425.growth A D pos (by omega) (by
    rintro _ ⟨v,h,rfl⟩ i hi
    obtain ⟨e,f,g⟩ := eq v h
    simp only [Shifts425.row,mem_insert,mem_singleton] at hi
    rcases hi with rfl|rfl|rfl|rfl
    · exact ⟨_,Submodule.mem_sup_right ⟨v,h,rfl⟩,by simp⟩
    · exact ⟨v,Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.mem_sup_left h)),e⟩
    · exact ⟨a v,Submodule.mem_sup_left (Submodule.mem_sup_left
        (Submodule.mem_sup_right ⟨v,h,rfl⟩)),f⟩
    · exact ⟨b v,Submodule.mem_sup_left (Submodule.mem_sup_right ⟨v,h,rfl⟩),g⟩)
  have inner : U ≤ V := inf_le_left
  have mono : step U a b c ≤ W := sup_le_sup (sup_le_sup (sup_le_sup inner
    (Submodule.map_mono inner)) (Submodule.map_mono inner)) (Submodule.map_mono inner)
  have zero (v : E) (h : v ∈ U) : F (c v) = 0 := h.2
  have small : step U a b c ≤ F.ker := by
    refine sup_le (sup_le (sup_le ?_ ?_) ?_) ?_
    · intro v h
      exact LinearMap.mem_ker.mpr (by rw [(eq v h.1).1,zero _ h,mul_zero])
    · rintro _ ⟨v,h,rfl⟩
      exact LinearMap.mem_ker.mpr (by rw [(eq v h.1).2.1,zero _ h,mul_zero])
    · rintro _ ⟨v,h,rfl⟩
      exact LinearMap.mem_ker.mpr (by rw [(eq v h.1).2.2,zero _ h,mul_zero])
    · rintro _ ⟨v,h,rfl⟩
      exact LinearMap.mem_ker.mpr (zero v h)
  have upper := Submodule.finrank_mono (le_inf mono small)
  have lower := expands U inner
  omega

/-- Every infinite set of parameters contains a generating triple. -/
theorem generate {V : Submodule K E} {a b c : E →ₗ[K] E}
    (dv : finrank K V = 5) (dw : finrank K (step V a b c) = 12)
    (expands : ∀ U : Submodule K E, U ≤ V → 29 * finrank K U ≤ 14 * finrank K (step U a b c))
    (s : Set K) (inf : s.Infinite) :
    ∃ r ∈ s, triple V a b c r = step V a b c := by
  by_contra! bad
  let n := finrank K (Fin 11 → Dual K E) + 1
  let pick := Set.Infinite.natEmbedding s inf
  let r : Fin n → K := fun i => (pick i.val).val
  have inj : Function.Injective r := by
    intro i j h
    exact Fin.ext (pick.injective (Subtype.ext h))
  have fail (i : Fin n) := separate (bad (r i) (pick i.val).property)
  choose ψ hψ using fail
  obtain ⟨F,i,nonzero,shift⟩ := Interpolation425.interpolate r inj ψ
    (by rw [Fintype.card_fin]; exact Nat.lt_succ_self _)
  obtain ⟨v,m,z⟩ := (hψ i).1
  refine exclude dv dw expands F ⟨v,m,nonzero _ z⟩ ?_
  intro y hy
  exact ⟨shift _ _ 1 (by decide) (fun j => by simpa using ((hψ j).2 y hy).1),
    shift _ _ 7 (by decide) (fun j => ((hψ j).2 y hy).2.1),
    shift _ _ 11 (by decide) (fun j => ((hψ j).2 y hy).2.2)⟩

end Generators425
end
