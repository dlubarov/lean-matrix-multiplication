import Binary425Exact.TargetBits

/-!
# Every possible solution in the scaled case reaches the 105 shapes

The finite list is computed in Lean. Its coverage proof uses only
elementary changes of binary bases, not the output of the external search.
-/

set_option autoImplicit false
noncomputable section
namespace Coverage425
open Binary425 ShapeOrbit425 Shapes425 MinimumShape425 RowReduction425 Catalog425
open Packing425 TargetBits425

variable {S : Shape}

theorem lower_ok (s : low S) : lower (encode (S 3)) := by
  obtain ⟨h,k⟩ := bottom_order s
  rw [digit_add] at k
  exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true h,decide_eq_true k⟩

theorem option_ok (s : reduced S) (i : Fin 3) {u v : Pair}
    (h : multiple (act (encode (S i.castSucc)) u))
    (k : multiple (act (encode (S i.castSucc)) v)) :
    encode (S i.castSucc) ∈ options (encode (S 3)) u v := by
  apply List.mem_filter.mpr
  refine ⟨List.mem_filter.mpr ⟨mem_encode _,?_⟩,?_⟩
  · obtain ⟨a,b⟩ := RowReduction425.clean s i
    simp [Catalog425.clean,encode,clean_digit,a,b]
  · simp only [h,k,Bool.true_and,decide_eq_true_eq,← encode_add,← encode_clear]
    exact against_bottom s i

theorem pair_ok (s : reduced S) (i j : Fin 3) (n : i ≠ j) :
    compatible (encode (S i.castSucc)) (encode (S j.castSucc)) := by
  rw [compatible,← encode_add,← encode_add]
  exact Bool.and_eq_true_iff.mpr
    ⟨decide_eq_true (against_top s i j n),decide_eq_true (against_top s j i (Ne.symm n))⟩

theorem covered (s : canonical S) : key S ∈ catalog := by
  obtain ⟨h,k⟩ := (Possible.data s.1.1.1.1.1).1
  obtain ⟨u,hu,e,f⟩ := witness h
  obtain ⟨v,hv,g,l⟩ := witness k
  obtain ⟨ab,bc⟩ := sorted s
  have r (i) := option_ok s.1.1 i (f i) (l i)
  apply mem_catalog (mem_encode _) (lower_ok s.1.1.1) hu hv (e.trans bits_beta) (g.trans bits_X_beta)
  exact mem_triples (r 0) (r 1) (r 2)
    (Bool.and_eq_true_iff.mpr ⟨decide_eq_true ab,pair_ok s.1.1 0 1 (by decide)⟩)
    (Bool.and_eq_true_iff.mpr ⟨decide_eq_true bc,pair_ok s.1.1 1 2 (by decide)⟩)
    (pair_ok s.1.1 0 2 (by decide))

/-- The fourth exclusion needs just 105 shapes and 31 · 30 ordered multiplier pairs. -/
def Excluded : Prop :=
  ∀ k ∈ catalog, ∀ c d : X5, c ≠ 0 → d ≠ 0 → c ≠ d → ¬ success (decode k) c d

theorem exclude_scaled (exclude : Excluded) : Reduction425.NoScaled := by
  by_contra fail
  obtain ⟨S,s⟩ := MinimumShape425.choose (start fail)
  obtain ⟨_,c,d,nc,nd,ne,ok⟩ := Possible.data s.1.1.1.1.1
  apply exclude _ (covered s) c d nc nd ne
  rwa [decode_key]

theorem necessary (eq : Binary425Exact.rank F = 33) : Excluded :=
  fun k _ c d _ _ _ => FiniteReduction425.no_success eq (decode k) c d

theorem rank_eq_33_iff (eight : Projection425.NoEight)
    (seven : Projection425.NoSmallThirteen) (six : Projection425.NoDirectFourteen) :
    Binary425Exact.rank F = 33 ↔ Excluded :=
  ⟨necessary,fun exclude => (Reduction425.rank_eq_33_iff eight seven six).mpr (exclude_scaled exclude)⟩

theorem exact_ranks (eight : Projection425.NoEight)
    (seven : Projection425.NoSmallThirteen) (six : Projection425.NoDirectFourteen)
    (scaled : Excluded) :
    Binary425Exact.rank F = 33 ∧ Binary425Exact.rank ℤ = 33 :=
  Reduction425.exact_ranks eight seven six (exclude_scaled scaled)

end Coverage425
end
