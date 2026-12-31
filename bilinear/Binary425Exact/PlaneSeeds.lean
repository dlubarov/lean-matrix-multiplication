import Binary425Exact.Planes.Expand10
import Binary425Exact.Planes.Reject10

/-!
# Covering any four marked rectangles by 1,109 representatives

Four positions can be selected in advance, for instance to maximize
the dimension of their combined span. The witnesses transport the
whole arrangement while keeping these four indices marked.
-/

set_option autoImplicit false
noncomputable section
namespace PlanePairs425
open Data Projection425 Rectangles425

variable {I : Focus}

theorem empty {t : Index → Code} (h : Arrangement t) (p : I.keep t) :
    Chosen I (entry level0 0) := by
  exact ⟨t,h,p,by simp [entry,level0]⟩

theorem two {t : Index → Code} (h : Arrangement t) (p : I.keep t) : Hit I level2 6 := by
  obtain ⟨i,m,u⟩ := step1_00_range I 0 (by decide) (by decide) (empty h p)
  change i < 1 at m
  obtain ⟨j,b,v⟩ := step2_00_range I i (Nat.zero_le _) m u
  change j < 8 at b
  by_cases e : j < 6
  · exact ⟨j,e,v⟩
  exact (reject_sound omit2_6_failed _ (by omega) b v.possible).elim

theorem three (q : Hit I level2 6) : Hit I level3 46 := by
  obtain ⟨i,m,u⟩ := q
  obtain ⟨j,b,v⟩ := step3_00_range I i (Nat.zero_le _) m u
  change j < 104 at b
  by_cases e : j < 46
  · exact ⟨j,e,v⟩
  exact (reject_sound omit3_46_failed _ (by omega) b v.possible).elim

theorem extend_four (q : Hit I level3 46) : Reached I level4 := by
  obtain ⟨i,m,u⟩ := q
  by_cases a : i < 5
  · exact step4_00_range I i (by omega) a u
  by_cases b : i < 10
  · exact step4_05_range I i (by omega) b u
  by_cases c : i < 15
  · exact step4_10_range I i (by omega) c u
  by_cases d : i < 20
  · exact step4_15_range I i (by omega) d u
  by_cases e : i < 25
  · exact step4_20_range I i (by omega) e u
  by_cases f : i < 30
  · exact step4_25_range I i (by omega) f u
  by_cases g : i < 35
  · exact step4_30_range I i (by omega) g u
  by_cases j : i < 40
  · exact step4_35_range I i (by omega) j u
  by_cases k : i < 45
  · exact step4_40_range I i (by omega) k u
  exact step4_45_range I i (by omega) m u

theorem prune_four (q : Reached I level4) : Hit I level4 1109 := by
  obtain ⟨i,m,u⟩ := q
  change i < 3654 at m
  by_cases e : i < 1109
  · exact ⟨i,e,u⟩
  have w := u.possible
  exfalso
  by_cases a : i < 1469
  · exact reject_sound omit4_1109_failed _ (by omega) a w
  by_cases b : i < 1829
  · exact reject_sound omit4_1469_failed _ (by omega) b w
  by_cases c : i < 2189
  · exact reject_sound omit4_1829_failed _ (by omega) c w
  by_cases d : i < 2549
  · exact reject_sound omit4_2189_failed _ (by omega) d w
  by_cases f : i < 2909
  · exact reject_sound omit4_2549_failed _ (by omega) f w
  by_cases g : i < 3269
  · exact reject_sound omit4_2909_failed _ (by omega) g w
  by_cases j : i < 3629
  · exact reject_sound omit4_3269_failed _ (by omega) j w
  exact reject_sound omit4_3629_failed _ (by omega) m w

theorem cover {t : Index → Code} (h : Arrangement t) (p : I.keep t) :
    Hit I level4 1109 :=
  prune_four (extend_four (three (two h p)))

def initial : Focus where
  pick i := i.castLE (by decide)
  unique := fun _ _ e => Fin.ext (congrArg (fun j : Index => j.val) e)
  keep _ := True
  stable := fun _ _ _ _ => trivial

def Seeds : Prop := ∀ i < 1109, ¬ Possible (entry level4 i)

theorem seeds_iff : NoEight ↔ Seeds := by
  rw [noEight_iff]
  constructor
  · exact fun h _ _ ⟨t,k,_⟩ => h ⟨t,k⟩
  rintro e ⟨t,h⟩
  obtain ⟨i,b,u⟩ := cover (I := initial) h trivial
  exact e i b u.possible

end PlanePairs425
end
