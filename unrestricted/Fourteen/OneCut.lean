module
public import Fourteen.Thin
@[expose] public section
namespace Fourteen.Matrix
open Search Submodule

def freeOn (x : Nat) := inputs.map (restrictW (zeroCut [x]))
def aim (x : Nat) := target.map (restrictW (zeroCut [x]))
def onCut (x t : Nat) := restrictW (zeroCut [x]) (mask t)
theorem on_mem (x t) : onCut x t ∈ freeOn x := mem_map_of_mem (mask_mem _)
theorem on_one (x) : 1 ∈ freeOn x := mem_map_of_mem (f := restrictW (zeroCut [x]))
  (constant 1)

variable {x t y z : Nat}
theorem lift_hard {f : Input → Input} (fixed : fixes f x 0)
    (hard : ¬sliced inputs target 10 f) : ¬sliced (freeOn x) (aim x) 10 f := by
  have eq : zeroCut [x] ∘ f = f := by
    funext a
    apply zeroCut_eq
    intro i hi
    rw [List.mem_singleton.mp hi]
    exact congrFun fixed a
  have e (W : Reg Input) :
      (W.map (restrictW (zeroCut [x]))).map (restrictW f) = W.map (restrictW f) := by
    rw [← map_comp]
    change W.map (restrictW (zeroCut [x] ∘ f)) = _
    rw [eq]
  rw [sliced,freeOn,aim,e,e]
  exact hard

theorem ban_next (hx : x < 4096) (ht : t < 4096) (nx : x ≠ 0) (nt : t ≠ 0) (ne : x ≠ t)
    (d : Hard [x,t] 10) (c : F) :
    Forbidden (freeOn x) (aim x) 10 (onCut x t + offset c) := by
  obtain ⟨a,e,f⟩ := hit_two hx ht nx nt ne 0 c
  let g := translate a ∘ zeroCut [x,t]
  have u : fixes g x 0 := by rw [← e]; exact fix_translate (vanishes (by simp)) _
  have v : fixes g t c := by rw [← f]; exact fix_translate (vanishes (by simp)) _
  refine ⟨g,?_,lift_hard u d.translate⟩
  have eq : restrictW g (onCut x t) = offset c := by
    funext i
    have w : zeroCut [x] (g i) = g i := zeroCut_eq (by
      intro j hj; rw [List.mem_singleton.mp hj]; exact congrFun u _)
    change mask t (zeroCut [x] (g i)) = _
    rw [w]
    exact congrFun v _
  rw [map_add,eq,show restrictW g (offset c) = offset c from rfl,twice]

theorem contained_mem (p : contained x y z t) : onCut x t ∈ planeSpan (onCut x y) (onCut x z) := by
  let L := planeSpan (onCut x y) (onCut x z)
  have u : onCut x y ∈ L := old _ _ (newMem _ _)
  have v : onCut x z ∈ L := newMem _ _
  have w : onCut x x ∈ L := by
    rw [onCut,vanishes (by simp : x ∈ [x])]; exact zero_mem _
  have add (a b) : onCut x a ∈ L → onCut x b ∈ L → onCut x (a ^^^ b) ∈ L := by
    rw [onCut,onCut,onCut,mask_xor,map_add]
    exact fun i j => L.add_mem i j
  simp [contained] at p
  change onCut x t ∈ L
  have zero : onCut x 0 ∈ L := by rw [onCut,mask_zero,map_zero]; exact zero_mem _
  rcases p with h|h|h|h|h|h|h|h <;> subst t
  · exact zero
  · exact w
  · exact u
  · exact add _ _ u w
  · exact v
  · exact add _ _ v w
  · exact add _ _ u v
  · exact add _ _ (add _ _ u v) w

theorem cutPlane {h : Tables} (hx : x < 4096) (nx : x ≠ 0)
    (hard : ∀ t, t < 4096 → t ≠ 0 → x ≠ t → h.second x t ≠ 2 → Hard [x,t] 10)
    (thin : ∀ t ∈ exceptional h x, contained x y z t = true)
    (u) (hu : u ∈ freeOn x) (allow : ¬Forbidden (freeOn x) (aim x) 10 u) :
    u ∈ planeSpan (onCut x y) (onCut x z) := by
  obtain ⟨w,hw,rfl⟩ := mem_map.mp hu
  obtain ⟨t,ht,c,rfl⟩ := encoding hw
  rw [map_add,show restrictW (zeroCut [x]) (offset c) = offset c from rfl] at allow ⊢
  apply add_mem
  · apply contained_mem
    by_cases e : t = 0
    · simp [contained,e]
    by_cases g : x = t
    · simp [contained,g]
    by_cases b : h.second x t = 2
    · exact thin t (List.mem_filter.mpr ⟨List.mem_range.mpr ht,beq_iff_eq.mpr b⟩)
    · exact (allow (ban_next hx ht nx e g (hard _ ht e g b) c)).elim
  · apply (old _ _)
    apply (old _ _)
    exact mem_span_singleton.mpr ⟨c,by funext; simp [offset]⟩


theorem one_cut {h : Tables} (hx : x < 4096) (pure : ¬pureForm x)
    (hard : ∀ t, t < 4096 → t ≠ 0 → x ≠ t → h.second x t ≠ 2 → Hard [x,t] 10)
    (all : thinAll h = true) : Hard [x] 11 := by
  have nx : x ≠ 0 := by rintro rfl; exact pure (by decide)
  have tr := List.all_eq_true.mp all x (List.mem_range.mpr hx)
  unfold thin at tr
  rw [ite_eq_right pure] at tr
  obtain ⟨plane,witness⟩ := Bool.and_eq_true_iff.mp tr
  let y := (exceptional h x).headD 0
  let z := ((exceptional h x).find? fun t => !contained x y 0 t).getD 0
  have afford := cutPlane (y:=y) (z:=z) hx nx hard (List.all_eq_true.mp plane)
  have a := on_mem x y
  have b := on_mem x z
  have c := on_one x
  apply thin_plane (B:=freeOn x) (T:=aim x) (p:=onCut x y*onCut x z) (m:=10)
  · intro le
    obtain ⟨t,ht,good⟩ := List.any_eq_true.mp witness
    have small : t < 4096 ∧ t ≠ 0 := by
      simp at ht
      rcases ht with d|d|d|d <;> subst t <;> decide
    simp only [Bool.and_eq_true_iff,bne_iff_ne] at good
    have d := hard t small.1 small.2 (Ne.symm good.1) good.2
    have kill : fixes (zeroCut [x,t]) x 0 := vanishes (by simp)
    have run := (Run.start.gate a b).image (zeroCut [x,t])
    exact lift_hard kill d ⟨1,by decide,_,run,map_mono le⟩
  · decide
  · exact fun l hl u => (plane_left c a b (afford l hl u)).2.2
  · exact fun l hl u r hr v => plane_products c a b (afford l hl u) (afford r hr v)
end Fourteen.Matrix
