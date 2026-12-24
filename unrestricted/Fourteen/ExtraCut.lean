module
public import Fourteen.Thin
@[expose] public section

/-! Restrictions of restrictions. We use these twice, for the second
and third stages of the search. -/
namespace Fourteen.Matrix
open Search Submodule

def freeAt (b : List Nat) := inputs.map (restrictW (zeroCut b))
def aimAt (b : List Nat) := target.map (restrictW (zeroCut b))
def formAt (b : List Nat) (t : Nat) := restrictW (zeroCut b) (mask t)

variable {b : List Nat} {t v m : Nat}

theorem form_mem (b t) : formAt b t ∈ freeAt b := mem_map_of_mem (mask_mem _)
theorem one_mem (b) : 1 ∈ freeAt b := mem_map_of_mem (f := restrictW (zeroCut b)) (constant 1)
theorem form_add (b t v) : formAt b (t ^^^ v) = formAt b t + formAt b v := by
  rw [formAt,mask_xor,map_add]; rfl

theorem form_repr {w : Wire Input} (hw : w ∈ freeAt b) :
    ∃ t < 4096, ∃ c, w = formAt b t + offset c := by
  obtain ⟨u,hu,rfl⟩ := mem_map.mp hw
  obtain ⟨t,ht,c,rfl⟩ := encoding hu
  exact ⟨t,ht,c,rfl⟩

theorem fix_inside {f : Input → Input} (e : ∀ i ∈ b, fixes f i 0) :
    zeroCut b ∘ f = f := by
  funext a
  exact zeroCut_eq (fun i hi => congrFun (e i hi) a)

theorem lift_inside {f : Input → Input} (e : ∀ i ∈ b, fixes f i 0)
    (d : ¬sliced inputs target m f) : ¬sliced (freeAt b) (aimAt b) m f := by
  have z (U : Reg Input) :
      (U.map (restrictW (zeroCut b))).map (restrictW f) = U.map (restrictW f) := by
    rw [← map_comp]
    change U.map (restrictW (zeroCut b ∘ f)) = _
    rw [fix_inside e]
  rw [sliced,freeAt,aimAt,z,z]
  exact d

theorem ban_at (d : Hard (b ++ [t]) m) (nz : formAt b t ≠ 0) (c : F) :
    Forbidden (freeAt b) (aimAt b) m (formAt b t + offset c) := by
  obtain ⟨a,ha,eq⟩ : ∃ a : Input, (∀ i ∈ b, mask i a = 0) ∧ mask t a = c := by
    rcases bit_cases c with rfl|rfl
    · exact ⟨0,fun _ _ => mask_at_zero _,mask_at_zero _⟩
    obtain ⟨z,ne⟩ := Function.ne_iff.mp nz
    exact ⟨zeroCut b z,fun _ h => congrFun (vanishes h) _,(bit_cases _).resolve_left ne⟩
  let f := translate a ∘ zeroCut (b ++ [t])
  have ok : ∀ i ∈ b, fixes f i 0 := by
    intro i hi
    rw [← ha _ hi]
    exact fix_translate (vanishes (by simp [hi])) a
  refine ⟨f,?_,lift_inside ok d.translate⟩
  have r : restrictW f (formAt b t) = offset c := by
    change restrictW (zeroCut b ∘ f) (mask t) = _
    rw [fix_inside ok,← eq]
    exact fix_translate (vanishes (by simp)) _
  rw [map_add,r,show restrictW f (offset c) = offset c from rfl,twice]

/-- A single expensive child precludes a one-gate circuit on the parent. -/
theorem many_at (d : Hard (b ++ [t]) m) (hm : 1 ≤ m) (p q : Nat) :
    ¬ aimAt b ≤ addGate (freeAt b) (formAt b p * formAt b q) := by
  intro le
  have ok : ∀ i ∈ b, fixes (zeroCut (b ++ [t])) i 0 :=
    fun i hi => vanishes (by simp [hi])
  have run := (Run.start.gate (form_mem b p) (form_mem b q)).image (zeroCut (b ++ [t]))
  exact lift_inside ok d ⟨1,hm,_,run,map_mono le⟩

theorem combination_mem {U : Reg Input} {a : List Nat}
    (incl : ∀ i ∈ a, formAt b i ∈ U) (e : combinations a t) : formAt b t ∈ U := by
  induction a generalizing t with
  | nil =>
    rw [show t = 0 from e,formAt,mask_zero,map_zero]
    exact U.zero_mem
  | cons j a ih =>
    have next {u} (k : combinations a u) := ih (fun i hi => incl i (List.mem_cons_of_mem _ hi)) k
    rcases e with k|k
    · exact next k
    · have z := U.add_mem (next k) (incl j (by simp))
      simpa [form_add,add_assoc] using z

theorem thin_at {p q : Nat} (many : ¬ aimAt b ≤ addGate (freeAt b) (formAt b p * formAt b q))
    (obstacle : ∀ v < 4096, ¬ combinations (p::q::b) v → Hard (b ++ [v]) m) :
    Hard b (m+1) := by
  let L := planeSpan (formAt b p) (formAt b q)
  have incl : ∀ i ∈ (p::q::b), formAt b i ∈ L := by
    intro i hi
    simp at hi
    rcases hi with rfl|rfl|e
    · exact old _ _ (newMem _ _)
    · exact newMem _ _
    · rw [formAt,vanishes e]; exact L.zero_mem
  have afford (l) (hl : l ∈ freeAt b) (e : ¬Forbidden (freeAt b) (aimAt b) m l) : l ∈ L := by
    obtain ⟨r,hr,c,rfl⟩ := form_repr hl
    apply L.add_mem
    · by_cases eq : formAt b r = 0
      · rw [eq]; exact L.zero_mem
      by_cases a : combinations (p::q::b) r
      · exact combination_mem incl a
      exact (e (ban_at (obstacle r hr a) eq c)).elim
    · exact old _ _ (old _ _ (mem_span_singleton.mpr ⟨c,by funext; simp [offset]⟩))
  apply thin_plane many (le_refl (m+1))
  · exact fun l hl e => (plane_left (one_mem b) (form_mem b p) (form_mem b q) (afford l hl e)).2.2
  · exact fun l hl e v hv f => plane_products (one_mem b) (form_mem b p) (form_mem b q)
      (afford l hl e) (afford v hv f)

end Fourteen.Matrix
