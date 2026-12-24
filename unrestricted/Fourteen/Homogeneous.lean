module
public import Fourteen.Translate
@[expose] public section
namespace Fourteen.Matrix
open Search Submodule

/-- Retract the ambient input onto the simultaneous zero locus.
The extra inputs all duplicate the zero point. -/
def zeroCut (b : List Nat) (x : Input) : Input :=
  if b.all (fun r => mask r x == 0) then x else 0

def Hard (b : List Nat) (n : Nat) : Prop := ¬sliced inputs target n (zeroCut b)

variable {b : List Nat} {n r : Nat}
theorem zeroCut_eq {x : Input} (h : ∀ r ∈ b, mask r x = 0) : zeroCut b x = x := by
  have w : b.all (fun r => mask r x == 0) = true :=
    List.all_eq_true.mpr (fun r hr => beq_iff_eq.mpr (h r hr))
  simp [zeroCut,w]

theorem vanishes (h : r ∈ b) : restrictW (zeroCut b) (mask r) = 0 := by
  funext x
  change mask r (zeroCut b x) = 0
  unfold zeroCut
  split
  · rename_i e
    exact eq_of_beq (List.all_eq_true.mp e _ h)
  · exact mask_at_zero _

/-- It suffices to prove a lower bound on any parametrization lying
inside the homogeneous cut. Surjectivity is unnecessary. -/
theorem hard_of_param {X : Type} (g : X → Input) (inside : ∀ x, ∀ r ∈ b, mask r (g x) = 0)
    (hard : ¬Can (inputs.map (restrictW g)) n (target.map (restrictW g))) : Hard b n := by
  rintro ⟨j,hj,S,r,t⟩
  have le := map_mono (f := restrictW g) t
  have run := r.image g
  have e : (restrictW g).comp (restrictW (zeroCut b)) = restrictW g := by
    apply LinearMap.ext
    intro w
    funext x
    exact congrArg w (zeroCut_eq (inside x))
  rw [← map_comp,e] at le run
  exact hard ⟨_,hj,_,run,le⟩

theorem Hard.translate {a : Input} (e : Hard b n) :
    ¬sliced inputs target n (translate a ∘ zeroCut b) :=
  fun g => e ((translate_sliced _ _ _).mp g)

/-- These are ordinary zero restrictions on functions. All required
translates and all later gate substitutions have been separated out. -/
structure CutBounds (h : Tables) : Prop where
  pair : ∀ r t, r < 4096 → t < 4096 → ¬pureForm r →
    h.second r t = 0 → Hard [r,t] 11
  triple : ∀ r t z, r < 4096 → t < 4096 → z < 4096 → ¬pureForm r →
    h.second r t ≠ 0 → h.second r t ≠ 2 → h.third r t z = false → Hard [r,t,z] 10

def dependentPairs (h : Tables) :=
  (List.range 4096).all fun r => h.second r 0 == 0 && h.second r r == 0

theorem CutBounds.prices {h : Tables} (e : CutBounds h) (pairs : dependentPairs h = true) :
    Prices h := by
  have nz (i) (u : ¬pureForm i) : i ≠ 0 := fun d => u (d.symm ▸ (by decide : pureForm 0 = true))
  constructor
  · intro r t hr ht ne fail i
    have d := e.pair _ _ hr ht ne fail
    obtain ⟨a,ha⟩ : ∃ z, mask r z = i := by
      rcases bit_cases i with eq|eq
      · exact ⟨0,(mask_at_zero _).trans eq.symm⟩
      · rw [eq]; exact hit hr (nz _ ne)
    refine ⟨_,?_,(fix_translate (vanishes (b:=[r,t]) (by simp : t ∈ [r,t])) a).constant,
      d.translate⟩
    rw [← ha]
    exact fix_translate (vanishes (by simp)) a
  · intro r t z hr ht hz ne live full fail i j
    have d := e.triple _ _ _ hr ht hz ne live full fail
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp
      (List.all_eq_true.mp pairs r (List.mem_range.mpr hr))
    have nt : t ≠ 0 := by rintro rfl; exact live (eq_of_beq a)
    have diff : r ≠ t := by rintro rfl; exact live (eq_of_beq b)
    obtain ⟨u,ui,uj⟩ := hit_two hr ht (nz _ ne) nt diff i j
    refine ⟨_,?_,?_,(fix_translate (vanishes (b:=[r,t,z]) (by simp : z ∈ [r,t,z])) u).constant,
      d.translate⟩
    · rw [← ui]; exact fix_translate (vanishes (by simp)) u
    · rw [← uj]; exact fix_translate (vanishes (by simp)) u

end Fourteen.Matrix
