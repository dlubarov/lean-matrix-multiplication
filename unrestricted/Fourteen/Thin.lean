module
public import Fourteen.PairBounds
@[expose] public section

namespace Fourteen
open Submodule
variable {X : Type} {B S T : Reg X} {p : Wire X} {m n : Nat}

/-- No target membership premise for the product p is needed. The
first ordinary gate forces its membership in the circuit span. -/
theorem thin_plane [Finite X] (hT : ¬ T ≤ addGate B p)
    (budget : n ≤ m+1) (factor : ∀ l ∈ B, ¬Forbidden B T m l → l*p ∈ addGate B p)
    (pair : ∀ l ∈ B, ¬Forbidden B T m l →
       ∀ u ∈ B, ¬Forbidden B T m u → l*u ∈ addGate B p) : ¬Can B n T := by
  rintro ⟨k,hk,W,r,t⟩
  obtain ⟨a,ha,b,hb,g,e⟩ := r.escape le_rfl (fun le => hT ((t.trans le).trans (old B p)))
  obtain ⟨l,j,_⟩ := r.plane t (hk.trans budget) ha hb g e
  have hp : p ∈ W := by
    rcases split_span (pair a ha l b hb j) with h|h
    · exact (e h).elim
    · simpa [← add_assoc] using W.add_mem g (r.base h)
  have reduce (u) (h : ¬Forbidden B (addGate T p) m u) : ¬Forbidden B T m u := by
    rintro ⟨f,z,hard⟩
    apply h
    refine ⟨f,z,?_⟩
    rintro ⟨j,le,U,run,tt⟩
    exact hard ⟨j,le,U,run,(map_mono (old T p)).trans tt⟩
  exact sparse_one (newMem T p) (fun le => hT ((old T p).trans le)) budget
    (fun u hu bad => factor _ hu (reduce _ bad))
    (fun u hu bad v hv bad' => pair _ hu (reduce _ bad) _ hv (reduce _ bad'))
    ⟨k,hk,W,r,extend_space t hp⟩

def planeSpan (u v : Wire X) := addGate (addGate (F ∙ (1 : Wire X)) u) v

variable {u v : Wire X}

theorem plane_le (h1 : 1 ∈ B) (hu : u ∈ B) (hv : v ∈ B) :
    planeSpan u v ≤ B :=
  extend_space (extend_space ((span_singleton_le_iff_mem ..).mpr h1) hu) hv

theorem plane_left (_h1 : 1 ∈ B) (hu : u ∈ B) (hv : v ∈ B)
    {l : Wire X} (e : l ∈ planeSpan u v) :
    l*u ∈ addGate B (u*v) ∧ l*v ∈ addGate B (u*v) ∧ l*(u*v) ∈ addGate B (u*v) := by
  let U := addGate B (u*v)
  have step {x : Wire X} (hx : x ∈ U) (a : u*x ∈ U) (b : v*x ∈ U) : l*x ∈ U := by
    obtain ⟨z,hz,i,j,rfl⟩ := twoWires e
    obtain ⟨c,rfl⟩ := mem_span_singleton.mp hz
    simp only [add_mul,smul_mul_assoc,one_mul]
    exact U.add_mem (U.add_mem (U.smul_mem _ hx) (U.smul_mem _ a)) (U.smul_mem _ b)
  have g : u*v ∈ U := newMem _ _
  exact ⟨step (old B _ hu) (by rw [square]; exact old B _ hu) (by rwa [mul_comm]),
    step (old B _ hv) g (by rw [square]; exact old B _ hv),
    step g (by rwa [← mul_assoc,square]) (by rwa [mul_left_comm,square])⟩

theorem plane_products (h1 : 1 ∈ B) (hu : u ∈ B) (hv : v ∈ B)
    {l w : Wire X} (e : l ∈ planeSpan u v) (d : w ∈ planeSpan u v) :
    l*w ∈ addGate B (u*v) := by
  obtain ⟨z,hz,i,j,rfl⟩ := twoWires d
  obtain ⟨c,rfl⟩ := mem_span_singleton.mp hz
  let U := addGate B (u*v)
  have t := plane_left h1 hu hv e
  simp only [mul_add,mul_smul_comm,mul_one]
  exact U.add_mem (U.add_mem (U.smul_mem _ (old _ _ (plane_le h1 hu hv e))) (U.smul_mem _ t.1))
    (U.smul_mem _ t.2.1)

end Fourteen
