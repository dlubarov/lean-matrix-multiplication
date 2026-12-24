module
public import Fourteen.Compatibility
@[expose] public section
namespace Fourteen.Matrix
open Search Submodule

variable {h : Tables} {s : Three inputs} {S : Reg Input} {x y a b k m n : Nat}

theorem Normal.third (d : Normal s x y a b k) (c : Candidate s)
    (p : Possible S) (sub : s.space ≤ S) (prices : Prices h) (r : Ready x y)
    (pl : plane m n) (l : Form s m) (v : Form s n) (w : Form s (m ^^^ n)) :
    compatibleThird h x y a b k m n := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨pl,?_⟩
  by_cases e : m ≥ 4096
  · simp [e]
  have st : n < m ∧ (m ^^^ n) < n := by simpa [plane] using pl
  apply Bool.or_eq_true_iff.mpr
  right
  apply List.all_eq_true.mpr
  intro i hi
  simp at hi
  rcases hi with hi|hi|hi <;> subst i
  · exact d.compat c p sub prices r l.2 (by omega)
  · exact d.compat c p sub prices r v.2 (by omega)
  · exact d.compat c p sub prices r w.2 (by omega)

theorem exclude_start (e : tables 2 = some h) (prices : Prices h)
    (p : Possible S) (q : Initial S x y) (start : Start h x y) : False := by
  have r := ready p q
  obtain ⟨a,b,k,s,le,c,d⟩ := p.complete q
  obtain ⟨m,n,pl,l,v,w⟩ := plane_forms c
  exact no_triple e x y a b k m n ⟨d.pair c e r start prices,l.1.1,v.1.1,
    l.1.valid d c prices r,v.1.valid d c prices r,w.1.valid d c prices r,
    d.third c p le prices r pl l v w⟩

/-- A contract about the list of orbit representatives only. It makes
no reference to circuits, their costs or the outcome of the search. -/
def Covers (h : Tables) : Prop :=
  ∀ x y, Ready x y → mask x * mask y ∉ inputs → ∃ i, i < h.two.reps.size ∧ i ≠ 0 ∧
    let a := (h.two.reps[i]!)[0]!
    let b := (h.two.reps[i]!)[1]!
    a < 4096 ∧ b < 4096 ∧ ∃ f : Input → Input,
      inputs.map (restrictW f) = inputs ∧ target.map (restrictW f) = target ∧
      restrictW f (mask x * mask y) + mask a * mask b ∈ inputs ∧ mask a * mask b ∉ inputs

theorem excluding_thirteen (e : tables 2 = some h) (prices : Prices h) (cover : Covers h) :
    ¬achievable 13 := by
  intro cost
  obtain ⟨k,hk,S,r,t⟩ := can_target cost
  have p : Possible S := ⟨k,hk,r,t⟩
  obtain ⟨x,y,q⟩ := p.initial
  obtain ⟨i,hi,ne,ha,hb,f,base,goal,rep,out⟩ := cover x y (ready p q) q.out
  let a := (h.two.reps[i]!)[0]!
  let b := (h.two.reps[i]!)[1]!
  have run := r.image f
  rw [base] at run
  have p' : Possible (S.map (restrictW f)) := ⟨_,hk,run,by rw [← goal]; exact map_mono t⟩
  have q' : Initial (S.map (restrictW f)) a b := by
    refine ⟨ha,hb,?_,out⟩
    have g := mem_map_of_mem (f := restrictW f) q.mem
    have t' := (S.map (restrictW f)).add_mem (run.base rep) g
    rw [add_right_comm,twice,zero_add] at t'
    exact t'
  exact exclude_start e prices p' q'
    ⟨⟨i,hi,ne,rfl,rfl⟩,ready_iff.mpr (ready p' q').clean⟩

/-- Reduce the lower bound to restriction costs and orbit coverage.
Both are discharged in Fourteen.Conclusion. -/
theorem exact_of_tables
    (sound : ∀ h, tables 2 = some h → Prices h)
    (covers : ∀ h, tables 2 = some h → Covers h)
    (n : Nat) : achievable n ↔ 14 ≤ n := by
  obtain ⟨h,_,e,_⟩ := checked
  constructor
  · intro c
    by_contra! lt
    exact excluding_thirteen e (sound _ e) (covers _ e) (Can.mono c (by omega))
  · exact fun le => Can.mono upper le
end Fourteen.Matrix
