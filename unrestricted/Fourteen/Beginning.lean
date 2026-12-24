module

public import Fourteen.Sparse

@[expose] public section

/-! Circuit-independent reduction to a search on three gates. -/
namespace Fourteen
open Submodule Module

variable {X : Type}
def addGate (B : Reg X) (p : Wire X) := B ⊔ F ∙ p
theorem old (B : Reg X) (p : Wire X) : B ≤ addGate B p := le_sup_left
theorem newMem (B : Reg X) (p : Wire X) : p ∈ addGate B p :=
  mem_sup_right (mem_span_singleton_self _)

variable {B S T : Reg X} {n : ℕ} {p q r : Wire X}

theorem extend_space (h : B ≤ S) (hp : p ∈ S) : addGate B p ≤ S :=
  sup_le h ((span_singleton_le_iff_mem ..).mpr hp)

theorem twoWires (h : r ∈ addGate (addGate B p) q) :
    ∃ l ∈ B, ∃ e f : F, r = (l + e • p) + f • q := by
  obtain ⟨a,ha,b,hb,he⟩ := mem_sup.mp h
  obtain ⟨x,hx,y,hy,hxy⟩ := mem_sup.mp ha
  obtain ⟨e,hp⟩ := mem_span_singleton.mp hy
  obtain ⟨f,hq⟩ := mem_span_singleton.mp hb
  exact ⟨x,hx,e,f,by rw [hp,hq,hxy,he]⟩

structure Three (B : Reg X) where
  x : Wire X
  y : Wire X
  v : Wire X
  c : Wire X
  u : Wire X
  w : Wire X
  hx : x ∈ B
  hy : y ∈ B
  hv : v ∈ addGate B (x*y)
  hc : c ∈ B
  hu : u ∈ addGate (addGate B (x*y)) (c*v)
  hw : w ∈ addGate (addGate B (x*y)) (c*v)
  first : x*y ∉ B
  second : c*v ∉ addGate B (x*y)
  third : u*w ∉ addGate (addGate B (x*y)) (c*v)

namespace Three
def g (s : Three B) := s.x*s.y
def h (s : Three B) := s.c*s.v
def k (s : Three B) := s.u*s.w
def two (s : Three B) := addGate (addGate B s.g) s.h
def space (s : Three B) := addGate s.two s.k

theorem realize (s : Three B) : Run B 3 s.space :=
  ((Run.start.gate s.hx s.hy).gate ((old B s.g) s.hc) s.hv).gate s.hu s.hw

theorem oneLe (s : Three B) : addGate B s.g ≤ s.two := old _ _
theorem twoLe (s : Three B) : s.two ≤ s.space := old _ _
theorem dimTwo [Finite X] (s : Three B) : finrank F B + 2 ≤ finrank F s.two :=
  Nat.succ_le_succ (grow s.first) |>.trans (grow s.second)

theorem dimThree [Finite X] (s : Three B) : finrank F B + 3 ≤ finrank F s.space :=
  Nat.succ_le_succ s.dimTwo |>.trans (grow s.third)
end Three

theorem Run.beginning [Finite X] (h : Run B n S) (ht : T ≤ S)
    (ht3 : finrank F B + 3 ≤ finrank F T) : ∃ s : Three B, s.space ≤ S := by
  have big : ∀ {k U}, Run B k U → k ≤ 2 → ¬ S ≤ U := by
    intro k U r e le
    have a := finrank_mono (ht.trans le)
    have b := r.dimension
    omega
  obtain ⟨x,hx,y,hy,hg,h1⟩ := h.escape le_rfl (big .start (by decide))
  have g := extend_space h.base hg
  have r := Run.start.gate hx hy
  obtain ⟨c,hc,v,hv,hh,h2⟩ := h.escapeOne g (big r (by decide))
  have gh := extend_space g hh
  obtain ⟨u,hu,w,hw,hk,h3⟩ := h.escape ((old B (x*y)).trans (old _ (c*v)))
    (big (r.gate ((old B (x*y)) hc) hv) (by decide))
  exact ⟨⟨x,y,v,c,u,w,hx,hy,hv,hc,hu,hw,h1,h2,h3⟩, extend_space gh hk⟩

/-- Dependence of a product on the free functions after restriction. -/
def Falls (B : Reg X) (f : X → X) (p : Wire X) : Prop :=
  restrictW f p ∈ B.map (restrictW f)

theorem falls_extend {U : Reg X} {f : X → X} (h : U.map (restrictW f) ≤ B.map (restrictW f))
    (e : Falls B f p) : (addGate U p).map (restrictW f) ≤ B.map (restrictW f) := by
  unfold addGate
  rw [Submodule.map_sup,map_span,Set.image_singleton]
  exact sup_le h ((span_singleton_le_iff_mem ..).mpr e)

def sliced (B T : Reg X) (n : ℕ) (f : X → X) :=
  Can (B.map (restrictW f)) n (T.map (restrictW f))

/-- These filtering conditions apply simultaneously to all affine slices. -/
structure Survives (T : Reg X) (s : Three B) : Prop where
  first : ∀ f, Falls B f s.g → sliced B T 12 f
  second : ∀ f, Falls B f s.g → Falls B f s.h → sliced B T 11 f
  third : ∀ f, Falls B f s.g → Falls B f s.h → Falls B f s.k → sliced B T 10 f
  alternate : ∀ f, Falls B f s.g → Falls B f s.k → sliced B T 11 f
  other : ∀ f, Falls B f s.h → Falls B f s.k → sliced B T 11 f

theorem Run.survives [Finite X] (hS : Run B n S) (ht : T ≤ S) (budget : n ≤ 13)
    {s : Three B} (hs : s.space ≤ S) : Survives T s := by
  have h2 := s.twoLe.trans hs
  have h1 := s.oneLe.trans h2
  have h3 := hs (newMem s.two s.k)
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro f a
    exact hS.save ht h1 f (falls_extend le_rfl a) (grow s.first) budget
  · intro f a b
    exact hS.save ht h2 f (falls_extend (falls_extend le_rfl a) b) s.dimTwo budget
  · intro f a b c
    exact hS.save ht hs f (falls_extend (falls_extend (falls_extend le_rfl a) b) c)
      s.dimThree budget
  · intro f a c
    have e : s.k ∉ addGate B s.g := fun m => s.third (s.oneLe m)
    exact hS.save (d := 2) ht (extend_space h1 h3) f (falls_extend (falls_extend le_rfl a) c)
      (Nat.succ_le_succ (grow s.first) |>.trans (grow e)) budget
  · intro f b c
    have h' : addGate B s.h ≤ s.two := extend_space
      ((old B s.g).trans s.oneLe) (newMem _ _)
    have e : s.k ∉ addGate B s.h := fun m => s.third (h' m)
    have e' : s.h ∉ B := fun m => s.second ((old B s.g) m)
    exact hS.save (d := 2) ht (extend_space (h'.trans h2) h3) f (falls_extend (falls_extend le_rfl b) c)
      (Nat.succ_le_succ (grow e') |>.trans (grow e)) budget

theorem Can.survivor [Finite X] (h : Can B 13 T)
    (ht3 : finrank F B + 3 ≤ finrank F T) : ∃ s : Three B, Survives T s := by
  obtain ⟨n,budget,S,hS,ht⟩ := h
  obtain ⟨s,hs⟩ := hS.beginning ht ht3
  exact ⟨s,hS.survives ht budget hs⟩

end Fourteen
