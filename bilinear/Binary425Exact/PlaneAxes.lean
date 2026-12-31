import Binary425Exact.PlaneCodim

/-!
# Parallel coverage of the two parity equations

Bit `64*a+b` records the equations with coefficient masks `a` and `b`.
We keep all 4,096 ordered pairs, including repeats and zero equations.
A selection can exclude every pair under which its combinations are
all in the private subspace.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option exponentiation.threshold 8192
noncomputable section
namespace PlanePairs425
open Module Projection425 Rectangles425

def full : ℕ := 2^4096-1
def axis (j : ℕ) : ℕ := (full / (2^(2^j)+1)) <<< (2^j)
def first : List ℕ := [axis 6,axis 7,axis 8,axis 9,axis 10,axis 11]
def second : List ℕ := [axis 0,axis 1,axis 2,axis 3,axis 4,axis 5]

def reads (j : ℕ) : List ℕ → ℕ → Bool
  | [],_ => true
  | u::l,a => u.testBit j == a.testBit 0 && reads j l (a >>> 1)

theorem reads_reduce {j a : ℕ} {l : List ℕ} (h : reads j l a = true) (x : ℕ) :
    (reduce l x).testBit j = odd l.length a x := by
  induction l generalizing a x with
  | nil => simp [reduce,odd]
  | cons b l ih =>
    rw [reads,Bool.and_eq_true,beq_iff_eq] at h
    rw [reduce,Nat.testBit_xor,List.length_cons,odd,ih h.2]
    cases x.testBit 0 <;> simp [h.1]

set_option maxHeartbeats 160000000 in
theorem axes : ∀ a b : Fin 64,
    reads (64*a.val+b.val) first a.val = true ∧
    reads (64*a.val+b.val) second b.val = true ∧
    full.testBit (64*a.val+b.val) = true := by decide +kernel

def possibleBits (x : ℕ) := full ^^^ (reduce first x ||| reduce second x)

theorem possibleBits_spec (a b : Fin 64) (x : ℕ) :
    (possibleBits x).testBit (64*a.val+b.val) = true ↔
      odd 6 a.val x = false ∧ odd 6 b.val x = false := by
  obtain ⟨u,v,m⟩ := axes a b
  rw [possibleBits,Nat.testBit_xor,Nat.testBit_or,m,reads_reduce u,reads_reduce v]
  change true ^^ (odd 6 a.val x || odd 6 b.val x) = true ↔ _
  cases odd 6 a.val x <;> cases odd 6 b.val x <;> decide

def Active {s : List Code} (v : Extra s) (l : List ℕ) (i : ℕ) : Prop :=
  ∀ x, (possibleBits x).testBit i = true → linear (reduce l x) ∈ v.core

theorem Extra.active {s : List Code} (v : Extra s) (hi : 14 ≤ rank s)
    {l : List ℕ} (len : l.length = 6) (h : ∀ a ∈ l, Vanishes s (linear a)) :
    ∃ i, full.testBit i = true ∧ Active v l i := by
  obtain ⟨f,u⟩ := v.equations (d := 2) (by omega)
  obtain ⟨a,ha,p⟩ := equation ((LinearMap.proj 0).comp f) l
  obtain ⟨b,hb,q⟩ := equation ((LinearMap.proj 1).comp f) l
  rw [len] at ha hb p q
  let j : Fin 64 := ⟨a,ha⟩
  let k : Fin 64 := ⟨b,hb⟩
  refine ⟨_,(axes j k).2.2,fun x m => u _ (sums h x) ?_⟩
  obtain ⟨d,e⟩ := (possibleBits_spec j k x).mp m
  funext i
  fin_cases i
  · exact (p x).mp d
  · exact (q x).mp e

end PlanePairs425
end
