module

public import Fourteen.Step
public import Fourteen.Certificates

@[expose] public section

namespace Fourteen.Matrix
open Module
def single (u : D) : F →ₗ[F] D where
  toFun r := r • u
  map_add' _ _ := add_smul _ _ _
  map_smul' _ _ := mul_smul _ _ _

def double (u v : D) : (F × F) →ₗ[F] D where
  toFun r := r.1 • u + r.2 • v
  map_add' a b := by simp only [Prod.fst_add,Prod.snd_add,add_smul]; ac_rfl
  map_smul' a b := by simp [smul_add,mul_smul]

def num (v : V) := (v 0).val + 2*(v 1).val + 4*(v 2).val
def label (a : C) := num a.1 + 8*num a.2
def direction (x : Nat) : D :=
  ((x%2 : Nat), ((x/2)%2 : Nat), fun i => (((x >>> (2+i.val))%2 : Nat) : F))

def both := double (direction 1) (direction 2)
def allRows : K := fun _ => true
def initial (a : C) := restrictK allRows a
def narrow (a : C) : Bool := a.1 == 0 || a.2 == 0 || a.1 == a.2
def pivot (a : C) : V := if a.1 != 0 then a.1 else if a.2 != 0 then a.2 else fun i =>
  if i=0 then 1 else 0
def remove (a : C) := single (0,0,pivot a)
def stage (a : C) := if narrow a then rests (initial a) (remove a) else initial a

def verify6 (t : K) (p : Nat) : Bool :=
  let a := direction p
  let b := direction (p >>> 5)
  let c := direction (p >>> 10)
  let e := direction (p >>> 15)
  if p >>> 10 == 0 then
    decide (pays t (single a) ∧ pays (rests t (single a)) both)
  else
    decide (pays t (double b c) ∧ pays (rests t (double b c)) (single e))

def verify8 (t : K) (p : Nat) : Bool :=
  let a := direction p
  let b := direction (p >>> 5)
  if p >>> 10 == 0 then
    decide (pays t (double a b) ∧ pays (rests t (double a b)) both)
  else
    decide (pays t (single a)) && verify6 (rests t (single a)) p

def good (a b : C) : Bool :=
  let t := restrictK (stage a) b
  let p := witness (label a) (label b)
  if narrow a then verify6 t p else verify8 t p

theorem onepay {n : ℕ} {S : Reg Input} {t : K} {a : D}
    (r : Run inputs n S) (g : Gives S t) (p : pays t (single a)) :
    ∃ k U, k + 2 ≤ n ∧ Run inputs k U ∧ Gives U (rests t (single a)) := by
  simpa [Module.finrank_self] using pay r g p

theorem twopay {n : ℕ} {S : Reg Input} {t : K} {a b : D}
    (r : Run inputs n S) (g : Gives S t) (p : pays t (double a b)) :
    ∃ k U, k + 4 ≤ n ∧ Run inputs k U ∧ Gives U (rests t (double a b)) := by
  simpa [Module.finrank_prod,Module.finrank_self] using pay r g p

theorem six {n : ℕ} {S : Reg Input} {t : K} {p : Nat}
    (r : Run inputs n S) (g : Gives S t) (h : verify6 t p = true) : 6 ≤ n := by
  simp only [verify6] at h
  split at h
  · obtain ⟨a,b⟩ := of_decide_eq_true h
    obtain ⟨_,_,x,r',g'⟩ := onepay r g a
    obtain ⟨_,_,y,_⟩ := twopay r' g' b
    omega
  · obtain ⟨a,b⟩ := of_decide_eq_true h
    obtain ⟨_,_,x,r',g'⟩ := twopay r g a
    obtain ⟨_,_,y,_⟩ := onepay r' g' b
    omega

theorem eight {n : ℕ} {S : Reg Input} {t : K} {p : Nat}
    (r : Run inputs n S) (g : Gives S t) (h : verify8 t p = true) : 8 ≤ n := by
  simp only [verify8] at h
  split at h
  · obtain ⟨a,b⟩ := of_decide_eq_true h
    obtain ⟨_,_,x,r',g'⟩ := twopay r g a
    obtain ⟨_,_,y,_⟩ := twopay r' g' b
    omega
  · obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨_,_,x,r',g'⟩ := onepay r g (of_decide_eq_true a)
    have := six r' g' b
    omega

end Fourteen.Matrix
