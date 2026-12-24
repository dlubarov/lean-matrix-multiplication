module
public import Fourteen.Groups
@[expose] public section
namespace Fourteen.Matrix
open Search

def differences (d : TwoPairs) :=
  let t := (d.l &&& d.m) ^^^ (d.u &&& d.v)
  (tones d).map (fun x => t ^^^ x.1)

theorem toggle (a b : Bool) (z : Nat) :
    (if a != b then z else 0) = ((if a then z else 0) ^^^ (if b then z else 0)) := by
  cases a <;> cases b <;> simp

theorem tone_difference {d : TwoPairs} {i j : Tone} (x : i ∈ tones d) (y : j ∈ tones d) :
    i.1 ^^^ j.1 ∈ differences d := by
  simp only [tones,List.mem_flatMap,List.mem_map] at x y
  obtain ⟨a,_,b,_,c,_,e,_,rfl⟩ := x
  obtain ⟨f,_,g,_,h,_,k,_,rfl⟩ := y
  apply List.mem_map.mpr
  refine ⟨_,tone_mem d (a != f) (b != g) (c != h) (e != k),?_⟩
  simp only [TwoPairs.tone,toggle]
  ac_rfl

theorem first_key {d : TwoPairs} {i j k : Tone} (x : i ∈ tones d) (y : j ∈ tones d)
    (z : k ∈ tones d) {l r : Nat} (e : l = i.1 ^^^ j.1) (f : r = i.1 ^^^ k.1)
    (nl : l ≠ 0) (nr : r ≠ 0) (diff : l ≠ r) : idKey l r ∈ firstKeys d := by
  apply List.mem_flatMap.mpr
  refine ⟨l,e.symm ▸ tone_difference x y,List.mem_filterMap.mpr ?_⟩
  exact ⟨r,f.symm ▸ tone_difference x z,by simp [nl,nr,diff]⟩

theorem coarse_key {p : Hints} {i j k : Tone} {c n : Nat}
    (lt : c < 2^n) (x : i ∈ signalAt (signals p n) c)
    (y : j ∈ signalAt (signals p n) c) (z : k ∈ signalAt (signals p n) c)
    {l r : Nat} (e : l = i.1 ^^^ j.1) (f : r = i.1 ^^^ k.1)
    (nl : l ≠ 0) (nr : r ≠ 0) (diff : l ≠ r) : idKey l r ∈ coarse p c := by
  rw [signal_at p lt] at x y z
  unfold coarse
  cases t : p.atC c with
  | none => simp [t] at x
  | some d =>
    simp only [t,Option.map_some,Option.getD_some] at x y z
    exact first_key x y z e f nl nr diff

theorem signed_key {s : SignalTable} {i j k u : Tone} {a b c : Nat}
    (hi : i ∈ signalAt s c) (hj : j ∈ signalAt s (c ^^^ a))
    (hk : k ∈ signalAt s (c ^^^ b)) (hu : u ∈ signalAt s (c ^^^ a ^^^ b))
    (loc : i.1 ^^^ j.1 ^^^ k.1 = u.1) (sg : (!((i.2 != j.2) != k.2)) = u.2) :
    idKey (i.1 ^^^ j.1) (i.1 ^^^ k.1) ∈ signedKeys s a b c := by
  let ys := signalAt s (c ^^^ a ^^^ b)
  let m := marks ys
  let ok := ys.all fun y => m[bitIndex y.1 y.2]?.getD false
  have t : (!ok || m[bitIndex (i.1 ^^^ j.1 ^^^ k.1) (!((i.2 != j.2) != k.2))]?.getD false) = true := by
    rw [loc,sg]
    by_cases e : ok
    · exact Bool.or_eq_true_iff.mpr (Or.inr (List.all_eq_true.mp e _ hu))
    simp [e]
  exact List.mem_flatMap.mpr ⟨i,hi,List.mem_flatMap.mpr ⟨j,hj,List.mem_filterMap.mpr
    ⟨k,hk,ite_eq_left t⟩⟩⟩

theorem sign_needed : ∀ (x y z : F) (i j k u : Bool), x = 0 + asBit i →
    x+y = 0 + asBit j → x+z = 0 + asBit k → x+y+z = 1 + asBit u →
    (!((i != j) != k)) = u := by decide

theorem plane_needed {d : Chart} {n l r : Nat} {x y : F}
    (out : (labeled d 0 + fluct l x) * (labeled d 0 + fluct r y) ∉ space d n none) :
    l ≠ 0 ∧ r ≠ 0 ∧ l ≠ r := by
  simp only [labeled_zero,zero_add] at out
  refine ⟨?_,?_,?_⟩
  · rintro rfl
    rw [fluct,mask_zero,zero_add] at out
    exact out (space_base ((affine _).smul_mem x (fluct_free r y)))
  · rintro rfl
    rw [mul_comm,fluct,mask_zero,zero_add] at out
    exact out (space_base ((affine _).smul_mem y (fluct_free l x)))
  · rintro rfl
    apply out
    have e : fluct l x * fluct l y = (1+x+y) • mask l + offset (x*y) := by
      funext z
      exact (by decide : ∀ p x y : F, (p+x)*(p+y) = (1+x+y)*p+x*y) _ _ _
    rw [e]
    apply space_base
    rw [affine_input]
    exact inputs.add_mem (inputs.smul_mem _ (mask_mem _)) (constant _)
end Fourteen.Matrix
