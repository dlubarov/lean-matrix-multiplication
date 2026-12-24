module
public import Fourteen.KeySound
@[expose] public section
namespace Fourteen.Matrix
open Search

variable {n a b c l r v : Nat} {d : Chart} {h : Hints} {x y z : F}

theorem away_xor {p : Basis} (out : ¬combinations p c) (ok : combinations p a) :
    ¬combinations p (c ^^^ a) := by
  intro e
  exact out (by simpa [Nat.xor_assoc] using combines_xor e ok)

def asWire (d : Chart) (c l : Nat) (x : F) := labeled d c + fluct l x

theorem asWire_add : asWire d a l x + asWire d b r y =
    asWire d (a ^^^ b) (l ^^^ r) (x+y) := by
  rw [asWire,asWire,asWire,add_add_add_comm,labeled_xor,fluct_sum]

theorem active {t : Tone} {ls : List Tone} (e : t ∈ ls) : ls.isEmpty = false := by
  cases ls
  · contradiction
  · rfl

def initialSet (h : Hints) (n : Nat) :=
  (List.range (2^n)).filter fun c => !(signalAt (signals h n) c).isEmpty && !spanned h.p c

/-- Any matching cell uses the same pair of linear parts, and its
label belongs to the group indexed by those two linear parts. -/
theorem Verified.common_key (ok : Verified d n h)
    (ha : a < 2^n) (hb : b < 2^n) (pa : combinations h.p a) (pb : combinations h.p b)
    (hl : l < 4096) (hr : r < 4096)
    (out : asWire d a l x * asWire d b r y ∉ space d n none)
    (hc : c < 2^n) (hv : v < 4096) (ne : ¬combinations h.p c)
    (hit : Match (asWire d c v z) (asWire d a l x) (asWire d b r y))
    {g : Basis} (incl : ∀ t ∈ initialSet h n, (signalAt (signals h n) (t ^^^ a)).isEmpty = false →
        (signalAt (signals h n) (t ^^^ b)).isEmpty = false →
        (signalAt (signals h n) (t ^^^ a ^^^ b)).isEmpty = false →
        (a = 0 → b = 0 → idKey l r ∈ coarse h t) →
        idKey l r ∈ signedKeys (signals h n) a b t → combinations g t) :
    combinations g c := by
  obtain ⟨s0,s1,s2,s3⟩ := hit
  rw [asWire_add] at s1 s2
  rw [asWire_add,asWire_add] at s3
  obtain ⟨i,hi,v0,z0⟩ := ok.signed hc ne hv s0
  obtain ⟨j,hj,v1,z1⟩ := ok.signed (Nat.xor_lt_two_pow hc ha) (away_xor ne pa) (bits12 hv hl) s1
  obtain ⟨k,hk,v2,z2⟩ := ok.signed (Nat.xor_lt_two_pow hc hb) (away_xor ne pb) (bits12 hv hr) s2
  obtain ⟨u,hu,v3,z3⟩ := ok.signed (Nat.xor_lt_two_pow (Nat.xor_lt_two_pow hc ha) hb)
    (away_xor (away_xor ne pa) pb) (bits12 (bits12 hv hl) hr) s3
  have left : l = i.1 ^^^ j.1 := by rw [←v0,←v1,←Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]
  have right : r = i.1 ^^^ k.1 := by rw [←v0,←v2,←Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]
  have pos : i.1 ^^^ j.1 ^^^ k.1 = u.1 := by
    rw [←left,←v2,←v3]
    ac_rfl
  have sg := sign_needed z x y i.2 j.2 k.2 u.2 z0 z1 z2 z3
  have mem : c ∈ initialSet h n :=
    List.mem_filter.mpr ⟨List.mem_range.mpr hc,by simp [active hi]; exact Bool.eq_false_iff.mpr (mt spanned_iff.mp ne)⟩
  apply incl c mem (active hj) (active hk) (active hu)
  · rintro rfl rfl
    rw [Nat.xor_zero] at hj hk
    obtain ⟨nz,nz',different⟩ := plane_needed out
    exact coarse_key hc hi hj hk left right nz nz' different
  · rw [left,right]
    exact signed_key hi hj hk hu pos sg

theorem Verified.bad (ok : Verified d n h) (lt : h.p.length < n) (test : keyChecks n h)
    (u) (hu : u ∈ space d n (some h.p)) (w) (hw : w ∈ space d n (some h.p))
    (out : u*w ∉ space d n none) : ∃ R : Reg Input, space d n (some h.p) ≤ R ∧
      R < space d n none ∧ ∀ q ∈ space d n none, q ∉ space d n (some h.p) → Match q u w → q ∈ R := by
  obtain ⟨a,ha,pa,l,hl,x,rfl⟩ := to_label hu
  obtain ⟨b,hb,pb,r,hr,y,rfl⟩ := to_label hw
  have mem (j) (k : permits (some h.p) j) : j ∈ (points h.p).toList :=
    Array.mem_toList_iff.mpr ((points_correct ..).mpr k)
  have t : matchingKeys n h (signals h n) (initialSet h n) a b :=
    List.all_eq_true.mp (List.all_eq_true.mp test a (mem a pa)) b (mem b pb)
  obtain ⟨g,lg,sub,inc⟩ := group_bound lt t (idKey l r)
  refine ⟨space d n (some g),label_le sub,ok.indep.proper lg,?_⟩
  intro q hq ne m
  obtain ⟨c,hc,_,v,hv,z,rfl⟩ := to_label hq
  apply include_word (b:=some g) hc
  have avoid : ¬combinations h.p c := fun e => ne (include_word (b:=some h.p) hc e)
  exact ok.common_key ha hb pa pb hl hr out hc hv avoid m inc

end Fourteen.Matrix
