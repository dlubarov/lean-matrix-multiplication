module

public import Fourteen.Beginning

@[expose] public section

/-! Eliminate a space of variables on which the outputs are affine.
This is the substitution argument of Obuchi, in terms of differences. -/
namespace Fourteen
open Module Submodule
variable {X D : Type} [AddCommGroup X] [Module F X] [AddCommGroup D] [Module F D]

def delta (w : Wire X) (v x : X) : F := w (x+v) + w x
def ConstDiff (w : Wire X) (v : X) := ∀ x, delta w v x = delta w v 0
def flatOn (S : Reg X) (d : D →ₗ[F] X) :=
  ∀ w ∈ S, ∀ v, ConstDiff w (d v)
def preserve (w : Wire X) (d : D →ₗ[F] X) := ∀ v x, w (x+d v) = w x

/-- Each nonzero direction is witnessed by an available function
whose difference is invariant under the other substitutions. -/
def Separated (S : Reg X) (d : D →ₗ[F] X) :=
  ∀ v : D, v ≠ 0 → ∃ w ∈ S, ¬ConstDiff w (d v) ∧ preserve (delta w (d v)) d

theorem bit_twice (x : F) : x+x=0 := (by decide : ∀ x : F, x+x=0) _
omit [Module F X] in
theorem delta_zero (w : Wire X) (v : X) : delta w v 0 = w v + w 0 := by
  simp [delta]

/-- A nonlinear input change making one chosen AND input zero. -/
def squash (a : Wire X) (v : X) : X → X :=
  fun x => x + a x • v

theorem squash_value {a w : Wire X} {v : X} (e : ConstDiff w v) :
    restrictW (squash a v) w = w + (delta w v 0) • a := by
  funext x
  change w (x + a x • v) = w x + delta w v 0 * a x
  rw [← e x]
  rcases bit_cases (a x) with h | h
  · simp [h]
  · rw [h,one_smul,mul_one]
    unfold delta
    exact (by decide : ∀ x y : F, y=x+(y+x)) _ _

variable {B S U : Reg X} {n : ℕ} {d : D →ₗ[F] X}

theorem squash_gate {a b : Wire X} (h : flatOn U d) (ha : a ∈ U)
    (v : D) (e : delta a (d v) 0 = 1) :
    ∀ w ∈ addGate U (a*b), restrictW (squash a (d v)) w ∈ U := by
  have z : restrictW (squash a (d v)) a = 0 := by
    rw [squash_value (h _ ha v),e,one_smul,twice]
  have kill : restrictW (squash a (d v)) (a*b) = 0 := by
    change restrictW (squash a (d v)) a * restrictW (squash a (d v)) b = 0
    rw [z,zero_mul]
  intro w hw
  have aux (u : Wire X) (hu : u ∈ U) : restrictW (squash a (d v)) u ∈ U := by
    rw [squash_value (h _ hu v)]
    exact U.add_mem hu (U.smul_mem _ ha)
  rcases split_span hw with t | t
  · exact aux _ t
  · simpa only [map_add,kill,add_zero] using aux _ t

theorem flat_adjoin {a b : Wire X} (h : flatOn U d) (ha : a ∈ U) (hb : b ∈ U)
    (ea : ∀ v, delta a (d v) 0 ≠ 1) (eb : ∀ v, delta b (d v) 0 ≠ 1) :
    flatOn (addGate U (a*b)) d := by
  intro w hw v x
  have inv (g : Wire X) (hg : g ∈ U) (e : delta g (d v) 0 ≠ 1) (y : X) :
      g (y + d v) = g y := by
    have h0 := (bit_cases _).resolve_right e
    have z := (h _ hg v y).trans h0
    exact (by decide : ∀ a b : F, a+b=0 → a=b) _ _ z
  rcases split_span hw with t | t
  · exact h _ t v x
  · have z := h _ t v x
    simp only [delta, Pi.add_apply, Pi.mul_apply,inv a ha (ea v), inv b hb (eb v)] at z
    exact (by decide : ∀ a b c d x y : F, a+x+(b+x)=c+y+(d+y) → a+b=c+d)
      _ _ _ _ _ _ z

/-- Find the earliest gate with a variable difference. Its predecessors
absorb the substitution for free, and every later gate just follows it. -/
theorem Run.squash (r : Run B n S) (hB : flatOn B d) (hS : ¬flatOn S d) :
    ∃ (a : Wire X) (v : D) (k : ℕ) (S' : Reg X),
    (∀ u, ConstDiff a (d u)) ∧ delta a (d v) 0 = 1 ∧ k < n ∧ Run B k S' ∧
    ∀ g ∈ S, restrictW (Fourteen.squash a (d v)) g ∈ S' := by
  induction r with
  | start => exact (hS hB).elim
  | @gate n U a b h ha hb ih =>
    by_cases e : flatOn U d
    · by_cases l : ∃ v, delta a (d v) 0 = 1
      · obtain ⟨v,hv⟩ := l
        exact ⟨a,v,n,U,e _ ha,hv,Nat.lt_succ_self _,h,squash_gate e ha v hv⟩
      · by_cases j : ∃ v, delta b (d v) 0 = 1
        · obtain ⟨v,hv⟩ := j
          refine ⟨b,v,n,U,e _ hb,hv,Nat.lt_succ_self _,h,?_⟩
          rw [mul_comm a b]
          exact squash_gate e hb v hv
        · exact (hS (flat_adjoin e ha hb (not_exists.mp l) (not_exists.mp j))).elim
    · obtain ⟨p,v,k,W,hp,hv,hk,hw,f⟩ := ih e
      let R := restrictW (Fourteen.squash p (d v))
      refine ⟨p,v,k+1,_,hp,hv, Nat.succ_lt_succ hk,hw.gate (f _ ha) (f _ hb),?_⟩
      intro g hg
      obtain ⟨u,hu,w,ht,rfl⟩ := mem_sup.mp hg
      obtain ⟨c,rfl⟩ := mem_span_singleton.mp ht
      rw [map_add,map_smul]
      exact add_mem_sup (f _ hu) (Submodule.smul_mem _ c
        (mem_span_singleton_self (R := F) (R a * R b)))


def derivative (a : Wire X) (d : D →ₗ[F] X) (ha : ∀ u, ConstDiff a (d u)) :
    D →ₗ[F] F where
  toFun u := delta a (d u) 0
  map_add' u v := by
    have h := ha v (d u)
    simp only [delta,zero_add] at h ⊢
    rw [map_add]
    exact (by decide : ∀ x y z t : F, t+y=z+x → t+x=y+x+(z+x)) _ _ _ _ h
  map_smul' r u := by
    rcases bit_cases r with rfl | rfl
    · simp [delta, bit_twice]
    · simp

theorem preserve.squash_eq {g : Wire X} (h : preserve g d) (a : Wire X) (v : D) :
    restrictW (squash a (d v)) g = g := by
  funext x
  change g (x + a x • d v) = _
  rw [← map_smul]
  exact h _ _

theorem Separated.step (sep : Separated S d) (a : Wire X) (ha : ∀ u, ConstDiff a (d u))
    (v : D) (incl : ∀ w ∈ S, restrictW (squash a (d v)) w ∈ U) :
    Separated U (d.comp (LinearMap.ker (derivative a d ha)).subtype) := by
  intro u ne
  let t := d u.val
  obtain ⟨w,hw,e,inv⟩ := sep u.val (fun h => ne (Subtype.ext h))
  let f := squash a (d v)
  have hf : ∀ x, f (x+t) = f x + t := by
    intro x
    have g := (ha u.val x).trans (show delta a (d u.val) 0 = 0 from u.property)
    have z : a (x+t) = a x := (by decide : ∀ i j : F, i+j=0 → i=j) _ _ g
    unfold f squash
    rw [z,add_right_comm]
  have eq : delta (restrictW f w) t = delta w t := by
    have V := inv.squash_eq a v
    funext x
    change w (f (x+t)) + w (f x) = _
    rw [hf]
    exact congrFun V x
  refine ⟨_,incl _ hw,?_,?_⟩
  · change ¬ ∀ x, delta (restrictW f w) t x = delta (restrictW f w) t 0
    rw [eq]
    exact e
  · change preserve (delta (restrictW f w) t) _
    rw [eq]
    exact fun u => inv u.val

/-- The circuit retains every function in U after paying for the separated directions. -/
theorem Run.eliminate [Finite D] (r : Run B n S) (hb : flatOn B d) (s : Separated S d)
    (hu : U ≤ S) (inv : ∀ w ∈ U, preserve w d) :
    ∃ k, k + finrank F D ≤ n ∧ Can B k U := by
  induction n using Nat.strong_induction_on generalizing S D with
  | ind n ih =>
    by_cases hz : ∃ v : D, v ≠ 0
    · obtain ⟨u,hne⟩ := hz
      obtain ⟨w,hw,he,_⟩ := s u hne
      obtain ⟨a,v,m,W,ha,_,lt,r',incl⟩ := r.squash hb (fun h => he (h w hw u))
      let l := derivative a d ha
      let K := l.ker
      have lower : finrank F D ≤ finrank F K + 1 := by
        have e := l.finrank_range_add_finrank_ker
        have t := Submodule.finrank_le l.range
        rw [Module.finrank_self] at t
        change finrank F l.range + finrank F K = _ at e
        omega
      have HU : U ≤ W := by
        intro g hg
        have t := incl g (hu hg)
        rwa [(inv g hg).squash_eq] at t
      obtain ⟨k,hk,can⟩ := ih m lt r' (d := d.comp K.subtype)
        (fun g hg b => hb g hg b.val) (s.step a ha v incl)
        HU (fun g hg b => inv g hg b.val)
      exact ⟨k,by omega,can⟩
    · have : Subsingleton D := ⟨fun a b =>
        (not_ne_iff.mp (fun h => hz ⟨a,h⟩)).trans (not_ne_iff.mp (fun h => hz ⟨b,h⟩)).symm⟩
      exact ⟨n,by simp [Module.finrank_zero_of_subsingleton],⟨n,le_rfl,S,r,hu⟩⟩

end Fourteen
