import BinaryMM.C25Initial

/-!
# 26. Low weights and their neighbours
-/

set_option autoImplicit false

noncomputable section
namespace Audit43.Binary.Eight.Early
open Module Expansion Costing Twenty TwentyThree Square Geo Finset
open scoped Classical

-- EarlyKraw
/-! Krawtchouk positivity on any binary message space, with optional zero padding.
The polynomial of degree d uses ordered choices, so its values are d! times the usual ones. -/
section
variable {E : Type} [AddCommGroup E] [Module F E]

def orderedK (n : ℕ) (z : ℤ) : ℕ → ℤ
  | 0 => 1
  | 1 => z
  | d+2 => z * orderedK n z (d+1) - (d+1 : ℤ) * ((n:ℤ)-d) * orderedK n z d

def poly (n d i : ℕ) : ℤ := orderedK n ((n:ℤ)-2*i) d

section Ordered
variable {J : Type} [DecidableEq J] (f : J → ℤ)

private def ordered (s : Finset J) : ℕ → ℤ
  | 0 => 1
  | d+1 => ∑ i ∈ s, f i * ordered (s.erase i) d

private theorem add_point (s : Finset J) {i : J} (hi : i ∉ s) (d : ℕ) :
    ordered f (insert i s) (d+1) =
      ordered f s (d+1) + ((d:ℤ)+1) * f i * ordered f s d := by
  induction d generalizing s with
  | zero => simp [ordered,hi,add_comm]
  | succ d ih =>
    rw [ordered,sum_insert hi,erase_insert hi]
    have a (j : J) (hj : j ∈ s) :
        f j * ordered f ((insert i s).erase j) (d+1) =
        f j * ordered f (s.erase j) (d+1) +
        ((d:ℤ)+1) * f i * (f j * ordered f (s.erase j) d) := by
      have ne : i ≠ j := fun e => hi (e.symm ▸ hj)
      rw [erase_insert_of_ne ne,ih (s.erase j) (fun h => hi (mem_erase.mp h).2)]
      ring
    rw [sum_congr rfl a,sum_add_distrib,← mul_sum]
    change f i * ordered f s (d+1) + (ordered f s (d+2) + _ * ordered f s (d+1)) =
      ordered f s (d+2) + _
    push_cast
    ring

private theorem remove_one (s : Finset J) {i : J} (hi : i ∈ s) (d : ℕ) :
    ordered f s (d+1) =
      ordered f (s.erase i) (d+1) + ((d:ℤ)+1) * f i * ordered f (s.erase i) d :=
  (congrArg (fun t => ordered f t (d+1)) (insert_erase hi)).symm.trans
    (add_point f _ (notMem_erase i s) d)

private theorem sum_removed (s : Finset J) (d : ℕ) :
    (∑ i ∈ s, ordered f (s.erase i) d) = ((s.card:ℤ) - d) * ordered f s d := by
  cases d with
  | zero => simp [ordered]
  | succ d =>
    have a (i) (hi : i ∈ s) : ordered f (s.erase i) (d+1) =
        ordered f s (d+1) - ((d:ℤ)+1) * (f i * ordered f (s.erase i) d) := by
      rw [remove_one f s hi d]
      ring
    rw [sum_congr rfl a,sum_sub_distrib,sum_const,nsmul_eq_mul,← mul_sum]
    change (s.card:ℤ) * ordered f s (d+1) - _ * ordered f s (d+1) = _
    push_cast
    ring

private theorem recurrence (s : Finset J) (hf : ∀ i, f i * f i = 1) (d : ℕ) :
    ordered f s (d+2) = (∑ i ∈ s, f i) * ordered f s (d+1) -
      ((d:ℤ)+1) * ((s.card:ℤ)-d) * ordered f s d := by
  have a (i) (hi : i ∈ s) : f i * ordered f s (d+1) =
      f i * ordered f (s.erase i) (d+1) + ((d:ℤ)+1) * ordered f (s.erase i) d := by
    rw [remove_one f s hi d,mul_add]
    congr 1
    calc
      _ = ((d:ℤ)+1) * (f i * f i) * ordered f (s.erase i) d := by ring
      _ = _ := by rw [hf,mul_one]
  rw [sum_mul,sum_congr rfl a,sum_add_distrib,← mul_sum,sum_removed,← mul_assoc,add_sub_cancel_right]
  rfl

private theorem as_poly (s : Finset J) (hf : ∀ i, f i * f i = 1) (d : ℕ) :
    ordered f s d = orderedK s.card (∑ i ∈ s, f i) d := by
  induction d using Nat.twoStepInduction with
  | zero => rfl
  | one => simp [ordered,orderedK]
  | more d ih ih' => rw [recurrence f s hf d,ih,ih',orderedK]

end Ordered

variable [Fintype E] {I : Type} [Fintype I] {g : E → ℤ}

def Pos (g : E → ℤ) : Prop := ∀ l : D E, 0 ≤ walsh g l

theorem const_pos {n : ℤ} (h : 0 ≤ n) : Pos (fun _ : E => n) := by
  intro l
  rw [walsh,← mul_sum,lin_sum]
  exact mul_nonneg h (by split <;> simp)

theorem twist (a : Pos g) (l : D E) : Pos (fun x => g x * sign (l x)) := by
  intro m
  simpa only [walsh,LinearMap.add_apply,sign_add,mul_assoc] using a (l+m)

private theorem basic (a : Pos g) : 0 ≤ ∑ x, g x := by
  simpa only [walsh_zero] using a 0

private def paddedForms (n : ℕ) (c : E →ₗ[F] (I → F)) :
    I ⊕ Fin (n - Fintype.card I) → D E
  | .inl i => (LinearMap.proj i).comp c
  | .inr _ => 0

omit [Fintype E] in
private theorem first {n : ℕ} (c : E →ₗ[F] (I → F)) (hn : Fintype.card I ≤ n) (x : E) :
    ∑ i, sign (paddedForms n c i x) = (n:ℤ) - 2 * mass (c x) := by
  have h (y : F) : sign y = 1 - 2 * (one y : ℤ) := by revert y; decide
  rw [Fintype.sum_sum_type]
  simp only [paddedForms,LinearMap.comp_apply,LinearMap.proj_apply,LinearMap.zero_apply,h,
    sum_sub_distrib,← mul_sum,sum_const,card_univ,nsmul_eq_mul,Fintype.card_fin]
  simp [mass,one,Nat.cast_sub hn]

omit [Fintype E] in
private theorem parity_sign (c : E →ₗ[F] (I → F)) (x : E) :
    sign (parity c x) = (-1 : ℤ) ^ mass (c x) := by
  rw [← parity_cast]
  generalize mass (c x) = w
  induction w with
  | zero => simp [sign]
  | succ w ih => rw [Nat.cast_succ,sign_add,ih,pow_succ,show sign 1 = -1 by decide]

private theorem ordered_pos {J : Type} [DecidableEq J] (l : J → D E)
    (d : ℕ) (s : Finset J) (a : Pos g) :
    0 ≤ ∑ x : E, g x * ordered (fun i => sign (l i x)) s d := by
  induction d generalizing s g with
  | zero => simpa only [ordered,mul_one] using basic a
  | succ d ih =>
    simp only [ordered,mul_sum,← mul_assoc]
    rw [sum_comm]
    exact sum_nonneg fun i _ => ih _ (twist a (l i))

theorem nonneg {n : ℕ} (d : ℕ) (c : E →ₗ[F] (I → F)) (hn : Fintype.card I ≤ n)
    (a : Pos g) : 0 ≤ ∑ x, g x * poly n d (mass (c x)) := by
  have size : (univ : Finset (I ⊕ Fin (n - Fintype.card I))).card = n := by
    rw [card_univ,Fintype.card_sum,Fintype.card_fin]
    omega
  have eq (x : E) : ordered (fun i => sign (paddedForms n c i x)) univ d =
      poly n d (mass (c x)) := by
    rw [as_poly _ _ (fun _ => sign_sq _),first c hn,size]
    rfl
  simpa only [eq] using ordered_pos (paddedForms n c) d univ a

theorem negated {n : ℕ} (d : ℕ) (c : E →ₗ[F] (I → F)) (hn : Fintype.card I ≤ n)
    (a : Pos g) : 0 ≤ ∑ x, g x * ((-1:ℤ)^mass (c x) * poly n d (mass (c x))) := by
  simpa only [mul_assoc,parity_sign] using nonneg d c hn (twist a (parity c))

def score (n : ℕ) (a b c d e : ℤ) (i : ℕ) : ℤ :=
  6*(a*poly n 1 i) + 3*(b*poly n 2 i) + c*poly n 3 i +
    6*(d*((-1:ℤ)^i*poly n 1 i)) + 6*(e*((-1:ℤ)^i*poly n 0 i))

theorem positive {n : ℕ} {a b c d e : E → ℤ} (h : E →ₗ[F] (I → F))
    (hn : Fintype.card I ≤ n) (ha : Pos a) (hb : Pos b) (hc : Pos c)
    (hd : Pos d) (he : Pos e) :
    0 ≤ ∑ x, score n (a x) (b x) (c x) (d x) (e x) (mass (h x)) := by
  simp only [score,sum_add_distrib,← mul_sum]
  have h1 := nonneg 1 h hn ha
  have h2 := nonneg 2 h hn hb
  have h3 := nonneg 3 h hn hc
  have h4 := negated 1 h hn hd
  have h5 := negated 0 h hn he
  omega

def score4 (n : ℕ) (a b c d e f : ℤ) (i : ℕ) : ℤ :=
  4 * score n a b c d e i + f * ((-1:ℤ)^i * poly n 4 i)

theorem positive4 {n : ℕ} {a b c d e f : E → ℤ} (h : E →ₗ[F] (I → F))
    (hn : Fintype.card I ≤ n) (ha : Pos a) (hb : Pos b) (hc : Pos c)
    (hd : Pos d) (he : Pos e) (hf : Pos f) :
    0 ≤ ∑ x, score4 n (a x) (b x) (c x) (d x) (e x) (f x) (mass (h x)) := by
  simp only [score4,sum_add_distrib,← mul_sum]
  exact add_nonneg (mul_nonneg (by decide) (positive h hn ha hb hc hd he)) (negated 4 h hn hf)
end

-- EarlyScreen
/-! Subdivide rank two by the same rectangle used at rank one.
Its indicator is a subspace, so the extra dual entry uses only a zero test on k. -/
section
variable {E : Type} [AddCommGroup E] [Module F E]
variable {X Y : Type} [AddCommGroup X] [Module F X]
  [AddCommGroup Y] [Module F Y] [FiniteDimensional F X] [FiniteDimensional F Y]
  [Fintype E] {c : Chart E X Y}

private def flag (w : c.Cut) (x : E) : ℤ :=
  if c.i x ∈ (post w.b).range then 1 else 0

private theorem flag_table (w : c.Cut) (l : D E) :
    walsh (flag w) l = if w.k l = 0 then 256 else 0 := by
  obtain ⟨inst,n⟩ := binary_size (MatL X w.b.ker)
  rw [finrank_linearMap,c.dx,w.output_dim] at n
  let j : MatL (MatL X w.b.ker) (MatL X Y) := post w.b
  let a := c.back.comp j
  have mem (z) : c.i (a z) = j z := by
    apply c.right
    rw [w.eq]
    exact LinearMap.mem_ker.mp (z w.t).property
  have ai : Function.Injective a := by
    intro x y e
    apply post_inj w.b
    change j x = j y
    rw [← mem,← mem,e]
  have e : walsh (flag w) l = ∑ z, sign (((c.p l).comp j) z) := by
    symm
    apply Fintype.sum_of_injective a ai
    · intro x off
      have h : c.i x ∉ j.range := by
        rintro ⟨y,t⟩
        exact off ⟨y,c.inj ((mem y).trans t)⟩
      rw [flag,ite_eq_right h,zero_mul]
    intro z
    have ext' : l (a z) = c.p l (j z) := by
      exact (DFunLike.congr_fun (c.pair l).1 (a z)).symm.trans (congrArg (c.p l) (mem z))
    have v : c.i (a z) ∈ j.range := ⟨z,(mem z).symm⟩
    rw [flag,ite_eq_left v,one_mul,ext']
    rfl
  rw [e,lin_sum,n]
  norm_num [j,Chart.Cut.k,dr_zero]

structure Screen (c : Chart E X Y) extends c.Extras where
  row : E → ℤ
  first : row 0 = 1
  last : ∀ x, rho (c.i x) = 3 → row x = 0
  lower : ∀ x, rho (c.i x) = 1 → row x = low x
  bit : ∀ x, row x = 0 ∨ row x = 1
  rf : c.a = 1 → ∀ l, walsh row l = if k l = 0 then 256 else 0
  flat : c.a ≠ 1 → row = spike ∧ low = 0 ∧ sq = 0

theorem screen_exists (c : Chart E X Y) : Nonempty (Screen c) := by
  by_cases h : c.a = 1
  · obtain ⟨w⟩ := c.cut_exists h
    refine ⟨⟨w.extras,flag w,by simp [flag],?_,?_,?_,fun _ => flag_table w,
      fun e => (e h).elim⟩⟩
    · intro x hr
      apply ite_eq_right
      rintro ⟨z,hz⟩
      rw [← hz,post_rho] at hr
      have bound : rho z ≤ finrank F w.b.ker := Submodule.finrank_le _
      rw [w.output_dim] at bound
      omega
    · intro x hr
      simp [flag,Chart.Cut.extras,Chart.window,Chart.baseLayer,layer,hr]
    intro x
    unfold flag
    split <;> simp
  let d : c.Extras := ⟨0,0,0,0,⟨rfl,rfl⟩,fun _ n =>
    ⟨(c.order n).1,(c.order n).2,fun e => (h e).elim⟩,fun _ => Or.inl rfl,
    fun _ => Or.inl rfl,fun e => (h e).elim,fun e => (h e).elim,fun e => (h e).elim⟩
  have aux (x : E) (n : rho (c.i x) ≠ 0) : spike x = 0 := by
    apply ite_eq_right
    intro e
    exact n ((rho_zero _).mpr (by rw [e,map_zero]))
  exact ⟨⟨d,spike,by simp [spike],fun x hr => aux x (by omega),
    fun x hr => aux x (by omega),fun x => by unfold spike; split <;> simp,
    fun e => (h e).elim,fun _ => ⟨rfl,rfl,rfl⟩⟩⟩
end

-- EarlyPrice
/-! A common transform for the three hyperplanes of 3 by 4 matrices. -/
section
variable {E : Type} [AddCommGroup E] [Module F E]

structure Price where
  orig : ℤ
  tri : ℤ
  full : ℤ
  mid : ℤ
  high : ℤ
  sq : ℤ
  small : ℤ

namespace Price

def point (p : Price) (r : ℕ) (row sq : ℤ) : ℤ :=
  if r = 0 then p.orig
  else if r = 1 then (if row = 1 then p.full else p.tri)
  else if r = 2 then (if row = 1 then p.small else p.mid)
  else if sq = 1 then p.sq else p.high

def combine (p : Price) (total z single high low sq row : ℤ) : ℤ :=
  p.mid * total + (p.orig-p.small)*z + (p.tri-p.mid)*single +
  (p.high-p.mid)*high + (p.full-p.small-p.tri+p.mid)*low +
  (p.sq-p.high)*sq + (p.small-p.mid)*row

def dual (p : Price) (a r s j k : Fin 4) : ℤ :=
  p.combine (if r = 0 then 2048 else 0) 1
    ((Rect.singles r + Rect.singles s)/2) ((Rect.full r + Rect.full s)/2)
    (if a = 1 then Rect.narrow k else 0) (if a = 1 then Rect.square j else 0)
    (if a = 1 then (if k = 0 then 256 else 0) else 1)

def valid (p : Price) (a : Fin 4) : Prop :=
  0 ≤ p.dual a 0 a 0 0 ∧
  ∀ r s j k : Fin 4, Rect.legal a r s j k → 0 ≤ p.dual a r s j k

instance (p : Price) (a : Fin 4) : Decidable (p.valid a) := by unfold valid; infer_instance

variable {X Y : Type} [AddCommGroup X] [Module F X]
  [AddCommGroup Y] [Module F Y] [FiniteDimensional F X] [FiniteDimensional F Y]
  [Fintype E] {c : Chart E X Y}

def cost (p : Price) (w : Screen c) (x : E) := p.point (rho (c.i x)) (w.row x) (w.sq x)

private theorem linear (p : Price) (w : Screen c) (x : E) :
    p.cost w x = p.combine 1 (spike x) (c.baseLayer 1 x) (c.baseLayer 3 x)
      (w.low x) (w.sq x) (w.row x) := by
  have n : rho (c.i x) = 0 ↔ x = 0 := by rw [rho_zero,map_eq_zero_iff _ c.inj]
  have u : rho (c.i x) ≤ 3 := (Submodule.finrank_le _).trans c.dy.le
  have b := w.bound x
  have d := w.only_low x
  obtain h | h | h | h : rho (c.i x) = 0 ∨ rho (c.i x) = 1 ∨
      rho (c.i x) = 2 ∨ rho (c.i x) = 3 := by omega
  · have e := n.mp h
    have r : w.row x = 1 := e.symm ▸ w.first
    simp [Chart.baseLayer,layer,h] at b d
    have z : spike x = 1 := ite_eq_left e
    simp [cost,point,combine,Chart.baseLayer,layer,h,z,r,b,d]
    ring
  · have e : x ≠ 0 := fun z => by have := n.mpr z; omega
    simp [Chart.baseLayer,layer,h] at b
    rcases w.bit x with r|r <;>
      simp [cost,point,combine,Chart.baseLayer,layer,h,spike,e,← w.lower x h,r,b]
    ring
  · have e : x ≠ 0 := fun z => by have := n.mpr z; omega
    simp [Chart.baseLayer,layer,h] at b d
    rcases w.bit x with r|r <;> simp [cost,point,combine,Chart.baseLayer,layer,h,spike,e,r,b,d]
  have e : x ≠ 0 := fun z => by have := n.mpr z; omega
  simp [Chart.baseLayer,layer,h] at b d
  rcases b with b|b <;>
    simp [cost,point,combine,Chart.baseLayer,layer,h,spike,e,w.last x h,b,d]

theorem transform (p : Price) (w : Screen c) (l : D E) :
    walsh (p.cost w) l = p.dual c.a (c.r l) (c.s l) (w.j l) (w.k l) := by
  have f : walsh (p.cost w) l = p.combine (∑ x, sign (l x)) (walsh spike l)
      (walsh (c.baseLayer 1) l) (walsh (c.baseLayer 3) l)
      (walsh w.low l) (walsh w.sq l) (walsh w.row l) := by
    simp only [walsh,p.linear w,combine,mul_one,add_mul,mul_assoc,sum_add_distrib,← mul_sum]
  have z : walsh spike l = 1 := by
    simp only [walsh,spike,ite_mul,zero_mul,one_mul,sum_ite_eq',mem_univ,ite_true,map_zero]
    decide
  have total : ∑ x, sign (l x) = if c.r l = 0 then 2048 else 0 := by
    rw [lin_sum]
    by_cases h : l = 0
    · subst l
      have d : Fintype.card E = 2048 := by rw [cardF,c.de]; decide
      simp [d,c.origin.1]
    have b : c.r l ≠ 0 := by have := (c.order h).1; omega
    simp [b,h]
  obtain ⟨a,b⟩ := c.tables l
  rw [f,dual,z,total,← a,← b,Int.mul_ediv_cancel_left _ (by decide : (2:ℤ) ≠ 0),
    Int.mul_ediv_cancel_left _ (by decide : (2:ℤ) ≠ 0)]
  by_cases t : c.a = 1
  · simp only [t,w.lf t,w.sf t,w.rf t,ite_true]
  obtain ⟨r,u,v⟩ := w.flat t
  have e : walsh (0 : E → ℤ) l = 0 := by simp [walsh]
  simp only [t,r,u,v,z,e,ite_false]

theorem price_pos (p : Price) (w : Screen c) (h : p.valid c.a) : Pos (p.cost w) := by
  intro l
  rw [transform]
  by_cases n : l = 0
  · subst l
    rw [c.origin.1,c.origin.2,w.z.1,w.z.2]
    exact h.1
  exact h.2 _ _ _ _ (w.legal l n)

theorem total (p : Price) (w : Screen c) :
    ∑ x, p.cost w x = p.dual c.a 0 c.a 0 0 := by
  rw [← walsh_zero,transform,c.origin.1,c.origin.2,w.z.1,w.z.2]

end Price
end

-- EarlyScheme
/-! Exact length-36 certificates. The first uses seven classes of matrices.
For either higher-rank hyperplane a price depends on rank alone. -/
section
variable {E : Type} [AddCommGroup E] [Module F E]

structure Scheme where
  a : Price
  b : ℤ
  c : ℤ
  d : Price
  e : Price
  f : ℤ
  ceil : Price
  tri : ℤ
  full : ℤ
  short : ℤ
  i8 : ℤ
  i10 : ℤ
  i12 : ℤ
  i14 : ℤ
  j14 : ℤ
  j15 : ℤ
  j16 : ℤ

def scheme1 : Scheme :=
  ⟨⟨4939,1315,1425,1030,1180,1231,1058⟩,230,50,
   ⟨3780,216,252,-108,42,90,-72⟩,
   ⟨37712,3070,3573,-818,382,385,-908⟩,1,
   ⟨912401,81839,87518,-2405,-3605,-3602,-2235⟩,
   3698,3986,86082,27460,39808,38591,9409,8077,2672,3997⟩

def scheme23 : Scheme :=
  ⟨⟨1732,388,388,228,276,276,228⟩,51,11,
   ⟨735,63,63,-17,7,7,-17⟩,
   ⟨9594,858,858,-182,130,130,-182⟩,0,
   ⟨209076,22220,22220,-508,-782,-782,-508⟩,
   1030,0,13612,4970,9128,8398,2112,1778,622,874⟩

def scheme (q : Fin 4) := if q = 1 then scheme1 else scheme23

def Scheme.legal (s : Scheme) (q : Fin 4) :=
  s.a.valid q ∧ 0 ≤ s.b ∧ 0 ≤ s.c ∧ s.d.valid q ∧ s.e.valid q ∧ 0 ≤ s.f

instance (s : Scheme) (q : Fin 4) : Decidable (s.legal q) := by unfold Scheme.legal; infer_instance

set_option maxHeartbeats 2500000 in
theorem scheme_legal : ∀ q : Fin 4, q ≠ 0 → (scheme q).legal q := by decide +kernel

def adj3 (i : ℕ) : ℤ := (i:ℤ) - if i ≤ 10 then 4 * (((23-i)/2:ℕ) - 4 : ℤ) else 0
def adj4 (i : ℕ) : ℤ :=
  (i:ℤ) - if i ≤ 10 then 8 * ((((23-i)/2:ℕ):ℤ) + ((25-i)/4:ℕ) - 6) else 0

def trival (r i : ℕ) (p : Bool) : ℤ := if r = 1 ∧ p = false then adj3 i else 0
def fullval (r i : ℕ) (p : Bool) : ℤ := if r = 1 ∧ p = true then adj4 i else 0
def shortval (r i : ℕ) (p : Bool) : ℤ := if r = 1 ∧ p = false ∧ i ≤ 10 then 1 else 0
def below (r i r₀ v : ℕ) : ℤ := if r = r₀ ∧ i ≤ v then 1 else 0

def Scheme.earn (s : Scheme) (r i : ℕ) (p : Bool) : ℤ :=
  s.tri * trival r i p + s.full * fullval r i p - s.short * shortval r i p -
  s.i8 * below r i 2 8 - s.i10 * below r i 2 10 - s.i12 * below r i 2 12 -
  s.i14 * below r i 2 14 - s.j14 * below r i 3 14 - s.j15 * below r i 3 15 -
  s.j16 * below r i 3 16

def Scheme.claim (s : Scheme) (r i : ℕ) (row sq : ℤ) (p : Bool) : Prop :=
  score4 36 (s.a.point r row sq) s.b s.c (s.d.point r row sq) (s.e.point r row sq) s.f i +
    24 * s.earn r i p ≤ 24 * s.ceil.point r row sq

instance (s : Scheme) (r i : ℕ) (row sq : ℤ) (p : Bool) : Decidable (s.claim r i row sq p) := by
  unfold Scheme.claim
  infer_instance

set_option maxHeartbeats 3000000 in
theorem small_claims : scheme1.claim 0 0 0 0 false ∧ ∀ i : Fin 37,
    (6 ≤ i.val → scheme1.claim 1 i.val 0 0 false ∧ scheme1.claim 1 i.val 1 0 true) ∧
    (8 ≤ i.val → i.val ≠ 13 → i.val ≠ 15 →
      scheme1.claim 2 i.val 0 0 false ∧ scheme1.claim 2 i.val 1 0 false) ∧
    (14 ≤ i.val → scheme1.claim 3 i.val 0 0 false ∧ scheme1.claim 3 i.val 0 1 false) := by
  decide +kernel

set_option maxHeartbeats 3000000 in
theorem large_claims : scheme23.claim 0 0 0 0 false ∧ ∀ i : Fin 37,
    (6 ≤ i.val → scheme23.claim 1 i.val 0 0 false) ∧
    (8 ≤ i.val → i.val ≠ 13 → i.val ≠ 15 → scheme23.claim 2 i.val 0 0 false) ∧
    (14 ≤ i.val → scheme23.claim 3 i.val 0 0 false) := by
  decide +kernel
end

-- EarlyBounds
/-! Attach the integer certificates to arbitrary hyperplane coordinates. -/
section
variable {E : Type} [AddCommGroup E] [Module F E]

def allowed (r i : ℕ) : Prop :=
  (r = 0 → i = 0) ∧ (r = 1 → 6 ≤ i) ∧
  (r = 2 → 8 ≤ i ∧ i ≠ 13 ∧ i ≠ 15) ∧ (r = 3 → 14 ≤ i)

variable {X Y : Type} [AddCommGroup X] [Module F X]
  [AddCommGroup Y] [Module F Y] [FiniteDimensional F X] [FiniteDimensional F Y]
  [Fintype E] {c : Chart E X Y}

def wide (c : Chart E X Y) (x : E) : Bool :=
  decide (rho (c.i x) = 1 ∧ c.a = 1 ∧ (c.i x).range ≤ (pull c.W).ker)

private theorem wide_one (w : Screen c) {x : E} (r : rho (c.i x) = 1) (t : c.a = 1) :
    wide c x = decide (w.row x = 1) := by
  obtain ⟨b,y,hb,hy,eq⟩ := atom_of_rank r
  rw [w.lower x r,w.test t x b y hb hy eq.symm]
  have m : (c.i x).range ≤ (pull c.W).ker ↔ pull c.W y = 0 := by
    rw [← eq,LinearMap.range_smulRight_apply hb,Submodule.span_singleton_le_iff_mem,
      LinearMap.mem_ker]
  by_cases z : pull c.W y = 0 <;> simp [wide,m,r,t,z]

private theorem bound_point (w : Screen c) (x : E) (i : ℕ) (hi : i ≤ 36)
    (h : allowed (rho (c.i x)) i) :
    (scheme c.a).claim (rho (c.i x)) i (w.row x) (w.sq x) (wide c x) := by
  have upper : rho (c.i x) ≤ 3 := (Submodule.finrank_le _).trans c.dy.le
  let j : Fin 37 := ⟨i,by omega⟩
  by_cases t : c.a = 1
  · rw [scheme,ite_eq_left t]
    obtain ⟨h1,h2,h3⟩ := small_claims.2 j
    obtain r | r | r | r : rho (c.i x) = 0 ∨ rho (c.i x) = 1 ∨ rho (c.i x) = 2 ∨
        rho (c.i x) = 3 := by omega
    · rw [show wide c x = false by simp [wide,r],r,h.1 r]
      exact small_claims.1
    · rw [wide_one w r t,r]
      rcases w.bit x with e|e
      · rw [e]
        exact (h1 (h.2.1 r)).1
      rw [e]
      exact (h1 (h.2.1 r)).2
    · rw [show wide c x = false by simp [wide,r],r]
      obtain ⟨a,b,d⟩ := h.2.2.1 r
      rcases w.bit x with e|e
      · rw [e]
        exact (h2 a b d).1
      rw [e]
      exact (h2 a b d).2
    rw [show wide c x = false by simp [wide,r],r]
    have b := w.bound x
    simp [Chart.baseLayer,layer,r] at b
    rcases b with e|e
    · rw [e]
      exact (h3 (h.2.2.2 r)).1
    rw [e]
    exact (h3 (h.2.2.2 r)).2
  rw [scheme,ite_eq_right t,show wide c x = false by simp [wide,t]]
  obtain ⟨h1,h2,h3⟩ := large_claims.2 j
  have off (nz : rho (c.i x) ≠ 0) : w.row x = 0 := by
    rw [(w.flat t).1,spike]
    exact ite_eq_right fun e => nz ((rho_zero _).mpr (by rw [e,map_zero]))
  obtain r | r | r | r : rho (c.i x) = 0 ∨ rho (c.i x) = 1 ∨ rho (c.i x) = 2 ∨
      rho (c.i x) = 3 := by omega
  · rw [r,h.1 r]
    exact large_claims.1
  · rw [r,off (by omega)]
    exact h1 (h.2.1 r)
  · rw [r,off (by omega)]
    obtain ⟨a,b,d⟩ := h.2.2.1 r
    exact h2 a b d
  rw [r,(w.flat t).2.2]
  exact h3 (h.2.2.2 r)

def goal3 (q : Fin 4) : ℤ := if q = 1 then 416 else if q = 2 then 848 else 728
def goal4 (q : Fin 4) : ℤ := if q = 1 then 672 else 0
def cutoff (q : Fin 4) : ℤ := if q = 1 then 4 else 7

structure Bounds (c : Chart E X Y) (v : E → ℕ) : Prop where
  local_ok : ∀ x, allowed (rho (c.i x)) (v x)
  triples : goal3 c.a ≤ ∑ x, trival (rho (c.i x)) (v x) (wide c x)
  full : goal4 c.a ≤ ∑ x, fullval (rho (c.i x)) (v x) (wide c x)
  short : ∑ x, shortval (rho (c.i x)) (v x) (wide c x) ≤ cutoff c.a
  i8 : ∑ x, below (rho (c.i x)) (v x) 2 8 ≤ 1
  i10 : ∑ x, below (rho (c.i x)) (v x) 2 10 ≤ 8
  i12 : ∑ x, below (rho (c.i x)) (v x) 2 12 ≤ 22
  i14 : ∑ x, below (rho (c.i x)) (v x) 2 14 ≤ 108
  j14 : ∑ x, below (rho (c.i x)) (v x) 3 14 ≤ 15
  j15 : ∑ x, below (rho (c.i x)) (v x) 3 15 ≤ 56
  j16 : ∑ x, below (rho (c.i x)) (v x) 3 16 ≤ 89

private def localCharge (s : Scheme) (q : Fin 4) :=
  s.tri * goal3 q + s.full * goal4 q - s.short * cutoff q -
  s.i8 * 1 - s.i10 * 8 - s.i12 * 22 - s.i14 * 108 -
  s.j14 * 15 - s.j15 * 56 - s.j16 * 89

theorem gaps : ∀ q : Fin 4, q ≠ 0 →
    localCharge (scheme q) q - (scheme q).ceil.dual q 0 q 0 0 =
    if q = 1 then 15277 else if q = 2 then 31854 else 85694 := by decide +kernel

private theorem impossible_charge {v : E → ℕ} (h : Bounds c v) :
    (scheme c.a).ceil.dual c.a 0 c.a 0 0 <
    ∑ x, (scheme c.a).earn (rho (c.i x)) (v x) (wide c x) := by
  apply lt_of_lt_of_le (b := localCharge (scheme c.a) c.a)
  · have := gaps _ c.a_ne
    split at this <;> [omega; split at this <;> omega]
  simp only [localCharge,Scheme.earn,sum_add_distrib,sum_sub_distrib,← mul_sum]
  obtain ⟨_,a,b,d,e,f,g,i,j,k,l⟩ := h
  by_cases t : c.a = 1
  · simp only [scheme,t,ite_true,scheme1] at *
    omega
  simp only [scheme,t,ite_false,scheme23] at *
  omega

theorem impossible36 {I : Type} [Fintype I] (c : Chart E X Y) (h : E →ₗ[F] (I → F))
    (len : Fintype.card I ≤ 36) (b : Bounds c (fun x => mass (h x))) : False := by
  obtain ⟨w⟩ := screen_exists c
  let s := scheme c.a
  obtain ⟨ha,hb,hc,hd,he,hf⟩ := scheme_legal _ c.a_ne
  have p := positive4 h len (s.a.price_pos w ha) (const_pos hb) (const_pos hc)
    (s.d.price_pos w hd) (s.e.price_pos w he) (const_pos hf)
  have ub (x : E) : mass (h x) ≤ 36 := by
    apply le_trans _ len
    calc
      mass (h x) ≤ ∑ _i : I, (1:ℕ) := sum_le_sum fun _ _ =>
        (show ∀ v : F, one v ≤ 1 by decide) _
      _ = _ := by simp
  have a (x : E) (_ : x ∈ univ) :
      score4 36 (s.a.cost w x) s.b s.c (s.d.cost w x) (s.e.cost w x) s.f (mass (h x)) +
        24 * s.earn (rho (c.i x)) (mass (h x)) (wide c x) ≤ 24 * s.ceil.cost w x :=
    bound_point w x _ (ub x) (b.local_ok x)
  have t := sum_le_sum a
  rw [sum_add_distrib,← mul_sum,← mul_sum,s.ceil.total] at t
  have r := impossible_charge b
  unfold s at *
  omega
end

-- EarlyResidual
/-! A version of the through-one residual argument for arbitrary binary spaces and bounds. -/
section
variable {E : Type} [AddCommGroup E] [Module F E]

variable [FiniteDimensional F E] {I : Type} [Fintype I]
omit [FiniteDimensional F E] [Fintype I] in
theorem pair_cost {r : E →ₗ[F] (I → F)} {s : Finset I} {n : ℕ}
    (p : Lower r 2 n) {v w : E} (nv : v ≠ 0) (nw : w ≠ 0) (ne : v ≠ w)
    (sv : onSet s (r v)) (sw : onSet s (r w)) : n ≤ s.card := by
  let V := Submodule.span F {v}
  let W := Submodule.span F {w}
  have lv : finrank F V = 1 := finrank_span_singleton nv
  have lw : finrank F W = 1 := finrank_span_singleton nw
  have lt : V < V ⊔ W := by
    refine lt_of_le_not_ge le_sup_left ?_
    intro h
    have mem : w ∈ V := h ((le_sup_right : W ≤ V ⊔ W) (Submodule.subset_span (by simp)))
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp mem
    rcases binary_scalar c with rfl | rfl
    · exact nw (by simpa using hc.symm)
    · exact ne (by simpa using hc)
  have d := Submodule.finrank_lt_finrank_of_lt lt
  have b := Submodule.finrank_sup_add_finrank_inf_eq V W
  apply p (V ⊔ W) (by omega) s
  intro z i hi
  obtain ⟨x,hx,y,hy,eq⟩ := Submodule.mem_sup.mp z.property
  obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hx
  obtain ⟨b,rfl⟩ := Submodule.mem_span_singleton.mp hy
  rw [← eq]
  simp [sv i hi,sw i hi]

variable {R : E →ₗ[F] (I → F)} {v : E} {P : Submodule F E} {s : Finset I}

theorem residual_cost {n : ℕ} (lo : Lower R 2 n) (v0 : v ≠ 0) (mem : v ∈ P)
    (fit : ∀ y : P, onSet s (R y.val)) :
    let w := (ones R Finset.univ v).card
    let d := n - w
    let k := d + (d+1)/2
    (finrank F P = 3 → w + k ≤ s.card) ∧
    (finrank F P = 4 → w + k + (k+5)/6 ≤ s.card) := by
  intro w d k
  let L := Submodule.span F {v}
  obtain ⟨W,co⟩ := L.exists_isCompl
  let T := P ⊓ W
  have le : L ≤ P := (Submodule.span_singleton_le_iff_mem _ _).mpr mem
  have sub : T ≤ P := inf_le_left
  have inc : L ⊔ T = P := by
    unfold T
    rw [inf_comm,← sup_inf_assoc_of_le _ le,co.sup_eq_top,top_inf_eq]
  have outside : v ∉ T := fun m => v0 (co.disjoint.le_bot
    (show v ∈ L ⊓ W from ⟨Submodule.subset_span (Set.mem_singleton _),m.2⟩))
  have dis : L ⊓ T = ⊥ := (co.disjoint.mono_right (show T ≤ W from inf_le_right)).eq_bot
  have ds := Submodule.finrank_sup_add_finrank_inf_eq L T
  rw [inc,dis,finrank_bot,show finrank F L = 1 from finrank_span_singleton v0] at ds
  let p := ones R Finset.univ v
  have pv : onSet p (R v) := fun i mi => (binary_scalar _).resolve_right fun b =>
    mi (Finset.mem_filter.mpr ⟨Finset.mem_univ _,b⟩)
  have ps : p ⊆ s := by
    intro i m
    exact of_not_not fun n => one_ne_zero ((Finset.mem_filter.mp m).2.symm.trans (fit ⟨v,mem⟩ i n))
  let g : T →ₗ[F] (I → F) := {
    toFun := fun y i => if i ∈ p then 0 else R y.val i
    map_add' := by intro y z; ext i; by_cases hi : i ∈ p <;> simp [hi]
    map_smul' := by intro r y; ext i; by_cases hi : i ∈ p <;> simp [hi] }
  have one : Lower g 1 d := by
    intro U dim t ft
    obtain ⟨a,m,ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p:=U) (by
      intro h; rw [h,finrank_bot] at dim; omega)
    let y : U := ⟨a,m⟩
    have ny : y ≠ 0 := fun e => ne (congrArg (fun z : U => z.val) e)
    have vy : y.val.val ≠ 0 := fun e => ny (Subtype.ext (Subtype.ext e))
    have ne : v ≠ y.val.val := by
      intro eq
      exact outside (eq.symm ▸ y.val.property)
    have sy : onSet (p ∪ t) (R y.val.val) := by
      intro i no
      have e := ft y i (fun h => no (Finset.mem_union_right _ h))
      have ni : i ∉ p := fun h => no (Finset.mem_union_left _ h)
      simpa [g,ni] using e
    have bound := (pair_cost lo v0 vy ne
      (fun i h => pv i fun m => h (Finset.mem_union_left t m)) sy).trans (Finset.card_union_le p t)
    change n ≤ w + t.card at bound
    unfold d
    omega
  have two : Lower g 2 k := next_lower one (by
    intro m low b
    change m ≤ 3*(m-d) at b
    unfold k
    omega)
  have three : Lower g 3 (k+(k+5)/6) := next_lower two (by
    intro m low b
    change m ≤ 7*(m-k) at b
    omega)
  have hit : ∀ z : (⊤ : Submodule F T), onSet (s \ p) (g z.val) := by
    intro z i hi
    by_cases m : i ∈ p
    · simp [g,m]
    have miss : i ∉ s := fun a => hi (Finset.mem_sdiff.mpr ⟨a,m⟩)
    simpa [g,m] using fit ⟨z.val.val,sub z.val.property⟩ i miss
  have eq : (s \ p).card + w = s.card := by
    change (s \ p).card + p.card = _
    rw [Finset.card_sdiff_of_subset ps,Nat.sub_add_cancel (Finset.card_le_card ps)]
  constructor
  · intro d3
    have b := two ⊤ (by rw [finrank_top]; omega) _ hit
    omega
  intro d4
  have b := three ⊤ (by rw [finrank_top]; omega) _ hit
  omega

variable [Fintype E]

omit [FiniteDimensional F E] in
theorem charge_mass (R : E →ₗ[F] (I → F)) :
    ∃ S : Finset I, (∀ x, onSet S (R x)) ∧
      2 * (∑ x, (mass (R x) : ℤ)) = (S.card : ℤ) * Fintype.card E := by
  let L : I → (E →ₗ[F] F) := fun i => (LinearMap.proj i).comp R
  let S := Finset.univ.filter fun i => L i ≠ 0
  have fit : ∀ x, onSet S (R x) := by
    intro x i n
    have z : L i = 0 := by
      by_contra ne
      exact n (Finset.mem_filter.mpr ⟨Finset.mem_univ _,ne⟩)
    exact DFunLike.congr_fun z x
  have col (i) : 2 * (∑ x : E, (one (R x i) : ℤ)) =
      if L i ≠ 0 then (Fintype.card E : ℤ) else 0 := by
    have w := weighted_bit (fun _ => 1) (L i)
    simp only [walsh,one_mul,lin_sum,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
      mul_one] at w
    change 2 * (∑ x : E, (one (L i x) : ℤ)) = _
    by_cases n : L i = 0
    · simpa only [n,ite_true,ne_eq,not_true_eq_false,ite_false,sub_self] using w
    simpa only [ite_eq_left n,ite_eq_right n,sub_zero] using w
  have account : 2 * (∑ x : E, (mass (R x) : ℤ)) =
      (S.card : ℤ) * Fintype.card E := by
    simp only [mass,Nat.cast_sum]
    conv => lhs; rhs; rw [Finset.sum_comm]
    rw [Finset.mul_sum]
    simp_rw [col]
    rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
  exact ⟨S,fit,account⟩

omit [FiniteDimensional F E] [Fintype E] in
theorem single_short (lo : Lower R 2 22) {x y : E} (nx : x ≠ 0) (ny : y ≠ 0)
    (mx : mass (R x) ≤ 10) (my : mass (R y) ≤ 10) : x = y := by
  have sup (z : E) : onSet (ones R univ z) (R z) :=
    fun i mi => (binary_scalar _).resolve_right fun b => mi (mem_filter.mpr ⟨mem_univ _,b⟩)
  have eq (z : E) : mass (R z) = (ones R univ z).card := by
    simp [mass,one,ones]
  by_contra ne
  have := (pair_cost lo nx ny ne
    (s := ones R univ x ∪ ones R univ y)
    (fun i m => sup x i (fun h => m (mem_union_left _ h)))
    (fun i m => sup y i (fun h => m (mem_union_right _ h)))).trans (card_union_le _ _)
  rw [eq] at mx my
  omega

theorem group_bill [DecidableEq E] (lo : Lower R 2 22) (d : finrank F E = 3 ∨ finrank F E = 4) :
    (if finrank F E = 4 then 224 else 104 : ℤ) ≤
      (∑ x, if x ≠ 0 then adj3 (mass (R x)) else 0) ∧
    (finrank F E = 4 → 224 ≤ ∑ x, if x ≠ 0 then adj4 (mass (R x)) else 0) ∧
    (∑ x, if x ≠ 0 ∧ mass (R x) ≤ 10 then (1:ℤ) else 0) ≤ 1 := by
  obtain ⟨S,fit,acc⟩ := charge_mass R
  rw [cardF E] at acc
  let A := ∑ x, (mass (R x) : ℤ)
  change 2 * A = _ at acc
  have split3 : (∑ x, if x ≠ 0 then adj3 (mass (R x)) else 0) =
      A - ∑ x, if x ≠ 0 ∧ mass (R x) ≤ 10 then (mass (R x) : ℤ) - adj3 (mass (R x))
        else 0 := by
    unfold A
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro x _
    by_cases n : x = 0
    · simp [n,mass,one]
    by_cases h : mass (R x) ≤ 10 <;> simp [n,h,adj3]
  have split4 : (∑ x, if x ≠ 0 then adj4 (mass (R x)) else 0) =
      A - ∑ x, if x ≠ 0 ∧ mass (R x) ≤ 10 then (mass (R x) : ℤ) - adj4 (mass (R x))
        else 0 := by
    unfold A
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro x _
    by_cases n : x = 0
    · simp [n,mass,one]
    by_cases h : mass (R x) ≤ 10 <;> simp [n,h,adj4]
  rw [split3,split4]
  by_cases h : ∃ x, x ≠ 0 ∧ mass (R x) ≤ 10
  · obtain ⟨x,n,mx⟩ := h
    have only (y) : (y ≠ 0 ∧ mass (R y) ≤ 10) ↔ y = x :=
      ⟨fun e => single_short lo e.1 n e.2 mx, fun e => e.symm ▸ ⟨n,mx⟩⟩
    simp only [only,sum_ite_eq',mem_univ,ite_true,adj3,adj4,ite_eq_left mx]
    have a := residual_cost lo n (Submodule.mem_top : x ∈ (⊤ : Submodule F E))
      (s:=S) (fun y => fit y.val)
    have eq : (ones R univ x).card = mass (R x) := by simp [mass,one,ones]
    rw [eq,finrank_top] at a
    rcases d with u|u
    · have b := a.1 u
      rw [u] at acc ⊢
      norm_num at acc ⊢
      omega
    have b := a.2 u
    rw [u] at acc ⊢
    norm_num at acc ⊢
    omega
  have no (x) : ¬ (x ≠ 0 ∧ mass (R x) ≤ 10) := fun e => h ⟨x,e⟩
  simp only [no,ite_false,sum_const_zero,sub_zero]
  have three : Lower R 3 26 := next_lower lo (by intro n u v; omega)
  have four : Lower R 4 28 := next_lower three (by intro n u v; omega)
  rcases d with u|u
  · have := three ⊤ (by rw [finrank_top,u]) S (fun x => fit x.val)
    rw [u] at acc ⊢
    norm_num at acc ⊢
    omega
  have := four ⊤ (by rw [finrank_top,u]) S (fun x => fit x.val)
  rw [u] at acc ⊢
  norm_num at acc ⊢
  omega
end

-- EarlyGroups
/-! Decompose rank one over the seven fixed-image groups. -/
section
variable {E : Type} [AddCommGroup E] [Module F E]
variable {X Y : Type} [AddCommGroup X] [Module F X]
  [AddCommGroup Y] [Module F Y] [FiniteDimensional F X] [FiniteDimensional F Y]
  [Fintype E] {c : Chart E X Y}

variable {I : Type} [Fintype I]

private def localPart (P : Submodule F E) (f : E → ℤ) :=
  ∑ x, if x ∈ P ∧ x ≠ 0 then f x else 0

private theorem part_eq (P : Submodule F E) [Fintype P] (f : E → ℤ) :
    localPart P f = ∑ x : P, if x ≠ 0 then f x.val else 0 := by
  symm
  apply Fintype.sum_of_injective Subtype.val Subtype.val_injective
  · intro x off
    exact ite_eq_right fun m => off ⟨⟨x,m.1⟩,rfl⟩
  intro x
  have n : x.val = 0 ↔ x = 0 := ⟨fun e => Subtype.ext e,fun e => by rw [e]; rfl⟩
  simp [x.property,n]

private def groupSum (c : Chart E X Y) (v : E → ℕ) (f : ℕ → ℕ → Bool → ℤ) (y : Y) :=
  localPart (c.group y) (fun x => f 1 (v x) (decide (c.a = 1 ∧ pull c.W y = 0)))

private theorem partition (c : Chart E X Y) (z : Fin 7 ≃ {y : Y // y ≠ 0})
    (v : E → ℕ) (f : ℕ → ℕ → Bool → ℤ) (hf : ∀ r i p, r ≠ 1 → f r i p = 0) :
    ∑ x, f (rho (c.i x)) (v x) (wide c x) = ∑ i, groupSum c v f (z i).val := by
  unfold groupSum localPart
  rw [sum_comm (s:=univ) (t:=univ)]
  apply sum_congr rfl
  intro x _
  by_cases nx : x = 0
  · subst x
    have zero : rho (c.i 0) = 0 := (rho_zero _).mpr (map_zero _)
    rw [zero,hf 0 _ _ (by decide)]
    simp
  have ne : c.i x ≠ 0 := (map_ne_zero_iff _ c.inj).mpr nx
  have nz (i) (b : D X) (e : b.smulRight (z i).val = c.i x) : b ≠ 0 :=
    fun a => ne (e.symm.trans ((atom_zero _ _).mpr (Or.inl a)))
  by_cases h : rho (c.i x) = 1
  · obtain ⟨g,y,n,m,e⟩ := atom_of_rank h
    obtain ⟨i,zi⟩ := z.surjective ⟨y,m⟩
    have eq : (z i).val = y := congrArg Subtype.val zi
    subst y
    have t : x ∈ c.group (z i).val := c.mem_group.mpr ⟨g,e⟩
    rw [sum_eq_single_of_mem i (mem_univ _),ite_eq_left (And.intro t nx)]
    · have u : (c.i x).range ≤ (pull c.W).ker ↔ pull c.W (z i).val = 0 := by
        rw [← e,LinearMap.range_smulRight_apply n,Submodule.span_singleton_le_iff_mem,
          LinearMap.mem_ker]
      simp [wide,u,h]
    intro j _ nj
    refine ite_eq_right fun w => ?_
    obtain ⟨b,u⟩ := c.mem_group.mp w.1
    exact nj (z.injective (Subtype.ext (smul_unique (nz j b u) (z j).property
      (u.trans e.symm)).2))
  rw [hf _ _ _ h]
  symm
  refine sum_eq_zero fun i _ => ite_eq_right fun t => ?_
  obtain ⟨b,u⟩ := c.mem_group.mp t.1
  exact h (u ▸ atom_rho (nz i b u) (z i).property)

def Ruling22 (c : Chart E X Y) (h : E →ₗ[F] (I → F)) : Prop :=
  ∀ y : Y, y ≠ 0 → Lower (h.domRestrict (c.group y)) 2 22

private def k3 (q : Fin 4) : ℤ := if q = 1 then -104 else 120
private def k4 (q : Fin 4) : ℤ := if q = 1 then 224 else 0
private def kshort (q : Fin 4) : ℤ := if q = 1 then -1 else 0

variable [FiniteDimensional F E] {h : E →ₗ[F] (I → F)}

private theorem on_group (lo : Ruling22 c h) (y : Y) (ny : y ≠ 0) :
    let v := fun x => mass (h x)
    let t := if pull c.W y = 0 then (1:ℤ) else 0
    104 + k3 c.a * t ≤ groupSum c v trival y ∧
    k4 c.a * t ≤ groupSum c v fullval y ∧
    groupSum c v shortval y ≤ 1 + kshort c.a * t := by
  have d := c.group_dim y ny
  have ok : finrank F (c.group y) = 3 ∨ finrank F (c.group y) = 4 := by
    rw [d]; split <;> simp
  have a := group_bill (lo y ny) ok
  dsimp only
  simp only [groupSum,part_eq]
  by_cases q : c.a = 1 <;> by_cases j : pull c.W y = 0
  all_goals
    simp [k3,k4,kshort,q,j,trival,fullval,shortval,LinearMap.domRestrict_apply,d,
      -sum_boole,← ite_and] at a ⊢
  · exact a.2.1
  · exact a
  · exact ⟨a.1,a.2.2⟩
  · exact a

private theorem tariff : ∀ q : Fin 4, q ≠ 0 →
    let n := (2:ℤ)^(3-q.val) - 1
    goal3 q = 7 * 104 + k3 q * n ∧
    goal4 q = k4 q * n ∧
    cutoff q = 7 * 1 + kshort q * n := by decide

theorem ruling_bounds (lo : Ruling22 c h) :
    let v := fun x => mass (h x)
    (goal3 c.a ≤ ∑ x, trival (rho (c.i x)) (v x) (wide c x)) ∧
    (goal4 c.a ≤ ∑ x, fullval (rho (c.i x)) (v x) (wide c x)) ∧
    (∑ x, shortval (rho (c.i x)) (v x) (wide c x) ≤ cutoff c.a) := by
  intro v
  obtain ⟨z⟩ := Chart.seven c.dy
  have a (i) := on_group lo (z i).val (z i).property
  have b := sum_le_sum (s:=univ) fun i _ => (a i).1
  have d := sum_le_sum (s:=univ) fun i _ => (a i).2.1
  have e := sum_le_sum (s:=univ) fun i _ => (a i).2.2
  simp only [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,Fintype.card_fin,
    Nat.cast_ofNat,← mul_sum,c.count_kernel] at b d e
  obtain ⟨u,v',w⟩ := tariff _ c.a_ne
  rw [u,v',w, partition c z v trival (by intro r i p h; simp [trival,h]),
    partition c z v fullval (by intro r i p h; simp [fullval,h]),
    partition c z v shortval (by intro r i p h; simp [shortval,h])]
  exact ⟨b,d,e⟩
end

end Audit43.Binary.Eight.Early
end

noncomputable section
namespace Audit43.Binary.Eight.Early
open Module Expansion Costing Twenty Nineteen Eighteen TwentyOne TwentyTwo TwentyThree Square Geo Finset
open scoped Classical

-- EarlyAmbient
/-! The eleven-dimensional obstruction in the original four-by-four matrix space. -/
section
variable {I : Type} [Fintype I] {a : M →ₗ[F] (I → F)} {U : Space} {s : Finset I}

omit [Fintype I] in
theorem mat_rulings (p : Plane22 a) (c : Chart U V (Out U)) (i : c.i = compress U) :
    Ruling22 c (a.domRestrict U) := by
  intro y ny P d t ht
  let G : Space := (P.map (c.group y).subtype).map U.subtype
  have dim : finrank F G = 2 := by
    unfold G
    rw [Submodule.finrank_map_subtype_eq,Submodule.finrank_map_subtype_eq,d]
  have thin : height G ≤ 1 := by
    apply compress_thin U ny
    rintro _ ⟨x,⟨z,h,rfl⟩,rfl⟩
    exact ⟨z.val,rfl,by rw [← i]; exact c.mem_group.mp z.property⟩
  have fits : Fits a G t := by
    rintro _ ⟨x,⟨z,h,rfl⟩,rfl⟩
    exact ht ⟨z,h⟩
  obtain ⟨v,nv,L,k,le⟩ := row_rep (rev G) thin (by rw [dim_rev,dim]; decide)
  have u := (p v nv).2
  rw [← flip_row] at u
  rw [dim_rev,dim] at k
  exact u L k t (fun x => fits_flip fits _ (le x))

theorem read_weight (fit : Fits a U s) (x : U) :
    mass (((readAt s).comp (a.domRestrict U)) x) = weight a x.val := by
  have h : weight a x.val = mass (a x.val) := by
    simp only [mass,one,sum_boole,Nat.cast_id]; rfl
  rw [h,mass,mass]
  apply Fintype.sum_of_injective (fun i : s => i.val) Subtype.val_injective
  · intro i off
    have n : i ∉ s := fun h => off ⟨⟨i,h⟩,rfl⟩
    simp [fit _ x.property i n,one]
  intro i
  rfl

def batch (a : M →ₗ[F] (I → F)) (U : Space) (r k : ℕ) : Finset M :=
  univ.filter fun x => x ∈ U ∧ rk x = r ∧ weight a x ≤ k

@[simp] theorem mem_batch {r k : ℕ} {x : M} :
    x ∈ batch a U r k ↔ x ∈ U ∧ rk x = r ∧ weight a x ≤ k := by simp [batch]

structure Caps (a : M →ₗ[F] (I → F)) (U : Space) : Prop where
  two : ∀ x ∈ U, rk x = 2 → weight a x ≠ 13 ∧ weight a x ≠ 15
  three : ∀ x ∈ U, rk x = 3 → 14 ≤ weight a x
  i8 : (batch a U 2 8).card ≤ 1
  i10 : (batch a U 2 10).card ≤ 8
  i12 : (batch a U 2 12).card ≤ 22
  i14 : (batch a U 2 14).card ≤ 108
  j14 : (batch a U 3 14).card ≤ 15
  j15 : (batch a U 3 15).card ≤ 56
  j16 : (batch a U 3 16).card ≤ 89

private theorem batch_le [Fintype U] (c : Chart U V (Out U)) (i : c.i = compress U)
    {r k b : ℕ} (h : (batch a U r k).card ≤ b) :
    (∑ x : U, below (rho (c.i x)) (mass (a x.val)) r k) ≤ (b:ℤ) := by
  have m (x : U) : mass (a x.val) = weight a x.val := by
    simp only [mass,one,sum_boole,Nat.cast_id]; rfl
  have t : (univ.filter fun x : U => rk x.val = r ∧ weight a x.val ≤ k).card ≤
      (batch a U r k).card := by
    apply card_le_card_of_injOn Subtype.val
    · intro x hx
      exact mem_batch.mpr ⟨x.property,(mem_filter.mp hx).2⟩
    exact Subtype.val_injective.injOn
  simp only [below,i,← compress_rank,m,sum_boole]
  exact_mod_cast t.trans h

variable {b c : M →ₗ[F] (I → F)}

theorem blocked36 (e : Exact a b c) (p : Plane22 c)
    (low : ∀ x : M, rk x = 1 → 6 ≤ weight c x)
    (dim : finrank F U = 11) (ht : height U ≤ 3)
    (fit : Fits c U s) (sz : s.card ≤ 36) (d : Caps c U) : False := by
  obtain ⟨inst,_⟩ := binary_size U
  obtain ⟨u,i⟩ := Chart.exists_chart (compress U) (compress_inj U) dim vdim
    (image_three U dim ht)
  let h := c.domRestrict U
  have w (x : U) : mass (h x) = weight c x.val := by
    change mass (c x.val) = _
    simp only [mass,one,sum_boole,Nat.cast_id]; rfl
  have eq (x : U) : mass (((readAt s).comp h) x) = mass (h x) := by
    exact (read_weight fit x).trans (w x).symm
  apply impossible36 u ((readAt s).comp h) (by rwa [Fintype.card_coe])
  simp only [eq]
  obtain ⟨r,f,t⟩ := ruling_bounds (mat_rulings p u i)
  refine ⟨?_,r,f,t,batch_le u i d.i8,batch_le u i d.i10,batch_le u i d.i12,
    batch_le u i d.i14,batch_le u i d.j14,batch_le u i d.j15,batch_le u i d.j16⟩
  intro x
  have zero : rho (u.i x) = 0 ↔ x = 0 := by rw [rho_zero,map_eq_zero_iff _ u.inj]
  have rank : rho (u.i x) = rk x.val := by rw [i,compress_rank]
  unfold allowed
  refine ⟨fun n => by rw [zero.mp n,map_zero]; simp [mass,one],?_⟩
  rw [rank,w]
  refine ⟨low _,fun n => ⟨?_,d.two x.val x.property n⟩,d.three x.val x.property⟩
  have b := (test_budget e x.val).1
  rwa [n] at b
end

-- EarlyAdvance
/-! The two orientations of a light rank-one test.
The remaining inputs are local counts of rank-two and rank-three words. -/
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)} {u v : V}

def Six (c : M →ₗ[F] (I → F)) : Prop := ∀ x : M, x ≠ 0 → 6 ≤ weight c x

theorem Six.flip (h : Six a) : Six (a.comp transpose4) := by
  intro x n
  exact h _ (fun m => n (congrArg transpose4 m))

theorem Six.on_rank (h : Six a) (x : M) (r : rk x = 1) : 6 ≤ weight a x := by
  apply h
  intro z
  have k : lineOf (0 : M) = ⊥ := by simp [lineOf]
  rw [z,rk,k] at r
  have bad := (evaluate (⊥ : Space)).finrank_range_le
  have t : (evaluate (⊥ : Space)).range = ⊥ := by
    apply LinearMap.range_eq_bot.mpr
    apply LinearMap.ext
    intro y
    apply LinearMap.ext
    rintro ⟨x,hx⟩
    change x = 0 at hx
    subst x
    ext; simp [evaluate,mv]
  rw [width,t,finrank_bot] at r
  omega

def AllCaps (b c : M →ₗ[F] (I → F)) : Prop :=
  ∀ u v : V, u ≠ 0 → v ≠ 0 → 6 ≤ weight b (ruling u v) → weight b (ruling u v) ≤ 7 →
    ∀ U : Space, U ≤ neighbour b c u v → finrank F U = 11 → Caps c U

theorem side (e : Exact a b c) (n : Fintype.card I ≤ 42)
    (pc : Plane22 c) (mc : Six c) (cap : AllCaps b c)
    (nu : u ≠ 0) (nv : v ≠ 0)
    (lo : 6 ≤ weight b (ruling u v)) (hi : weight b (ruling u v) ≤ 7) :
    finrank F (neighbour b c u v) ≤ 10 := by
  by_contra! big
  obtain ⟨U,sub,d⟩ := take_dim (neighbour b c u v) (show 11 ≤ _ from big)
  have mu : u ∈ orth (rev U) := by
    apply mem_orth.mpr
    rintro _ ⟨y,h,rfl⟩
    rw [see_row]
    apply miss_row e nv
    intro i m
    exact away_iff.mp (sub h) i (mem_filter.mpr ⟨mem_univ _,(binary_scalar _).resolve_left m⟩)
  have pos : 0 < finrank F (orth (rev U)) := by
    by_contra! no
    rw [Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero no)] at mu
    exact nu mu
  have ht : height U ≤ 3 := by
    have := dims (rev U)
    unfold height
    omega
  let t := supp b (ruling u v)
  have fit : Fits c U tᶜ := fun x hx => off_fit c t x (sub hx)
  have len : tᶜ.card ≤ 36 := by
    rw [card_compl]
    change 6 ≤ t.card at lo
    omega
  exact blocked36 e pc mc.on_rank d ht fit len (cap u v nu nv lo hi U sub d)

theorem advance (e : Exact a b c) (n : Fintype.card I ≤ 42)
    (pa : Plane22 a) (pc : Plane22 c) (ma : Six a) (mb : Six b) (mc : Six c)
    (right : AllCaps b c) (left : AllCaps (b.comp transpose4) (a.comp transpose4)) :
    RankOneEight b := by
  intro u v nu nv
  change 8 ≤ weight b (ruling u v)
  by_contra! bad
  have lo : 6 ≤ weight b (ruling u v) := by
    apply mb
    obtain ⟨j,nj⟩ : ∃ j, u j ≠ 0 := by
      by_contra! none
      exact nu (funext none)
    intro eq
    exact nv (funext fun i => (mul_eq_zero.mp
      (show v i * u j = 0 from congrFun (congrFun eq i) j)).resolve_right nj)
  have eq : transpose4 (ruling v u) = ruling u v := by ext; exact mul_comm _ _
  have same : supp (b.comp transpose4) (ruling v u) = supp b (ruling u v) := by
    unfold supp ones
    simp only [LinearMap.comp_apply,eq]
  have wt : weight (b.comp transpose4) (ruling v u) = weight b (ruling u v) :=
    congrArg Finset.card same
  have flip : Plane22 (a.comp transpose4) := by
    intro x nx
    rw [flip_row,flip_col]
    exact (pa x nx).symm
  have r := side e n pc mc right nu nv lo (by omega)
  have l := side e.reverse n flip ma.flip left nv nu (by omega) (by omega)
  unfold neighbour at l r
  rw [same,flip_dim] at l
  have t := test_budget e.cycle.cycle (ruling u v)
  dsimp only at t
  have k := simple_bound (u:=u) nv
  omega
end

end Audit43.Binary.Eight.Early
end

noncomputable section
namespace Audit43.Binary.Eight.Early
open Module Expansion Costing Twenty Nineteen Eighteen TwentyOne TwentyTwo TwentyThree Square Geo Finset
open Fixed
open scoped Classical

-- EarlyGeometry
/-! Geometry of either neighbour of a six or a seven. -/
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)}
  {u v t w : V} {x y z : M} {U H : Space} {s : Finset I}

def floorD : ℕ → ℕ
  | 0 => 0
  | 1 => 4
  | 2 => 8
  | 3 => 20
  | 4 => 25
  | 5 => 28
  | 6 => 30
  | 7 => 31
  | _ => 33

def Table (a : M →ₗ[F] (I → F)) : Prop :=
  ∀ (H : Space) (s : Finset I), Fits a H s → height H ≤ 2 → floorD (finrank F H) ≤ s.card

def PlaneRoom (b c : M →ₗ[F] (I → F)) : Prop :=
  ∀ u : V, u ≠ 0 → ∀ P : Submodule F V, finrank F P = 2 →
    ∀ H : Space, (∀ v ∈ P, H ≤ neighbour b c u v) → finrank F H ≤ 4

structure Scene (a b c : M →ₗ[F] (I → F)) (u v : V) : Prop where
  exact : Exact a b c
  card : Fintype.card I ≤ 42
  pa : Plane22 a
  pb : Plane22 b
  pc : Plane22 c
  low : Six c
  ta : Table a
  tb : Table (b.comp transpose4)
  small : PlaneRoom b c
  row : u ≠ 0
  col : v ≠ 0
  window : 6 ≤ weight b (ruling u v) ∧ weight b (ruling u v) ≤ 7

abbrev depth (a c : M →ₗ[F] (I → F)) (x : M) := finrank F (away a (supp c x))

abbrev clip (a c : M →ₗ[F] (I → F)) (t : V) (x : M) : Submodule F V :=
  ((readAt (supp c x)).comp (a.comp (imageRuling t))).ker

theorem clip_off (a c : M →ₗ[F] (I → F)) (t : V) (x : M) (z : clip a c t x) :
    onSet (supp c x)ᶜ ((a.comp (imageRuling t)) z.val) := by
  intro i no
  exact congrFun (LinearMap.mem_ker.mp z.property) ⟨i,by simpa using no⟩

theorem fit_le (h : onSet s (c x)) : weight c x ≤ s.card := by
  apply card_le_card
  intro i m
  exact of_not_not fun n => one_ne_zero ((mem_filter.mp m).2.symm.trans (h i n))

theorem image_min {P : Submodule F V} (p : Plane22 a) (nt : t ≠ 0) (d : 3 ≤ finrank F P)
    (fit : ∀ z : P, onSet s ((a.comp (imageRuling t)) z.val)) : 26 ≤ s.card := by
  have l := (p t nt).2
  have m : Lower (a.comp (imageRuling t)) 3 26 := next_lower l (by intro n h k; omega)
  obtain ⟨Q,le,e⟩ := take_dim P d
  exact m Q e s (fun z => fit ⟨z.val,le z.property⟩)

theorem clip_min (e : Exact a b c) (r : rk x = 3) (nt : t ≠ 0) (kill : mv x t = 0) :
    depth a c x ≤ finrank F (clip a c t x) := by
  let L := (imageRuling t).domRestrict (clip a c t x)
  have sub : away a (supp c x) ≤ L.range := by
    intro y hy
    have k := pack_columns _ _ |>.mp (packed_off e.cycle.cycle (fits c x) hy)
    have l (j : Fin 4) : (fun i => y i j) ∈ Submodule.span F {t} := by
      rw [← InvPair.kernel_line nt r kill]
      exact k j
    choose q hq using fun j => Submodule.mem_span_singleton.mp (l j)
    have eq : imageRuling t q = y := by
      ext i j
      change t i * q j = _
      rw [mul_comm]
      exact congrFun (hq j) i
    have mem : q ∈ clip a c t x := by
      change imageRuling t q ∈ away a (supp c x)
      rwa [eq]
    exact ⟨⟨q,mem⟩,eq⟩
  exact (Submodule.finrank_mono sub).trans L.finrank_range_le

theorem root_exists (r : rk x = 3) : ∃ t : V, t ≠ 0 ∧ mv x t = 0 := by
  have k := dims (lineOf x)
  change rk x + finrank F (nullPlane x) = 4 at k
  obtain ⟨t,m,n⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p:=nullPlane x)
    (by intro z; rw [z,finrank_bot] at k; omega)
  exact ⟨t,n,(InvPair.null_iff x t).mp m⟩

namespace Scene
variable (f : Scene a b c u v)
include f

theorem kills (m : x ∈ neighbour b c u v) : rowAction u x = 0 := by
  apply miss_row f.exact f.col
  intro i n
  exact away_iff.mp m i (mem_filter.mpr ⟨mem_univ _,(binary_scalar _).resolve_left n⟩)

theorem room (m : x ∈ neighbour b c u v) :
    let d := finrank F (hidden b c u x)
    1 ≤ d ∧ d ≤ 4 ∧ (3 ≤ d → weight c x ≤ 12) ∧ (d = 4 → weight c x ≤ 8) := by
  intro d
  have z := residual_cost (f.pb u f.row).1 f.col (Setup.contains m) (out_of _ _ _)
  have wt : 6 ≤ (ones (b.comp (ruling u)) univ v).card ∧
      (ones (b.comp (ruling u)) univ v).card ≤ 7 := f.window
  rw [card_compl] at z
  have n := f.card
  have pos : 0 < finrank F (hidden b c u x) := by
    by_contra! bad
    have h := Setup.contains m
    rw [Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero bad)] at h
    exact f.col h
  have bnd := (Submodule.finrank_le (hidden b c u x)).trans vdim.le
  unfold weight
  unfold d
  dsimp only at z
  omega

theorem shadow (m : x ∈ neighbour b c u v) :
    depth b c x + 4*rk x ≤ 12 + finrank F (hidden b c u x) := by
  let K := rev (lineOf x)
  have mu : u ∈ orth K := by
    apply mem_orth.mpr
    rintro _ ⟨y,h,rfl⟩
    rw [see_row]
    rcases on_line h with rfl|rfl
    · exact map_zero _
    exact f.kills m
  let L := ruled b u (supp c x)
  let g := (readAt (supp c x)).comp ((b.comp transpose4).comp (pack K))
  have sub : L.range ≤ g.range := by
    rintro _ ⟨y,rfl⟩
    let t := fun i => y i • (⟨u,mu⟩ : orth K)
    have eq : transpose4 (pack K t) = ruling u y := by ext; rfl
    refine ⟨t,?_⟩
    change readAt _ (b (transpose4 (pack K t))) = _
    rw [eq]
    rfl
  have d := L.finrank_range_add_finrank_ker
  rw [vdim] at d
  have sz : 4 ≤ charge (b.comp transpose4) K (supp c x) + finrank F (hidden b c u x) :=
    d.symm.le.trans (Nat.add_le_add (Submodule.finrank_mono sub) le_rfl)
  have g := exact_charge_right f.exact.cycle.cycle (fits c x)
  rw [height_line] at g
  unfold K at sz
  unfold depth
  omega

theorem high (m : x ∈ neighbour b c u v) (r : rk x = 3) :
    14 ≤ weight c x ∧
    (weight c x ≤ 14 → depth a c x = 4) ∧
    (weight c x ≤ 15 → 2 ≤ finrank F (hidden b c u x)) ∧
    (weight c x ≤ 16 → finrank F (hidden b c u x) ≤ 1 → 3 ≤ depth a c x) := by
  have z := f.room m
  have k := f.shadow m
  have budget := test_budget f.exact x
  dsimp only at z budget
  have dep : depth a c x = 4 → weight c x ≤ 14 := by
    intro t
    obtain ⟨v,nv,zero⟩ := root_exists r
    have lim := clip_min f.exact r nv zero
    have eq : finrank F (clip a c v x) = 4 := by
      have := (Submodule.finrank_le (clip a c v x)).trans vdim.le
      omega
    have q := (f.pa v nv).2
    have tri : Lower (a.comp (imageRuling v)) 3 26 := next_lower q (by intro p e l; omega)
    have all : Lower (a.comp (imageRuling v)) 4 28 := next_lower tri (by intro p e l; omega)
    have lo := all _ eq _ (clip_off a c v x)
    rw [card_compl] at lo
    have := f.card
    unfold weight
    omega
  unfold depth at *
  omega

end Scene
end

-- EarlyVisible
/-! Rank-three words whose opposite ruling still has a plane avoid them. -/
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)}
  {u v t w : V} {x y z : M} {U H : Space} {s : Finset I}

theorem area (hx : onSet s (c x)) (hy : onSet s (c y)) :
    weight c x + weight c y + weight c (x+y) ≤ 2*s.card := by
  have inc : supp c x ∪ supp c y ⊆ s := by
    intro i m
    by_contra h
    rcases mem_union.mp m with h'|h'
    · exact one_ne_zero ((mem_filter.mp h').2.symm.trans (hx i h))
    exact one_ne_zero ((mem_filter.mp h').2.symm.trans (hy i h))
  have hi := card_le_card inc
  have b := card_union_add_card_inter (supp c x) (supp c y)
  have k := (TwentyOne.hit_pair (c.domRestrict ⊤) ⟨x,Submodule.mem_top⟩ ⟨y,Submodule.mem_top⟩).1
  change weight c (x+y) + 2 * (supp c x ∩ supp c y).card = weight c x + weight c y at k
  unfold weight at *
  omega

theorem hidden_iff : v ∈ hidden b c u x ↔ x ∈ neighbour b c u v := by
  refine ⟨fun m => away_iff.mpr fun i hit => ?_, Setup.contains⟩
  apply miss
  intro k
  exact one_ne_zero ((mem_filter.mp hit).2.symm.trans
    (congrFun (LinearMap.mem_ker.mp m) ⟨i,k⟩))

theorem plane_dim (nv : v ≠ 0) (nw : w ≠ 0) (ne : v ≠ w) :
    finrank F (Submodule.span F {v} ⊔ Submodule.span F {w} : Submodule F V) = 2 := by
  let L := Submodule.span F {v}
  let R := Submodule.span F {w}
  have l : finrank F L = 1 := finrank_span_singleton nv
  have r : finrank F R = 1 := finrank_span_singleton nw
  have lt : L < L ⊔ R := by
    refine lt_of_le_not_ge le_sup_left ?_
    intro h
    have mem : w ∈ L := h ((le_sup_right : R ≤ L ⊔ R) (Submodule.subset_span (by simp)))
    exact ne ((on_line mem).resolve_left nw).symm
  have d := Submodule.finrank_lt_finrank_of_lt lt
  have b := Submodule.finrank_sup_add_finrank_inf_eq L R
  change finrank F (L ⊔ R : Submodule F V) = 2
  omega

namespace Scene
variable (f : Scene a b c u v)
include f

theorem plane_dim_le (m : w ∈ directions v) :
    finrank F (neighbour b c u v ⊓ neighbour b c u w : Space) ≤ 4 := by
  obtain ⟨ne,h⟩ := mem_erase.mp m
  exact f.small u f.row _ (plane_dim f.col (mem_erase.mp h).1 ne.symm) _
    fun z mz x mx => hidden_iff.mp ((show Submodule.span F {v} ⊔ Submodule.span F {w}
      ≤ hidden b c u x from sup_le
        ((Submodule.span_singleton_le_iff_mem _ _).mpr (hidden_iff.mpr mx.1))
        ((Submodule.span_singleton_le_iff_mem _ _).mpr (hidden_iff.mpr mx.2))) mz)

theorem avail (m : w ∈ directions v) : (available b u v w).card ≤ 20 := by
  obtain ⟨ne,h⟩ := mem_erase.mp m
  let s := supp b (ruling u v)
  let t := rest b u v w
  have z : onSet (s ∪ t) (b (ruling u v)) := fun i no =>
    miss fun mi => no (mem_union_left _ mi)
  have y : onSet (s ∪ t) (b (ruling u w)) := by
    intro i no
    apply (binary_scalar _).resolve_right
    intro yes
    exact no (mem_union_right _ (mem_filter.mpr
      ⟨mem_compl.mpr fun mi => no (mem_union_left _ mi),yes⟩))
  have lower := pair_plane (f.pb u f.row).1 f.col (mem_erase.mp h).1 ne.symm z y
  have n := f.card
  change (s ∪ t)ᶜ.card ≤ 20
  rw [card_compl]
  omega

theorem visible (D : Finset M) (mem : ∀ x ∈ D, x ∈ neighbour b c u v)
    (r : ∀ x ∈ D, rk x = 3) (seen : ∀ x ∈ D, 2 ≤ finrank F (hidden b c u x)) :
    D.card ≤ 56 := by
  let z := fun x w => if w ∈ hidden b c u x then (1:ℕ) else 0
  have low (x) (m : x ∈ D) : 2 ≤ ∑ w ∈ directions v, z x w := by
    simp only [z,sum_boole,Nat.cast_id]
    exact hidden_count x c b u v (seen x m)
  have high (w) (m : w ∈ directions v) : (∑ x ∈ D, z x w) ≤ 8 := by
    simp only [z,sum_boole,Nat.cast_id]
    let T := D.filter fun x => w ∈ hidden b c u x
    let H := neighbour b c u v ⊓ neighbour b c u w
    change T.card ≤ 8
    rcases T.eq_empty_or_nonempty with h|⟨x,hx⟩
    · rw [h]; simp
    have inH : T ⊆ InvPair.hull H := by
      intro y h
      obtain ⟨a,b⟩ := mem_filter.mp h
      exact InvPair.mem_hull.mpr ⟨mem _ a,hidden_iff.mp b⟩
    have long (y) (h : y ∈ T) : 14 ≤ weight c y :=
      (f.high (mem _ (mem_filter.mp h).1) (r _ (mem_filter.mp h).1)).1
    have fit (y) (h : y ∈ T) := available_fit (mem _ (mem_filter.mp h).1) (mem_filter.mp h).2
    have dis : Disjoint T (InvPair.shift x T) := by
      refine disjoint_left.mpr fun y hy hxy => ?_
      have u := long _ hx
      have p := long _ hy
      have l := long _ (InvPair.mem_shift.mp hxy)
      have k := area (fit _ hx) (fit _ hy)
      have a := f.avail m
      omega
    have count := card_le_card (union_subset inH
      (InvPair.shift_sub (InvPair.mem_hull.mp (inH hx)) inH))
    rw [card_union_of_disjoint dis,InvPair.shift_card,InvPair.hull_card] at count
    have big : 2 ^ finrank F H ≤ 16 := Nat.pow_le_pow_right (by decide : 0 < 2) (f.plane_dim_le m)
    omega
  have left := sum_le_sum low
  rw [sum_comm] at left
  have b := left.trans (sum_le_sum high)
  simp only [sum_const,smul_eq_mul,direction_count f.col] at b
  omega

end Scene
end

-- EarlyClip
/-! Rank-three tests with a given kernel and a large disjoint image ruling. -/
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)}
  {u v t w : V} {x y z : M} {U H : Space} {s : Finset I}

theorem word_eq (lo : Six c) (p : supp c x = supp c y) : x = y := by
  by_contra ne
  have nz : x+y ≠ 0 := (Square.add_zero_iff x y).not.mpr ne
  have eq : weight c (x+y) ≤ (∅ : Finset I).card := by
    apply fit_le
    intro i _
    rw [map_add,Pi.add_apply]
    by_cases m : i ∈ supp c x
    · have n : i ∈ supp c y := p ▸ m
      rw [(mem_filter.mp m).2,(mem_filter.mp n).2,twice]
    have n : i ∉ supp c y := by rwa [← p]
    rw [miss m,miss n,add_zero]
  have := lo _ nz
  rw [card_empty] at eq
  omega

def voidAt (a : M →ₗ[F] (I → F)) (t : V) (P : Submodule F V) : Finset I :=
  univ.filter fun i => ∀ z ∈ P, a (imageRuling t z) i = 0

theorem void_fit (a : M →ₗ[F] (I → F)) (t : V) (P : Submodule F V) (z : P) :
    onSet (voidAt a t P)ᶜ ((a.comp (imageRuling t)) z.val) := by
  intro i n
  have m : i ∈ voidAt a t P := by simpa using n
  exact (mem_filter.mp m).2 z.val z.property

theorem clip_in (a c : M →ₗ[F] (I → F)) (t : V) (x : M) :
    supp c x ⊆ voidAt a t (clip a c t x) := by
  intro i m
  exact mem_filter.mpr ⟨mem_univ _,fun _ k => congrFun (LinearMap.mem_ker.mp k) ⟨i,m⟩⟩

theorem clip_inclusion (a : M →ₗ[F] (I → F)) (t : V) (P Q : Submodule F V)
    (le : P ≤ Q) : voidAt a t Q ⊆ voidAt a t P :=
  fun _ m => mem_filter.mpr ⟨mem_univ _,fun y n => (mem_filter.mp m).2 y (le n)⟩

structure User (a c : M →ₗ[F] (I → F)) (t : V) (x : M) : Prop where
  root : mv x t = 0
  rank : rk x = 3
  size : weight c x = 16
  deep : 3 ≤ depth a c x

namespace Scene
variable (f : Scene a b c u v)
include f

theorem full14 (nt : t ≠ 0) (root : mv x t = 0)
    (mem : x ∈ neighbour b c u v) (r : rk x = 3) (h : weight c x ≤ 14) :
    supp c x = voidAt a t ⊤ := by
  have q := f.high mem r
  have d : finrank F (clip a c t x) = 4 := by
    have := clip_min f.exact r nt root
    have z := (Submodule.finrank_le (clip a c t x)).trans vdim.le
    omega
  have eq : clip a c t x = ⊤ :=
    Submodule.eq_of_le_of_finrank_eq le_top (by rw [finrank_top,vdim,d])
  have e := clip_in a c t x
  rw [eq] at e
  refine eq_of_subset_of_card_le e ?_
  have n := f.card
  have tri : Lower (a.comp (imageRuling t)) 3 26 := next_lower (f.pa t nt).2 (by intro p q k; omega)
  have all : Lower (a.comp (imageRuling t)) 4 28 := next_lower tri (by intro p q k; omega)
  have lo := all ⊤ (by rw [finrank_top,vdim]) _ (void_fit a t ⊤)
  rw [card_compl] at lo
  unfold weight at *
  omega

theorem user_dim (nt : t ≠ 0) (m : User a c t x) :
    3 ≤ finrank F (clip a c t x) := m.deep.trans (clip_min f.exact m.rank nt m.root)

theorem user_cover (nt : t ≠ 0) (m : User a c t x) :
    supp c x = voidAt a t (clip a c t x) := by
  apply eq_of_subset_of_card_le (clip_in _ _ _ _)
  have lo := image_min f.pa nt (f.user_dim nt m) (void_fit _ _ _)
  have n := f.card
  have l := m.size
  rw [card_compl] at lo
  unfold weight at l
  omega

theorem joint (nt : t ≠ 0) (hx : User a c t x) (hy : User a c t y) (n : x ≠ y) :
    clip a c t x ⊔ clip a c t y = ⊤ := by
  let P := clip a c t x
  let Q := clip a c t y
  have ntlt : P < P ⊔ Q := by
    apply lt_of_le_not_ge le_sup_left
    intro back
    have inc : supp c x ⊆ supp c y := by
      rw [f.user_cover nt hx,f.user_cover nt hy]
      exact clip_inclusion a t Q P (le_sup_right.trans back)
    exact n (word_eq f.low (eq_of_subset_of_card_le inc (hy.size.trans hx.size.symm).le))
  have h := Submodule.finrank_lt_finrank_of_lt ntlt
  have d : 3 ≤ finrank F P := f.user_dim nt hx
  have ub := (Submodule.finrank_le (P ⊔ Q : Submodule F V)).trans vdim.le
  change (P ⊔ Q : Submodule F V) = ⊤
  exact Submodule.eq_of_le_of_finrank_eq le_top (by rw [finrank_top,vdim]; omega)

theorem pair_small (nt : t ≠ 0) (hx : User a c t x) (hy : User a c t y) :
    weight c (x+y) ≤ 8 := by
  let P := clip a c t x
  let Q := clip a c t y
  have d : 2 ≤ finrank F (P ⊓ Q : Submodule F V) := by
    have dx : 3 ≤ finrank F P := f.user_dim nt hx
    have dy : 3 ≤ finrank F Q := f.user_dim nt hy
    have e := Submodule.finrank_sup_add_finrank_inf_eq P Q
    have ub := (Submodule.finrank_le (P ⊔ Q : Submodule F V)).trans vdim.le
    omega
  obtain ⟨R,le,k⟩ := take_dim _ d
  have lo := (f.pa t nt).2 R k _ (void_fit a t R)
  rw [card_compl] at lo
  have sx : onSet (voidAt a t R) (c x) := by
    intro i n
    exact miss fun m => n (clip_inclusion a t R P (le.trans inf_le_left) (clip_in a c t x m))
  have sy : onSet (voidAt a t R) (c y) := by
    intro i n
    exact miss fun m => n (clip_inclusion a t R Q (le.trans inf_le_right) (clip_in a c t y m))
  have q := area sx sy
  have n := f.card
  rw [hx.size,hy.size] at q
  omega

end Scene
end

-- EarlyRoot
/-! For a fixed kernel there are at most two residual sixteens unless
some pair sums to the unique rank-two eight. Even then there are at most three. -/
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)}
  {u v t w : V} {x y z : M} {U H : Space} {s : Finset I}

variable {D : Finset M}

theorem ruling44 (pc : Plane22 c) (d : RulingPair x y) :
    44 ≤ weight c x + weight c y + weight c (x+y) := by
  let s := supp c x ∪ supp c y
  have mx : onSet s (c x) := fun _ n => miss fun t => n (mem_union_left _ t)
  have my : onSet s (c y) := fun _ n => miss fun t => n (mem_union_right _ t)
  have lo : 22 ≤ s.card := by
    obtain ⟨u,v,w,nu,nv,nw,ne,eq⟩ := d
    rcases eq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact pair_plane (pc u nu).1 nv nw ne mx my
    exact pair_plane (pc u nu).2 nv nw ne mx my
  have b := card_union_add_card_inter (supp c x) (supp c y)
  have k := (TwentyOne.hit_pair (c.domRestrict ⊤) ⟨x,Submodule.mem_top⟩ ⟨y,Submodule.mem_top⟩).1
  change weight c (x+y) + 2 * (supp c x ∩ supp c y).card = weight c x + weight c y at k
  unfold s at lo
  unfold weight at *
  omega

theorem tiny (pc : Plane22 c)
    (pairs : ∀ x ∈ D, ∀ y ∈ D, x ≠ y → rk (x+y) = 1 ∧ weight c (x+y) ≤ 14) :
    D.card ≤ 2 := by
  rcases D.eq_empty_or_nonempty with rfl|⟨x,m⟩
  · simp
  have lim : (D.erase x).card ≤ 1 := by
    apply card_le_one.mpr
    intro y hy z hz
    obtain ⟨ny,my⟩ := mem_erase.mp hy
    obtain ⟨nz,mz⟩ := mem_erase.mp hz
    by_contra ne
    obtain ⟨p,a⟩ := pairs y my x m ny
    obtain ⟨q,b⟩ := pairs x m z mz nz.symm
    have e : y+x+(x+z) = y+z := by rw [← add_assoc,add_assoc y,twice,add_zero]
    have h := pairs y my z mz ne
    rw [← e] at h
    have := ruling44 pc (common_factor p q h.1)
    omega
  rw [card_erase_of_mem m] at lim
  omega

namespace Scene
variable (f : Scene a b c u v)
include f

theorem common_point (nt : t ≠ 0) (hx : User a c t x) (hy : User a c t y)
    (hz : User a c t z) (n : x ≠ y) {i : I}
    (mx : i ∈ supp c x) (my : i ∈ supp c y) : i ∈ supp c z := by
  rw [f.user_cover nt hz]
  refine mem_filter.mpr ⟨mem_univ _,fun r mr => ?_⟩
  have top : r ∈ clip a c t x ⊔ clip a c t y := by rw [f.joint nt hx hy n]; trivial
  obtain ⟨p,mp,q,mq,eq⟩ := Submodule.mem_sup.mp top
  have up := (mem_filter.mp (clip_in a c t x mx)).2 p mp
  have uq := (mem_filter.mp (clip_in a c t y my)).2 q mq
  rw [← eq,map_add,map_add,Pi.add_apply,up,uq,add_zero]

theorem same_pair {w : M} (nt : t ≠ 0) (hx : User a c t x) (hy : User a c t y)
    (hz : User a c t z) (hw : User a c t w) (n : x ≠ y)
    (eq : x+y = z+w) : x = z ∨ x = w := by
  by_contra! ne
  apply n
  apply word_eq f.low
  refine eq_of_subset_of_card_le ?_ (hy.size.trans hx.size.symm).le
  intro i mx
  by_contra no
  have mz : i ∉ supp c z := fun m => no (f.common_point nt hx hz hy ne.1 mx m)
  have mw : i ∉ supp c w := fun m => no (f.common_point nt hx hw hy ne.2 mx m)
  have q := congrFun (congrArg c eq) i
  rw [map_add,map_add,Pi.add_apply,Pi.add_apply,(mem_filter.mp mx).2,miss no,
    miss mz,miss mw,add_zero,add_zero] at q
  exact one_ne_zero q

theorem simple_users (nt : t ≠ 0) (mem : ∀ x ∈ D, User a c t x)
    (no : ∀ x ∈ D, ∀ y ∈ D, x ≠ y → rk (x+y) ≠ 2) : D.card ≤ 2 := by
  apply tiny f.pc
  intro x hx y hy ne
  have b := f.pair_small nt (mem x hx) (mem y hy)
  have q := (test_budget f.exact (x+y)).1
  have h := InvPair.nz_rank ((Square.add_zero_iff _ _).not.mpr ne)
  have := no x hx y hy ne
  constructor <;> omega

theorem users_per_root (nt : t ≠ 0) (mem : ∀ x ∈ D, User a c t x)
    (sub : ∀ x ∈ D, x ∈ U) (one : (batch c U 2 8).card ≤ 1) :
    D.card ≤ 2 + if ∃ z ∈ batch c U 2 8, mv z t = 0 then 1 else 0 := by
  by_cases h : ∀ x ∈ D, ∀ y ∈ D, x ≠ y → rk (x+y) ≠ 2
  · exact (f.simple_users nt mem h).trans (Nat.le_add_right _ _)
  push Not at h
  obtain ⟨x,hx,y,hy,ne,r⟩ := h
  have hit (p) (m : p ∈ D) (q) (n : q ∈ D) (k : rk (p+q) = 2) :
      p+q ∈ batch c U 2 8 := mem_batch.mpr
    ⟨U.add_mem (sub _ m) (sub _ n),k,f.pair_small nt (mem _ m) (mem _ n)⟩
  have v : ∃ z ∈ batch c U 2 8, mv z t = 0 :=
    ⟨x+y,hit x hx y hy r,by rw [mv_sum,(mem x hx).root,(mem y hy).root,zero_add]⟩
  rw [ite_eq_left v]
  have lim : (D.erase x).card ≤ 2 := by
    apply f.simple_users nt (fun z m => mem _ (mem_erase.mp m).2)
    intro p mp q mq _ k
    obtain ⟨np,hp⟩ := mem_erase.mp mp
    obtain ⟨nq,hq⟩ := mem_erase.mp mq
    have eq := card_le_one.mp one _ (hit x hx y hy r) _ (hit p hp q hq k)
    exact (f.same_pair nt (mem _ hx) (mem _ hy) (mem _ hp) (mem _ hq) ne eq).elim
      (Ne.symm np) (Ne.symm nq)
  rw [card_erase_of_mem hx] at lim
  omega

end Scene
end

-- EarlyThree
/-! The three cumulative rank-three counts at a six or seven. -/
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)}
  {u v t w : V} {x y z : M} {U H : Space} {s : Finset I}

variable {D : Finset M}

private theorem directions15 : (pts V).card = 15 := by
  have := pts_count (X:=V)
  rw [vdim] at this
  omega

private theorem root_sum (cost : V → ℕ) (rank : ∀ x ∈ D, rk x = 3)
    (cap : ∀ t : V, t ≠ 0 → (D.filter fun x => mv x t = 0).card ≤ cost t) :
    D.card ≤ ∑ t ∈ pts V, cost t := by
  let A := fun t => D.filter fun x => mv x t = 0
  have s : D ⊆ (pts V).biUnion A := by
    intro x m
    obtain ⟨t,nt,e⟩ := root_exists (rank x m)
    exact mem_biUnion.mpr ⟨t,mem_pts.mpr nt,mem_filter.mpr ⟨m,e⟩⟩
  exact (card_le_card s).trans ((card_biUnion_le).trans
    (sum_le_sum fun t m => cap t (mem_pts.mp m)))

private theorem bonus_count (one : (batch c U 2 8).card ≤ 1) :
    (∑ t ∈ pts V, if ∃ z ∈ batch c U 2 8, mv z t = 0 then (1:ℕ) else 0) ≤ 3 := by
  rw [sum_boole,Nat.cast_id]
  rcases (batch c U 2 8).eq_empty_or_nonempty with e|⟨x,m⟩
  · simp [e]
  let K := nullPlane x
  have k : finrank F K = 2 := by
    have d := dims (lineOf x)
    change rk x + finrank F K = 4 at d
    rw [(mem_batch.mp m).2.1] at d
    omega
  let H := (pts V).filter fun t => ∃ z ∈ batch c U 2 8, mv z t = 0
  have ub : H.card ≤ (pts K).card := by
    have ker (t) (ht : t ∈ H) : t ∈ K := by
      obtain ⟨z,n,e⟩ := (mem_filter.mp ht).2
      have := card_le_one.mp one _ n _ m
      subst z
      exact (InvPair.null_iff _ _).mpr e
    refine card_le_card_of_injOn ?_ ?_ ?_
    · exact fun t => if h : t ∈ H then (⟨t,ker t h⟩ : K) else 0
    · intro t ht
      simp only [dite_eq_left (show t ∈ H from ht)]
      exact mem_pts.mpr fun e => mem_pts.mp (mem_filter.mp ht).1 (congrArg Subtype.val e)
    intro t ht r hr eq
    simp only [dite_eq_left (show t ∈ H from ht),dite_eq_left (show r ∈ H from hr)] at eq
    exact congrArg Subtype.val eq
  have sz := pts_count (X:=K)
  rw [k] at sz
  exact ub.trans (by omega)

namespace Scene
variable (f : Scene a b c u v)
include f

theorem through14 (sub : U ≤ neighbour b c u v) : (batch c U 3 14).card ≤ 15 := by
  have sum := root_sum (D:=batch c U 3 14) (fun _ => 1)
    (fun _ h => (mem_batch.mp h).2.1) (by
      intro t nt
      apply card_le_one.mpr
      intro x mx y my
      obtain ⟨hx,rx⟩ := mem_filter.mp mx
      obtain ⟨hy,ry⟩ := mem_filter.mp my
      obtain ⟨ix,r,h⟩ := mem_batch.mp hx
      obtain ⟨iy,s,k⟩ := mem_batch.mp hy
      exact word_eq f.low ((f.full14 nt rx (sub ix) r h).trans
        (f.full14 nt ry (sub iy) s k).symm))
  simpa [directions15] using sum

theorem through15 (sub : U ≤ neighbour b c u v) : (batch c U 3 15).card ≤ 56 := by
  refine f.visible _ (fun _ h => sub (mem_batch.mp h).1) (fun _ h => (mem_batch.mp h).2.1) ?_
  intro x mx
  obtain ⟨m,r,k⟩ := mem_batch.mp mx
  exact (f.high (sub m) r).2.2.1 k

theorem through16 (sub : U ≤ neighbour b c u v) (one : (batch c U 2 8).card ≤ 1) :
    (batch c U 3 16).card ≤ 89 := by
  let A := batch c U 3 16
  let p := fun x => 2 ≤ finrank F (hidden b c u x)
  have left : (A.filter p).card ≤ 56 :=
    f.visible _ (fun _ h => sub (mem_batch.mp (mem_filter.mp h).1).1)
      (fun _ h => (mem_batch.mp (mem_filter.mp h).1).2.1) (fun _ h => (mem_filter.mp h).2)
  let B := A.filter fun x => ¬p x
  have b (x) (m : x ∈ B) : x ∈ U ∧ rk x = 3 ∧ weight c x = 16 ∧ 3 ≤ depth a c x := by
    obtain ⟨h,e⟩ := mem_filter.mp m
    obtain ⟨j,r,k⟩ := mem_batch.mp h
    have z := f.high (sub j) r
    unfold p at e
    exact ⟨j,r,by omega,z.2.2.2 k (by omega)⟩
  let price := fun t => 2 + if ∃ z ∈ batch c U 2 8, mv z t = 0 then 1 else 0
  have right := root_sum (D:=B) price (fun x m => (b x m).2.1) (by
    intro t nt
    refine f.users_per_root nt ?_ ?_ one
    · intro x m
      obtain ⟨q,e⟩ := mem_filter.mp m
      obtain ⟨_,r,k,d⟩ := b x q
      exact ⟨e,r,k,d⟩
    exact fun x m => (b x (mem_filter.mp m).1).1)
  simp only [price,sum_add_distrib,sum_const,smul_eq_mul,directions15] at right
  have k := bonus_count one
  have q : (A.filter p).card + B.card = A.card := card_filter_add_card_filter_not p
  change A.card ≤ 89
  omega

end Scene
end

-- EarlyLabels
/-! Project columns to an eight-dimensional irrelevant block.
The rank of the labels on any set of positions controls its size. -/
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)}
  {u v t w : V} {x y z : M} {U H : Space} {s : Finset I}

variable {X : Type} [AddCommGroup X] [Module F X] [FiniteDimensional F X]
  {g : X →ₗ[F] (I → F)} {P : Submodule F V} {Q : Submodule F (D X)}

def mark (g : X →ₗ[F] (I → F)) (i : I) : D X := (LinearMap.proj i).comp g

def marks (g : X →ₗ[F] (I → F)) (s : Finset I) : Submodule F (D X) :=
  ((readAt s).comp g).ker.dualAnnihilator

omit [Fintype I] [FiniteDimensional F X] in
theorem marked {i : I} (m : i ∈ s) : mark g i ∈ marks g s :=
  (Submodule.mem_dualAnnihilator _).mpr fun _ h => congrFun (LinearMap.mem_ker.mp h) ⟨i,m⟩

omit [Fintype I] in
theorem marks_le : marks g s ≤ Q ↔ ∀ i ∈ s, mark g i ∈ Q := by
  refine ⟨fun h i m => h (marked m),fun h => ?_⟩
  have k : Q.dualCoannihilator ≤ ((readAt s).comp g).ker := by
    intro z n
    apply LinearMap.mem_ker.mpr
    exact funext fun i => (Submodule.mem_dualCoannihilator _).mp n _ (h i i.property)
  intro l m
  rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W:=Q)]
  exact (Submodule.mem_dualAnnihilator _).mpr fun _ n =>
    (Submodule.mem_dualAnnihilator _).mp m _ (k n)

omit [Fintype I] in
theorem marks_union (g : X →ₗ[F] (I → F)) (s t : Finset I) :
    marks g (s ∪ t) = marks g s ⊔ marks g t := by
  apply le_antisymm
  · apply marks_le.mpr
    intro i m
    rcases mem_union.mp m with h|h
    · exact (le_sup_left : marks g s ≤ marks g s ⊔ marks g t) (marked h)
    exact (le_sup_right : marks g t ≤ marks g s ⊔ marks g t) (marked h)
  exact sup_le (marks_le.mpr fun _ h => marked (mem_union_left _ h))
    (marks_le.mpr fun _ h => marked (mem_union_right _ h))

omit [Fintype I] in
theorem marks_rank (g : X →ₗ[F] (I → F)) (s : Finset I) :
    finrank F (marks g s) = finrank F ((readAt s).comp g).range := by
  have h := Subspace.finrank_add_finrank_dualAnnihilator_eq ((readAt s).comp g).ker
  have k := ((readAt s).comp g).finrank_range_add_finrank_ker
  exact Nat.add_left_cancel (h.trans ((add_comm _ _).trans k).symm)

def copy (P : Submodule F V) : (Fin 4 → P) →ₗ[F] M where
  toFun z := fun i j => (z j).val i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem copy_inj (P : Submodule F V) : Function.Injective (copy P) := by
  intro x y e
  exact funext fun j => Subtype.ext (funext fun i => congrFun (congrFun e i) j)

abbrev labels (a : M →ₗ[F] (I → F)) (P : Submodule F V) := a.comp (copy P)

omit [Fintype I] in
theorem charge_labels (a : M →ₗ[F] (I → F)) (H : Space) (s : Finset I) :
    charge a H s = finrank F (marks (labels a (orth H)) s) := by rw [marks_rank]; rfl

def CapAt (w j : ℕ) : Prop :=
  (j ≤ 0 → w ≤ 9) ∧ (j ≤ 1 → w ≤ 11) ∧ (j ≤ 2 → w ≤ 12) ∧
  (j ≤ 3 → w ≤ 14) ∧ (j ≤ 4 → w ≤ 17) ∧ (j ≤ 5 → w ≤ 22)

def Limits (g : X →ₗ[F] (I → F)) : Prop := ∀ s : Finset I, CapAt s.card (finrank F (marks g s))

theorem label_bound (tab : Table a) (n : Fintype.card I ≤ 42) (dp : finrank F P = 2) :
    Limits (labels a P) := by
  intro s
  let l := (readAt s).comp (labels a P)
  let H := l.ker.map (copy P)
  have ht : height H ≤ 2 := by
    apply le_trans _ dp.le
    apply height_le
    rintro _ ⟨z,m,rfl⟩ t
    have eq : mv (copy P z) t = ∑ j, t j • (z j).val := by
      ext i
      rw [Finset.sum_apply]
      exact sum_congr rfl fun j _ => mul_comm _ _
    rw [eq]
    exact Submodule.sum_mem _ fun j _ => P.smul_mem _ (z j).property
  have fit : Fits a H sᶜ := by
    rintro _ ⟨z,m,rfl⟩ i h
    exact congrFun (LinearMap.mem_ker.mp m) ⟨i,by simpa using h⟩
  have d : finrank F H = finrank F l.ker := by
    unfold H
    rw [← LinearMap.range_domRestrict]
    exact LinearMap.finrank_range_of_inj (fun _ _ e => Subtype.ext (copy_inj _ e))
  have e := l.finrank_range_add_finrank_ker
  simp only [finrank_pi_fintype,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,dp] at e
  have cost := tab _ _ fit ht
  rw [d,card_compl] at cost
  rw [marks_rank]
  change CapAt s.card (finrank F l.range)
  unfold CapAt
  unfold floorD at cost
  split at cost <;> omega

abbrev leftKey (x : M) := nullPlane (transpose4 x)

theorem right_dim (r : rk x = 2) : finrank F (nullPlane x) = 2 := by
  have d := dims (lineOf x)
  change rk x + finrank F (nullPlane x) = 4 at d
  omega

theorem left_dim (r : rk x = 2) : finrank F (leftKey x) = 2 := by
  apply right_dim
  change width (lineOf (transpose4 x)) = _
  rw [← rev_line]
  exact (height_line x).trans r

abbrev leftLabels (b : M →ₗ[F] (I → F)) (P : Submodule F V) :=
  labels (b.comp transpose4) P

abbrev labelRank (g : X →ₗ[F] (I → F)) (c : M →ₗ[F] (I → F)) (x : M) :=
  finrank F (marks g (supp c x))

theorem split_cost (e : Exact a b c) (r : rk x = 2) :
    labelRank (labels a (nullPlane x)) c x + labelRank (leftLabels b (leftKey x)) c x + 8 ≤
      weight c x := by
  have l := exact_charge e.cycle.cycle (fits c x)
  have h := exact_charge_right e.cycle.cycle (fits c x)
  rw [charge_labels] at l
  rw [charge_labels,rev_line,height_line,r] at h
  have k := test_budget e x
  dsimp only at k
  unfold rk at r k
  unfold labelRank leftLabels leftKey nullPlane
  omega

structure SizeRule (g : X →ₗ[F] (I → F)) (c : M →ₗ[F] (I → F)) (x : M) : Prop where
  low : 8 ≤ weight c x
  impossible : weight c x ≠ 13 ∧ weight c x ≠ 15
  i8 : weight c x ≤ 8 → labelRank g c x = 0
  i10 : weight c x ≤ 10 → labelRank g c x ≤ 1
  i12 : weight c x ≤ 12 → labelRank g c x ≤ 2
  i14 : weight c x ≤ 14 → labelRank g c x ≤ 3
  exact14 : weight c x = 14 → labelRank g c x = 3

omit [FiniteDimensional F X] in
theorem rules {Y : Type} [AddCommGroup Y] [Module F Y]
    {h : Y →ₗ[F] (I → F)} (gg : Limits g) (hh : Limits h)
    (b : labelRank g c x + labelRank h c x + 8 ≤ weight c x) : SizeRule g c x := by
  have a : CapAt (weight c x) (labelRank g c x) := gg _
  have d : CapAt (weight c x) (labelRank h c x) := hh _
  unfold CapAt at a d
  constructor <;> omega

namespace Scene
variable (f : Scene a b c u v)
include f

theorem left_rule (r : rk x = 2) : SizeRule (leftLabels b (leftKey x)) c x := by
  apply rules (label_bound f.tb f.card (left_dim r)) (label_bound f.ta f.card (right_dim r))
  rw [add_comm (labelRank _ _ _)]
  exact split_cost f.exact r

end Scene
end

-- EarlyShort
/-! Short rank-two words classify by their hidden subspace in the adjacent ruling. -/
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)}
  {u v t w : V} {x y z : M} {U H : Space} {s : Finset I}

theorem same_null_on (e : Exact a b c) (hx : onSet s (c x)) (hy : onSet s (c y))
    (r : rk x = 2) (q : rk y = 2) (big : 5 ≤ finrank F (away a s)) :
    nullPlane x = nullPlane y := by
  let D := away c sᶜ
  have h := behind e (off_fit a s) (off_fit c sᶜ) (fun _ m n => notMem_compl.mpr m n)
  have lim : width (away a s) ≤ 4 := (LinearMap.finrank_range_le _).trans vdim.le
  have wide : width D ≤ 2 := by
    have k := (rectangle (away a s)).trans (Nat.mul_le_mul_right _ lim)
    unfold D
    omega
  have incl (z : M) (m : onSet s (c z)) (d : rk z = 2) : orth D = nullPlane z := by
    have sub : lineOf z ≤ D := (Submodule.span_singleton_le_iff_mem _ _).mpr
      (away_iff.mpr fun _ n => m _ (mem_compl.mp n))
    apply Submodule.eq_of_le_of_finrank_eq (orth_anti sub)
    have a := dims D
    have b := width_mono sub
    unfold rk at d
    have t := dims (lineOf z)
    omega
  exact (incl x hx r).symm.trans (incl y hy q)

theorem common_depth {q : Finset I} (a : M →ₗ[F] (I → F)) (sub : q ⊆ s) :
    finrank F (away a q) + q.card ≤ finrank F (away a s) + s.card := by
  let l := (readAt (s \ q)).comp (a.domRestrict (away a q))
  have inc : l.ker.map (away a q).subtype ≤ away a s := by
    rintro _ ⟨x,m,rfl⟩
    apply away_iff.mpr
    intro i mi
    by_cases hi : i ∈ q
    · exact away_iff.mp x.property i hi
    exact congrFun (LinearMap.mem_ker.mp m) ⟨i,mem_sdiff.mpr ⟨mi,hi⟩⟩
  have k := Submodule.finrank_mono inc
  rw [Submodule.finrank_map_subtype_eq] at k
  have d := l.finrank_range_add_finrank_ker
  have t := Submodule.finrank_le l.range
  rw [finrank_pi,Fintype.card_coe] at t
  have := card_sdiff_add_card_eq_card sub
  omega

namespace Scene
variable (f : Scene a b c u v)
include f

theorem short_room (m : x ∈ neighbour b c u v) (r : rk x = 2) (k : weight c x ≤ 10) :
    3 ≤ finrank F (hidden b c u x) ∧
    (weight c x ≤ 8 → finrank F (hidden b c u x) = 4) ∧
    (weight c x = 9 → labelRank (labels a (nullPlane x)) c x = 0) := by
  have d := f.room m
  have s := f.shadow m
  have z := exact_charge_right f.exact.cycle.cycle (fits c x)
  rw [height_line,r,charge_labels,rev_line] at z
  have j : depth b c x + labelRank (leftLabels b (leftKey x)) c x + 4*2 = 16 := z
  have l := f.left_rule r
  have t := split_cost f.exact r
  dsimp only at d
  obtain ⟨_,_,p,q,_⟩ := l
  omega

theorem same_short (m : x ∈ neighbour b c u v) (n : y ∈ neighbour b c u v)
    (r : rk x = 2) (q : rk y = 2) (k : weight c x ≤ 10) (l : weight c y ≤ 10)
    (eq : hidden b c u x = hidden b c u y) : x = y := by
  by_contra ne
  let s := supp c x ∪ supp c y
  have fit (w : hidden b c u x) : onSet sᶜ ((b.comp (ruling u)) w.val) := by
    intro i no
    have h : i ∈ s := by simpa using no
    rcases mem_union.mp h with h|h
    · exact congrFun (LinearMap.mem_ker.mp w.property) ⟨i,h⟩
    exact congrFun (LinearMap.mem_ker.mp (show w.val ∈ hidden b c u y by rw [← eq]; exact w.property))
      ⟨i,h⟩
  have size := residual_cost (f.pb u f.row).1 f.col (Setup.contains m) fit
  have wt : 6 ≤ (ones (b.comp (ruling u)) univ v).card ∧
      (ones (b.comp (ruling u)) univ v).card ≤ 7 := f.window
  rw [card_compl] at size
  have mx : onSet s (c x) := fun _ no => miss fun j => no (mem_union_left _ j)
  have my : onSet s (c y) := fun _ no => miss fun j => no (mem_union_right _ j)
  have bound := area mx my
  have w₁ := (f.left_rule r).low
  have w₂ := (f.left_rule q).low
  have w₃ := f.low _ ((Square.add_zero_iff _ _).not.mpr ne)
  have dx := f.short_room m r k
  have dy := f.short_room n q l
  rw [← eq] at dy
  have h := (f.room m).2.1
  have lim := f.card
  dsimp only at size
  have enough : s.card = 12 ∧ weight c x = 9 ∧ weight c y = 9 := by omega
  have zx := dx.2.2 enough.2.1
  have zy := dy.2.2 enough.2.2
  have d := exact_charge f.exact.cycle.cycle (fits c x)
  rw [charge_labels] at d
  change depth a c x + labelRank (labels a (nullPlane x)) c x + 4*rk x = 16 at d
  have high := common_depth a (show supp c x ⊆ s from subset_union_left)
  change depth a c x + weight c x ≤ finrank F (away a s) + s.card at high
  have same := same_null_on f.exact mx my r q (by omega)
  rw [← same] at zy
  let g := labels a (nullPlane x)
  have zero : finrank F (marks g s) = 0 := by
    unfold s
    rw [marks_union,Submodule.finrank_eq_zero.mp (show finrank F (marks g (supp c x)) = 0 from zx),
      Submodule.finrank_eq_zero.mp (show finrank F (marks g (supp c y)) = 0 from zy)]
    simp
  have := (label_bound f.ta f.card (right_dim r) s).1 zero.le
  omega

theorem eight_limit (sub : U ≤ neighbour b c u v) : (batch c U 2 8).card ≤ 1 := by
  apply card_le_one.mpr
  intro x mx y my
  obtain ⟨ax,r,k⟩ := mem_batch.mp mx
  obtain ⟨ay,q,l⟩ := mem_batch.mp my
  have a : weight c x ≤ 10 := by omega
  have d : weight c y ≤ 10 := by omega
  apply f.same_short (sub ax) (sub ay) r q a d
  exact (Submodule.eq_top_of_finrank_eq ((f.short_room (sub ax) r a).2.1 k |>.trans vdim.symm)).trans
    (Submodule.eq_top_of_finrank_eq ((f.short_room (sub ay) q d).2.1 l |>.trans vdim.symm)).symm

theorem ten_limit (sub : U ≤ neighbour b c u v) : (batch c U 2 10).card ≤ 8 := by
  let A := batch c U 2 10
  let K := (Submodule.span F {v}).dualAnnihilator
  obtain ⟨inst,sz⟩ := binary_size K
  have k := Subspace.finrank_add_finrank_dualAnnihilator_eq (Submodule.span F {v})
  rw [finrank_span_singleton f.col,vdim] at k
  change 1 + finrank F K = _ at k
  rw [show finrank F K = 3 by omega] at sz
  have key (x : A) : ∃ l : K, l.val.ker = hidden b c u x.val := by
    obtain ⟨m,r,n⟩ := mem_batch.mp x.property
    let H := hidden b c u x.val
    have inc : Submodule.span F {v} ≤ H :=
      (Submodule.span_singleton_le_iff_mem _ _).mpr (Setup.contains (sub m))
    by_cases full : H = ⊤
    · exact ⟨0,by change (0 : D V).ker = H; rw [LinearMap.ker_zero,full]⟩
    have d : finrank F H = 3 := by
      have lo : 3 ≤ finrank F H := (f.short_room (sub m) r n).1
      have hi := (Submodule.finrank_le H).trans vdim.le
      by_contra h
      exact full (Submodule.eq_top_of_finrank_eq (by rw [vdim]; omega))
    have dim := Subspace.finrank_add_finrank_dualAnnihilator_eq H
    rw [d,vdim] at dim
    obtain ⟨l,a,ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p:=H.dualAnnihilator)
      (by intro t; rw [t,finrank_bot] at dim; omega)
    have t := Dual.finrank_ker_add_one_of_ne_zero ne
    rw [vdim] at t
    have zero : H ≤ l.ker :=
      fun _ h => LinearMap.mem_ker.mpr ((Submodule.mem_dualAnnihilator _).mp a _ h)
    have ok : l ∈ K := (Submodule.mem_dualAnnihilator _).mpr fun y h =>
      (Submodule.mem_dualAnnihilator _).mp a y (inc h)
    exact ⟨⟨l,ok⟩,(Submodule.eq_of_le_of_finrank_eq zero (by omega)).symm⟩
  choose z e using key
  have inj : Function.Injective z := by
    intro x y eq
    obtain ⟨mx,r,n⟩ := mem_batch.mp x.property
    obtain ⟨my,q,h⟩ := mem_batch.mp y.property
    apply Subtype.ext
    apply f.same_short (sub mx) (sub my) r q n h
    rw [← e,← e,eq]
  have k := Fintype.card_le_of_injective z inj
  rw [Fintype.card_coe,sz] at k
  exact k

end Scene
end

-- EarlyMiddle
/-! Work one image plane at a time. The labels surviving in a sum generate
both sets of labels modulo their intersection. -/
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)}
  {u v t w : V} {x y z : M} {U H : Space} {s : Finset I}

variable {P : Submodule F V} {A : Finset M}

theorem key_zero : t ∈ leftKey x ↔ mv (transpose4 x) t = 0 := InvPair.null_iff _ _

theorem key_add (hx : P ≤ leftKey x) (hy : P ≤ leftKey y) : P ≤ leftKey (x+y) := by
  intro t m
  rw [key_zero,map_add,mv_sum,key_zero.mp (hx m),key_zero.mp (hy m),zero_add]

theorem key_dim (p : finrank F P = 2) (h : P ≤ leftKey x) : rk x ≤ 2 := by
  have d := dims (rev (lineOf x))
  change height (lineOf x) + finrank F (orth (rev (lineOf x))) = 4 at d
  rw [height_line,rev_line] at d
  have k : 2 ≤ finrank F (orth (lineOf (transpose4 x))) := p.ge.trans (Submodule.finrank_mono h)
  exact Nat.le_of_add_le_add_right ((Nat.add_le_add_left k (rk x)).trans d.le : rk x + 2 ≤ 2 + 2)

theorem key_eq (p : finrank F P = 2) (h : P ≤ leftKey x) (r : rk x = 2) :
    P = leftKey x := Submodule.eq_of_le_of_finrank_eq h (p.trans (left_dim r).symm)

theorem mark_xor {X : Type} [AddCommGroup X] [Module F X] [FiniteDimensional F X]
    (g : X →ₗ[F] (I → F)) (c : M →ₗ[F] (I → F)) (x y : M) :
    let S := marks g (supp c x)
    let T := marks g (supp c y)
    finrank F (S ⊔ T : Submodule F (D X)) ≤
      labelRank g c (x+y) + finrank F (S ⊓ T : Submodule F (D X)) := by
  intro S T
  let W := marks g (supp c (x+y))
  have sub : S ⊔ T ≤ W ⊔ (S ⊓ T) := by
    unfold S T
    rw [← marks_union]
    apply marks_le.mpr
    intro i m
    by_cases j : i ∈ supp c x ∩ supp c y
    · have z : mark g i ∈ S ⊓ T := ⟨marked (mem_inter.mp j).1,marked (mem_inter.mp j).2⟩
      exact (le_sup_right : S ⊓ T ≤ W ⊔ (S ⊓ T)) z
    have xor : i ∈ supp c (x+y) := by
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      rw [map_add,Pi.add_apply]
      rcases mem_union.mp m with h|h
      · rw [(mem_filter.mp h).2,miss (show i ∉ supp c y from fun k => j (mem_inter.mpr ⟨h,k⟩)),add_zero]
      rw [(mem_filter.mp h).2,miss (show i ∉ supp c x from fun k => j (mem_inter.mpr ⟨k,h⟩)),zero_add]
    exact (le_sup_left : W ≤ W ⊔ (S ⊓ T)) (marked xor)
  have a := Submodule.finrank_mono sub
  have b := Submodule.finrank_sup_add_finrank_inf_eq W (S ⊓ T)
  change _ ≤ finrank F W + _
  omega

theorem union_budget (c : M →ₗ[F] (I → F)) (x y : M) :
    weight c x + weight c y + weight c (x+y) ≤ 2 * (supp c x ∪ supp c y).card :=
  area (fun _ n => miss fun m => n (mem_union_left _ m))
    (fun _ n => miss fun m => n (mem_union_right _ m))

namespace Scene
variable (f : Scene a b c u v)
include f

theorem key_mem (m : x ∈ neighbour b c u v) : u ∈ leftKey x := by
  rw [key_zero,see_row]
  exact f.kills m

theorem by_plane {k : ℕ} (mem : ∀ x ∈ A, x ∈ neighbour b c u v)
    (rank : ∀ x ∈ A, rk x = 2)
    (per : ∀ P : Submodule F V, finrank F P = 2 → (A.filter fun x => leftKey x = P).card ≤ k) :
    A.card ≤ 7*k := by
  let Fm := fun x t => if t ∈ leftKey x then (1:ℕ) else 0
  have lower (x) (m : x ∈ A) : 2 ≤ ∑ t ∈ directions u, Fm x t := by
    simp only [Fm,sum_boole,Nat.cast_id]
    let T := univ.filter fun t => t ∈ leftKey x
    have sz : T.card = 4 := by
      have e := cardF (leftKey x)
      rw [left_dim (rank x m),Fintype.card_subtype] at e
      exact e
    have sub : (T.erase 0).erase u ⊆ (directions u).filter fun t => t ∈ leftKey x := by
      intro t mt
      simp only [T,directions,mem_erase,mem_filter,mem_univ] at mt ⊢
      tauto
    apply le_trans _ (card_le_card sub)
    have h := pred_card_le_card_erase (s:=T) (a:=(0 : V))
    have z := pred_card_le_card_erase (s:=T.erase 0) (a:=u)
    omega
  have upper (t) (m : t ∈ directions u) : (∑ x ∈ A, Fm x t) ≤ k := by
    simp only [Fm,sum_boole,Nat.cast_id]
    obtain ⟨n,p⟩ := mem_erase.mp m
    have d := plane_dim f.row (mem_erase.mp p).1 n.symm
    apply le_trans _ (per _ d)
    apply card_le_card
    intro x h
    obtain ⟨m,z⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨m,(key_eq d (sup_le
      ((Submodule.span_singleton_le_iff_mem _ _).mpr (f.key_mem (mem _ m)))
      ((Submodule.span_singleton_le_iff_mem _ _).mpr z)) (rank _ m)).symm⟩
  have l := sum_le_sum lower
  rw [sum_comm] at l
  have t := l.trans (sum_le_sum upper)
  simp only [sum_const,smul_eq_mul,direction_count f.row] at t
  omega

theorem key_rule (p : finrank F P = 2) (h : P ≤ leftKey x) (r : rk x = 2) :
    SizeRule (leftLabels b P) c x := by rw [key_eq p h r]; exact f.left_rule r

theorem key_light (p : finrank F P = 2) (h : P ≤ leftKey x) (nz : x ≠ 0)
    (w : weight c x ≤ 14)
    (charge : weight c x ≥ 8 → 4 ≤ labelRank (leftLabels b P) c x) : rk x = 1 := by
  have n := InvPair.nz_rank nz
  have d := key_dim p h
  by_contra bad
  have q := f.key_rule p h (show rk x = 2 by omega)
  have := q.i14 w
  have := charge q.low
  omega

theorem middle_pair (p : finrank F P = 2) (hx : P ≤ leftKey x) (hy : P ≤ leftKey y)
    (rx : rk x = 2) (ry : rk y = 2) (wx : 11 ≤ weight c x ∧ weight c x ≤ 12)
    (wy : 11 ≤ weight c y ∧ weight c y ≤ 12) (ne : x ≠ y) :
    rk (x+y) = 1 ∧ weight c (x+y) ≤ 14 := by
  let g := leftLabels b P
  let S := marks g (supp c x)
  let T := marks g (supp c y)
  have dx : finrank F S ≤ 2 := (f.key_rule p hx rx).i12 wx.2
  have dy : finrank F T ≤ 2 := (f.key_rule p hy ry).i12 wy.2
  have k := Submodule.finrank_sup_add_finrank_inf_eq S T
  have sizes := label_bound f.tb f.card p (supp c x ∪ supp c y)
  rw [marks_union] at sizes
  have b := union_budget c x y
  have e := mark_xor g c x y
  change CapAt _ (finrank F (S ⊔ T : Submodule F _)) at sizes
  have lo := sizes.2.2.2.1
  have hi := sizes.2.2.2.2.1
  dsimp only at e
  have w : weight c (x+y) ≤ 14 := by omega
  refine ⟨f.key_light p (key_add hx hy) ((Square.add_zero_iff _ _).not.mpr ne) w ?_,w⟩
  intro s
  change 4 ≤ labelRank g c (x+y)
  unfold S T at *
  omega

theorem through12 (sub : U ≤ neighbour b c u v) : (batch c U 2 12).card ≤ 22 := by
  let A := batch c U 2 12
  let B := A.filter fun x => 11 ≤ weight c x
  have m (x) (h : x ∈ B) := mem_batch.mp (mem_filter.mp h).1
  have q : B.card ≤ 7*2 := by
    refine f.by_plane (fun _ h => sub (m _ h).1) (fun _ h => (m _ h).2.1) ?_
    intro P d
    apply tiny f.pc
    intro x hx y hy ne
    obtain ⟨i,ex⟩ := mem_filter.mp hx
    obtain ⟨j,ey⟩ := mem_filter.mp hy
    exact f.middle_pair d ex.ge ey.ge (m _ i).2.1 (m _ j).2.1
      ⟨(mem_filter.mp i).2,(m _ i).2.2⟩ ⟨(mem_filter.mp j).2,(m _ j).2.2⟩ ne
  have cover : A ⊆ batch c U 2 10 ∪ B := by
    intro x h
    obtain ⟨a,b,k⟩ := mem_batch.mp h
    by_cases n : weight c x ≤ 10
    · exact mem_union_left _ (mem_batch.mpr ⟨a,b,n⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨h,by omega⟩)
  have bound := (card_le_card cover).trans (card_union_le _ _)
  have small := f.ten_limit sub
  change A.card ≤ 22
  omega

end Scene
end

-- EarlyCore
/-! Fixed-image rank-two words at fourteen have saturated three-dimensional label spans. -/
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)}
  {u v t w : V} {x y z : M} {U H : Space} {s : Finset I}

variable {X : Type} [AddCommGroup X] [Module F X]
abbrev seen (g : X →ₗ[F] (I → F)) (c : M →ₗ[F] (I → F)) (x : M) :=
  marks g (supp c x)

def zeroes (g : X →ₗ[F] (I → F)) : Finset I := univ.filter fun j => mark g j = 0

def core (g : X →ₗ[F] (I → F)) (i : I) : Finset I :=
  univ.filter fun j => mark g j = 0 ∨ mark g j = mark g i

structure Fourteen (c : M →ₗ[F] (I → F)) (P : Submodule F V) (x : M) : Prop where
  key : P ≤ leftKey x
  rank : rk x = 2
  wt : weight c x = 14

def meets (c : M →ₗ[F] (I → F)) (x y : M) := weight c (x+y) ≤ 6

def usesAt (c : M →ₗ[F] (I → F)) (P : Submodule F V) (i : I) (x : M) : Prop :=
  Fourteen c P x ∧ i ∈ supp c x

theorem sym_meets (m : meets c x y) : meets c y x := by
  unfold meets at *
  rwa [add_comm]

theorem overlap (c : M →ₗ[F] (I → F)) (x y : M) :
    weight c (x+y) + 2 * (supp c x ∩ supp c y).card = weight c x + weight c y :=
  (TwentyOne.hit_pair (c.domRestrict ⊤) ⟨x,Submodule.mem_top⟩ ⟨y,Submodule.mem_top⟩).1

namespace Scene
variable (f : Scene a b c u v) {P : Submodule F V} (p : finrank F P = 2)
  {i : I}
include f p

local notation "Λ" => leftLabels b P

theorem exact_dim (hx : Fourteen c P x) : finrank F (seen Λ c x) = 3 :=
  (f.key_rule p hx.key hx.rank).exact14 hx.wt

theorem saturated (hx : Fourteen c P x) : i ∈ supp c x ↔ mark Λ i ∈ seen Λ c x := by
  refine ⟨fun m => marked m,fun h => ?_⟩
  by_contra no
  have inc : marks Λ (insert i (supp c x)) ≤ seen Λ c x := by
    apply marks_le.mpr
    intro j m
    rcases mem_insert.mp m with rfl|m
    · exact h
    exact marked m
  have z := (label_bound f.tb f.card p _).2.2.2.1
    ((Submodule.finrank_mono inc).trans_eq (f.exact_dim p hx))
  rw [card_insert_of_notMem no,show (supp c x).card = 14 from hx.wt] at z
  omega

theorem core_sub (hx : usesAt c P i x) : core Λ i ⊆ supp c x := by
  intro j m
  rw [f.saturated p hx.1]
  rcases (mem_filter.mp m).2 with z|z
  · rw [z]; exact Submodule.zero_mem _
  rw [z]
  exact marked hx.2

theorem core_pair (ni : mark Λ i ≠ 0) (hx : usesAt c P i x) (hy : usesAt c P i y) :
    meets c x y ∨
     ((supp c x ∩ supp c y = core Λ i) ∧ 6 ≤ (core Λ i).card ∧
      4 ≤ labelRank Λ c (x+y)) := by
  let S := seen Λ c x
  let T := seen Λ c y
  let Q := Submodule.span F {mark Λ i}
  have sub : Q ≤ S ⊓ T :=
    (Submodule.span_singleton_le_iff_mem _ _).mpr ⟨marked hx.2,marked hy.2⟩
  have d : finrank F Q = 1 := finrank_span_singleton ni
  have dl : finrank F S = 3 := f.exact_dim p hx.1
  have dr : finrank F T = 3 := f.exact_dim p hy.1
  have k := Submodule.finrank_sup_add_finrank_inf_eq S T
  have sk := Submodule.finrank_mono sub
  have cap := label_bound f.tb f.card p (supp c x ∪ supp c y)
  rw [marks_union] at cap
  change CapAt _ (finrank F (S ⊔ T : Submodule F _)) at cap
  have sz := union_budget c x y
  rw [hx.1.wt,hy.1.wt] at sz
  by_cases big : 2 ≤ finrank F (S ⊓ T : Submodule F _)
  · have a := cap.2.2.2.2.1 (by omega)
    left
    unfold meets
    omega
  have eq : Q = S ⊓ T := Submodule.eq_of_le_of_finrank_eq sub (by omega)
  have both : supp c x ∩ supp c y = core Λ i := by
    refine Subset.antisymm ?_ (subset_inter (f.core_sub p hx) (f.core_sub p hy))
    intro j m
    have t : mark Λ j ∈ Q := by
      rw [eq]
      exact ⟨marked (mem_inter.mp m).1,marked (mem_inter.mp m).2⟩
    exact mem_filter.mpr ⟨mem_univ _,on_line t⟩
  have w := cap.2.2.2.2.2 (by omega)
  have o := overlap c x y
  rw [both,hx.1.wt,hy.1.wt] at o
  have e := mark_xor Λ c x y
  change finrank F (S ⊔ T : Submodule F _) ≤
    labelRank Λ c (x+y) + finrank F (S ⊓ T : Submodule F _) at e
  exact Or.inr ⟨both,by omega,by omega⟩

theorem narrow_core (ni : mark Λ i ≠ 0) (neq : (core Λ i).card ≠ 6)
    {A : Finset M} (uses : ∀ x ∈ A, usesAt c P i x) : A.card ≤ 2 := by
  apply tiny f.pc
  intro x mx y my ne
  obtain hx := uses x mx
  obtain hy := uses y my
  have pair := f.core_pair p ni hx hy
  have wt : weight c (x+y) ≤ 14 := by
    rcases pair with k|⟨e,s,_⟩
    · exact k.trans (by decide : 6 ≤ 14)
    have a := overlap c x y
    rw [e,hx.1.wt,hy.1.wt] at a
    omega
  refine ⟨f.key_light p (key_add hx.1.key hy.1.key)
    ((Square.add_zero_iff _ _).not.mpr ne) wt ?_,wt⟩
  intro h
  exact (pair.resolve_left (fun k => (by unfold meets at k; omega))).2.2

end Scene
end

-- EarlyPairs
/-! In the borderline case the users of a nonzero label share six positions.
No two disjoint pairs of these users can both be at distance six. -/
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)}
  {u v t w : V} {x y z : M} {U H : Space} {s : Finset I}

variable {X : Type} [AddCommGroup X] [Module F X] [FiniteDimensional F X]

private theorem too_many {p q r s : X} {Q : Submodule F X}
    (dim : finrank F Q ≤ 2) (hp : p ∈ Q) (hq : q ∈ Q) (hr : r ∈ Q) (hs : s ∈ Q)
    (np : p ≠ 0) (nq : q ≠ 0) (nr : r ≠ 0) (ns : s ≠ 0)
    (pq : p ≠ q) (pr : p ≠ r) (ps : p ≠ s) (qr : q ≠ r) (qs : q ≠ s) (rs : r ≠ s) :
    False := by
  obtain ⟨inst,_⟩ := binary_size X
  have inc : ({p,q,r,s,0} : Finset X) ⊆ univ.filter (fun x : X => x ∈ Q) := by
    intro x m
    simp only [mem_insert,mem_singleton] at m
    rcases m with rfl|rfl|rfl|rfl|rfl <;> simp [hp,hq,hr,hs]
  have sz := card_le_card inc
  rw [← Fintype.card_subtype,cardF,card_insert_of_notMem (by simp [pq,pr,ps,np]),
    card_insert_of_notMem (by simp [qr,qs,nq]),card_insert_of_notMem (by simp [rs,nr]),
    card_insert_of_notMem (by simp [ns]),card_singleton] at sz
  have k := Nat.pow_le_pow_right (by decide : 0 < 2) dim
  omega

theorem mark_hit {i : I} (mx : i ∈ supp c x) (my : i ∉ supp c y) : i ∈ supp c (x+y) := by
  apply mem_filter.mpr
  exact ⟨mem_univ _,by rw [map_add,Pi.add_apply,(mem_filter.mp mx).2,miss my,add_zero]⟩

namespace Scene
variable (f : Scene a b c u v) {P : Submodule F V} (p : finrank F P = 2)
  {i : I} {w : M}
include f

local notation "Λ" => leftLabels b P

theorem close_rank (n : x ≠ y) (h : meets c x y) : rk (x+y) = 1 := by
  have u := (test_budget f.exact (x+y)).1
  have l := InvPair.nz_rank ((Square.add_zero_iff x y).not.mpr n)
  unfold meets at h
  omega

include p

theorem remote (ni : mark Λ i ≠ 0) (_hx : usesAt c P i x) (hy : usesAt c P i y)
    (hz : usesAt c P i z) (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (d : meets c x y) : ¬ meets c x z := by
  intro h
  have a := f.close_rank xy.symm (sym_meets d)
  have b := f.close_rank xz h
  have e : y+x+(x+z) = y+z := by rw [← add_assoc,add_assoc y,twice,add_zero]
  have u := overlap c (y+x) (x+z)
  rw [e] at u
  have r := sym_meets d
  unfold meets at d h r
  have k : rk (y+z) = 1 := by
    refine f.key_light p (key_add hy.1.key hz.1.key)
      ((Square.add_zero_iff _ _).not.mpr yz) (by omega) ?_
    intro low
    exact ((f.core_pair p ni hy hz).resolve_left (by unfold meets; omega)).2.2
  have q := ruling44 f.pc (common_factor a b (by rw [e]; exact k))
  rw [e] at q
  omega

theorem endpoint {R : M} (ni : mark Λ i ≠ 0) (hx : usesAt c P i x) (hy : usesAt c P i y)
    (hz : usesAt c P i z) (hw : usesAt c P i w) (xy : x ≠ y) (xz : x ≠ z) (xw : x ≠ w)
    (yz : y ≠ z) (yw : y ≠ w) (d : meets c x y) (eq : R = x+y+(z+w)) :
    ∃ l ∈ seen Λ c R, l ≠ 0 ∧ l ∈ seen Λ c x ∧ l ∉ seen Λ c y ∧
      l ∉ seen Λ c z ∧ l ∉ seen Λ c w := by
  have ne : ¬supp c x ⊆ supp c y := fun le => xy
    (word_eq f.low (eq_of_subset_of_card_le le (hy.1.wt.trans hx.1.wt.symm).le))
  obtain ⟨j,m,n⟩ := not_subset.mp ne
  have outside (q : M) (hq : usesAt c P i q) (a : x ≠ q) (b : y ≠ q) : j ∉ supp c q := by
    intro t
    have e := ((f.core_pair p ni hx hq).resolve_left (f.remote p ni hx hy hq xy a b d)).1
    exact n (f.core_sub p hy (e ▸ mem_inter.mpr ⟨m,t⟩))
  have oz := outside _ hz xz yz
  have ow := outside _ hw xw yw
  have hit : j ∈ supp c R := by
    rw [eq]
    apply mark_hit (mark_hit m n)
    intro t
    have f : c (z+w) j = 1 := (mem_filter.mp t).2
    rw [map_add,Pi.add_apply,miss oz,miss ow,add_zero] at f
    exact zero_ne_one f
  have missy := (f.saturated p hy.1).not.mp n
  exact ⟨mark Λ j,marked hit,fun e => missy (e.symm ▸ Submodule.zero_mem _),
    marked m,missy,(f.saturated p hz.1).not.mp oz,(f.saturated p hw.1).not.mp ow⟩

theorem no_two_pairs (ni : mark Λ i ≠ 0) (hx : usesAt c P i x) (hy : usesAt c P i y)
    (hz : usesAt c P i z) (hw : usesAt c P i w)
    (xy : x ≠ y) (xz : x ≠ z) (xw : x ≠ w) (yz : y ≠ z) (yw : y ≠ w) (zw : z ≠ w)
    (d : meets c x y) (e : meets c z w) : False := by
  let R := x+y+(z+w)
  obtain ⟨p₁,a₁,n₁,h₁,h₂,h₃,h₄⟩ := f.endpoint (R:=R) p ni hx hy hz hw xy xz xw yz yw d rfl
  obtain ⟨p₂,a₂,n₂,k₂,_,k₃,k₄⟩ := f.endpoint (R:=R) p ni hy hx hz hw xy.symm yz yw xz xw
    (sym_meets d) (by unfold R; rw [add_comm y x])
  obtain ⟨p₃,a₃,n₃,l₃,l₄,_,_⟩ := f.endpoint (R:=R) p ni hz hw hx hy zw xz.symm yz.symm
    xw.symm yw.symm e (add_comm _ _)
  obtain ⟨p₄,a₄,n₄,m₄,_,_,_⟩ := f.endpoint (R:=R) p ni hw hz hx hy zw.symm xw.symm yw.symm
    xz.symm yz.symm (sym_meets e) (by unfold R; rw [add_comm w z,add_comm (x+y)])
  have key : P ≤ leftKey R := key_add (key_add hx.1.key hy.1.key) (key_add hz.1.key hw.1.key)
  have nz : R ≠ 0 := by
    intro h
    have ins : seen Λ c R ≤ (⊥ : Submodule F _) := by
      apply marks_le.mpr
      simp [h,supp,ones]
    exact n₁ (ins a₁)
  have rk2 : rk R = 2 := by
    have lo := InvPair.nz_rank nz
    have hi := key_dim p key
    by_contra bad
    have q := ruling44 f.pc (common_factor (f.close_rank xy d) (f.close_rank zw e)
      (show rk R = 1 by omega))
    have k := overlap c (x+y) (z+w)
    unfold meets at d e
    omega
  have len : weight c R ≤ 12 := by
    have k := overlap c (x+y) (z+w)
    unfold meets at d e
    unfold R
    omega
  have dim := (f.key_rule p key rk2).i12 len
  exact too_many dim a₁ a₂ a₃ a₄ n₁ n₂ n₃ n₄
    (fun h => h₂ (h.symm ▸ k₂)) (fun h => h₃ (h.symm ▸ l₃)) (fun h => h₄ (h.symm ▸ m₄))
    (fun h => k₃ (h.symm ▸ l₃)) (fun h => k₄ (h.symm ▸ m₄)) (fun h => l₄ (h.symm ▸ m₄))

end Scene
end

-- EarlyUsers
/-! A nonzero label occurs in at most four of the fourteen-position supports.
If its common positions do not number six, at most two users are possible. -/
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)}
  {u v t w : V} {x y z : M} {U H : Space} {s : Finset I}

namespace Scene
variable (f : Scene a b c u v) {P : Submodule F V} (p : finrank F P = 2)
  {i : I} {A : Finset M}
include f

abbrev free (b : M →ₗ[F] (I → F)) (u v : V) := (supp b (ruling u v))ᶜ

theorem free_size : (free b u v).card ≤ 36 := by
  rw [free,card_compl]
  have n := f.card
  have w := f.window
  unfold weight at w
  omega

omit f in
theorem in_free (m : x ∈ neighbour b c u v) : supp c x ⊆ free b u v := by
  intro i h
  exact mem_compl.mpr fun k => one_ne_zero ((mem_filter.mp h).2.symm.trans (away_iff.mp m i k))

include p
local notation "Λ" => leftLabels b P

theorem unpaired (ni : mark Λ i ≠ 0) (h : (core Λ i).card = 6)
    (uses : ∀ x ∈ A, usesAt c P i x) (sub : ∀ x ∈ A, x ∈ neighbour b c u v)
    (apart : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → ¬ meets c x y) : A.card ≤ 3 := by
  rcases A.eq_empty_or_nonempty with rfl|⟨x,m⟩
  · simp
  let tail := fun y => supp c y \ core Λ i
  have size (y) (my : y ∈ A) : (tail y).card = 8 := by
    rw [show tail y = supp c y \ core Λ i from rfl,card_sdiff_of_subset (f.core_sub p (uses y my)),
      h,show (supp c y).card = 14 from (uses y my).1.wt]
  have many : (A.biUnion tail).card = A.card * 8 := by
    rw [card_biUnion,Finset.sum_eq_card_nsmul size,smul_eq_mul]
    intro y my z mz ne
    have eq := ((f.core_pair p ni (uses y my) (uses z mz)).resolve_left
      (apart _ my _ mz ne)).1
    refine disjoint_left.mpr fun j h k => ?_
    obtain ⟨n,t⟩ := mem_sdiff.mp h
    exact t (eq ▸ mem_inter.mpr ⟨n,(mem_sdiff.mp k).1⟩)
  have bound : A.biUnion tail ⊆ free b u v \ core Λ i := by
    intro j hj
    obtain ⟨y,my,h⟩ := mem_biUnion.mp hj
    obtain ⟨n,t⟩ := mem_sdiff.mp h
    exact mem_sdiff.mpr ⟨in_free (sub y my) n,t⟩
  have cap := card_le_card bound
  rw [many,card_sdiff_of_subset ((f.core_sub p (uses x m)).trans (in_free (sub x m))),h] at cap
  have := f.free_size
  omega

theorem users4 (ni : mark Λ i ≠ 0)
    (uses : ∀ x ∈ A, usesAt c P i x) (sub : ∀ x ∈ A, x ∈ neighbour b c u v) : A.card ≤ 4 := by
  by_cases h : (core Λ i).card = 6
  · by_cases apart : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → ¬ meets c x y
    · exact (f.unpaired p ni h uses sub apart).trans (by decide)
    push Not at apart
    obtain ⟨x,mx,y,my,xy,m⟩ := apart
    have small : (A.erase x).card ≤ 3 := by
      refine f.unpaired p ni h (fun _ k => uses _ (mem_erase.mp k).2)
        (fun _ k => sub _ (mem_erase.mp k).2) ?_
      intro z mz w mw zw e
      obtain ⟨xz,hz⟩ := mem_erase.mp mz
      obtain ⟨xw,hw⟩ := mem_erase.mp mw
      by_cases yz : y = z
      · subst z
        exact f.remote p ni (uses y my) (uses x mx) (uses w hw)
          xy.symm zw xw.symm (sym_meets m) e
      by_cases yw : y = w
      · subst w
        exact f.remote p ni (uses y my) (uses x mx) (uses z hz)
          xy.symm zw.symm xz.symm (sym_meets m) (sym_meets e)
      exact f.no_two_pairs p ni (uses x mx) (uses y my) (uses z hz) (uses w hw)
        xy xz.symm xw.symm yz yw zw m e
    rw [card_erase_of_mem mx] at small
    omega
  exact (f.narrow_core p ni h uses).trans (by decide)

end Scene
end

-- EarlyFourteenRate
/-! Count fourteens per image plane directly. At exactly five zero labels,
at most seven nonzero positions of each support carry a singleton label.
The others receive double weight because they have at most two users. -/
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)}
  {u v t w : V} {x y z : M} {U H : Space} {s : Finset I}

variable {X : Type} [AddCommGroup X] [Module F X] [FiniteDimensional F X]
  {g : X →ₗ[F] (I → F)} {i j : I}

def rate (g : X →ₗ[F] (I → F)) (i : I) : ℕ :=
  1 + if (core g i).card = 6 then 0 else 1

def tariff14 (z : ℕ) : ℕ :=
  if z ≤ 4 then 14-z else if z = 5 then 11 else 2*(14-z)

theorem zero_bound (cap : Limits g) : (zeroes g).card ≤ 9 := by
  have sub : marks g (zeroes g) ≤ ⊥ := marks_le.mpr fun _ m => (mem_filter.mp m).2
  apply (cap _).1
  rw [bot_unique sub,finrank_bot]

omit [FiniteDimensional F X] in
theorem core_in (g : X →ₗ[F] (I → F)) (i : I) : zeroes g ⊆ core g i :=
  fun _ m => mem_filter.mpr ⟨mem_univ _,Or.inl (mem_filter.mp m).2⟩

omit [FiniteDimensional F X] in
theorem core_more (g : X →ₗ[F] (I → F)) (h : i ∉ zeroes g) :
    (zeroes g).card + 1 ≤ (core g i).card := by
  rw [← card_insert_of_notMem h]
  exact card_le_card (insert_subset (mem_filter.mpr ⟨mem_univ _,Or.inr rfl⟩) (core_in _ _))

omit [FiniteDimensional F X] in
theorem core_single (five : (zeroes g).card = 5) (six : (core g i).card = 6)
    (hi : i ∉ zeroes g) (hj : j ∉ zeroes g) (h : mark g i = mark g j) : i = j := by
  have eq : insert i (zeroes g) = core g i := by
    apply eq_of_subset_of_card_le
    · exact insert_subset (mem_filter.mpr ⟨mem_univ _,Or.inr rfl⟩) (core_in _ _)
    rw [card_insert_of_notMem hi,five,six]
  have m : j ∈ core g i := mem_filter.mpr ⟨mem_univ _,Or.inr h.symm⟩
  rw [← eq] at m
  exact ((mem_insert.mp m).resolve_right hj).symm

theorem singleton_bound (five : (zeroes g).card = 5)
    (d : finrank F (seen g c x) = 3) :
    ((supp c x \ zeroes g).filter fun i => (core g i).card = 6).card ≤ 7 := by
  obtain ⟨inst,_⟩ := binary_size (D X)
  let A := (supp c x \ zeroes g).filter fun i => (core g i).card = 6
  have inj : Set.InjOn (mark g) A := by
    intro i hi j hj eq
    have m := mem_filter.mp hi
    have n := mem_filter.mp hj
    exact core_single five m.2 (mem_sdiff.mp m.1).2 (mem_sdiff.mp n.1).2 eq
  have absent : 0 ∉ A.image (mark g) := by
    intro m
    obtain ⟨i,h,e⟩ := mem_image.mp m
    exact (mem_sdiff.mp (mem_filter.mp h).1).2 (mem_filter.mpr ⟨mem_univ _,e⟩)
  have inc : insert 0 (A.image (mark g)) ⊆ univ.filter fun l => l ∈ seen g c x := by
    intro l m
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    rcases mem_insert.mp m with rfl|n
    · exact Submodule.zero_mem _
    obtain ⟨i,h,rfl⟩ := mem_image.mp n
    exact marked (mem_sdiff.mp (mem_filter.mp h).1).1
  have size := card_le_card inc
  rw [card_insert_of_notMem absent,card_image_of_injOn inj,← Fintype.card_subtype,cardF,d] at size
  change A.card ≤ 7
  omega

theorem min_rate (d : finrank F (seen g c x) = 3)
    (wt : weight c x = 14) (sub : zeroes g ⊆ supp c x) :
    tariff14 (zeroes g).card ≤ ∑ i ∈ supp c x \ zeroes g, rate g i := by
  let A := supp c x \ zeroes g
  let p := fun i => (core g i).card = 6
  have k : A.card = 14 - (zeroes g).card :=
    (card_sdiff_of_subset sub).trans (congrArg (· - (zeroes g).card) wt)
  have price : ∑ i ∈ A, rate g i = A.card + (A.filter fun i => ¬p i).card := by
    unfold rate
    rw [sum_add_distrib,sum_const,smul_eq_mul,mul_one]
    congr 1
    have e (i : I) : (if (core g i).card = 6 then 0 else 1 : ℕ) =
        if ¬p i then 1 else 0 := by simp [p]
    simp only [e,sum_boole,Nat.cast_id]
  change _ ≤ ∑ i ∈ A, rate g i
  rw [price]
  have both := card_filter_add_card_filter_not (s:=A) p
  unfold tariff14
  split
  · omega
  split
  next h =>
    have b : (A.filter p).card ≤ 7 := singleton_bound h d
    omega
  next z =>
    have none : A.filter p = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro i m
      obtain ⟨h,k⟩ := mem_filter.mp m
      have e := core_more g (mem_sdiff.mp h).2
      unfold p at k
      omega
    rw [none,card_empty] at both
    omega
end

-- EarlyCaps
/-! Double counting labeled positions in fourteen-position supports. -/
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)}
  {u v t w : V} {x y z : M} {U H : Space} {s : Finset I}

theorem arithmetic14 (z n : ℕ) (h : z ≤ 9)
    (lim : n * tariff14 z ≤ (36-z)*4) : n ≤ 12 := by
  interval_cases z <;> norm_num [tariff14] at lim <;> omega

namespace Scene
variable (f : Scene a b c u v) {P : Submodule F V} (p : finrank F P = 2)
  {i : I} {A : Finset M}
include f p

local notation "Λ" => leftLabels b P

theorem per_image (sub : ∀ x ∈ A, x ∈ neighbour b c u v)
    (mem : ∀ x ∈ A, Fourteen c P x) : A.card ≤ 12 := by
  rcases A.eq_empty_or_nonempty with rfl|⟨x,mx⟩
  · simp
  let Z := zeroes Λ
  let N := free b u v \ Z
  have inc (y) (m : y ∈ A) : Z ⊆ supp c y := by
    intro i mi
    rw [f.saturated p (mem y m),(mem_filter.mp mi).2]
    exact Submodule.zero_mem _
  have size : N.card ≤ 36-Z.card := by
    unfold N
    rw [card_sdiff_of_subset ((inc x mx).trans (in_free (sub x mx)))]
    exact Nat.sub_le_sub_right f.free_size _
  let g := fun y i => if i ∈ supp c y then rate Λ i else 0
  have lo (y) (my : y ∈ A) : tariff14 Z.card ≤ ∑ i ∈ N, g y i := by
    have eq : N.filter (fun i => i ∈ supp c y) = supp c y \ Z := by
      ext i
      simp only [N,mem_filter,mem_sdiff]
      exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨in_free (sub _ my) h.1,h.2⟩,h.1⟩⟩
    unfold g
    rw [← sum_filter,eq]
    exact min_rate (f.exact_dim p (mem _ my)) (mem _ my).wt (inc _ my)
  have hi (i) (mi : i ∈ N) : ∑ y ∈ A, g y i ≤ 4 := by
    have ni : mark Λ i ≠ 0 := fun h => (mem_sdiff.mp mi).2 (mem_filter.mpr ⟨mem_univ _,h⟩)
    let B := A.filter fun y => i ∈ supp c y
    have uses (y) (my : y ∈ B) : usesAt c P i y := ⟨mem _ (mem_filter.mp my).1,(mem_filter.mp my).2⟩
    unfold g
    rw [← sum_filter,sum_const,smul_eq_mul]
    change B.card * rate Λ i ≤ 4
    by_cases e : (core Λ i).card = 6
    · simpa only [rate,e,ite_true,add_zero,mul_one] using
        f.users4 p ni uses (fun _ h => sub _ (mem_filter.mp h).1)
    have small := f.narrow_core p ni e uses
    rw [rate,ite_eq_right e]
    omega
  have d := sum_le_sum lo
  rw [sum_comm] at d
  have bound := d.trans (sum_le_sum hi)
  simp only [sum_const,smul_eq_mul] at bound
  have z : Z.card ≤ 9 := zero_bound (label_bound f.tb f.card p)
  exact arithmetic14 _ _ z (bound.trans (Nat.mul_le_mul_right _ size))

omit p in
theorem through_two14 (sub : U ≤ neighbour b c u v) : (batch c U 2 14).card ≤ 108 := by
  let A := batch c U 2 14
  let B := A.filter fun x => weight c x = 14
  have m (x) (h : x ∈ B) := mem_batch.mp (mem_filter.mp h).1
  have q : B.card ≤ 7*12 := by
    refine f.by_plane (fun _ h => sub (m _ h).1) (fun _ h => (m _ h).2.1) ?_
    intro P d
    apply f.per_image d (fun _ h => sub (m _ (mem_filter.mp h).1).1)
    intro x hx
    obtain ⟨n,k⟩ := mem_filter.mp hx
    exact ⟨k.ge,(m _ n).2.1,(mem_filter.mp n).2⟩
  have cover : A ⊆ batch c U 2 12 ∪ B := by
    intro x h
    obtain ⟨a,b,k⟩ := mem_batch.mp h
    have no := (f.left_rule b).impossible.1
    by_cases n : weight c x ≤ 12
    · exact mem_union_left _ (mem_batch.mpr ⟨a,b,n⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨h,by omega⟩)
  have bound := (card_le_card cover).trans (card_union_le _ _)
  have small := f.through12 sub
  change A.card ≤ 108
  omega

omit p in
theorem caps (sub : U ≤ neighbour b c u v) : Caps c U := by
  have e := f.eight_limit sub
  exact ⟨fun _ _ r => (f.left_rule r).impossible,
    fun _ h r => (f.high (sub h) r).1,e,f.ten_limit sub,f.through12 sub,
    f.through_two14 sub,f.through14 sub,f.through15 sub,f.through16 sub e⟩

end Scene
end

-- EarlyEight
/-! Starting at six and ruling-plane support 22, with the two-by-four support
bounds and the four-dimensional limit on neighbours of a ruling plane. -/
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)}
  {u v t w : V} {x y z : M} {U H : Space} {s : Finset I}

structure Profile (a : M →ₗ[F] (I → F)) : Prop where
  plane : Plane22 a
  six : Six a
  table : Table a
  other : Table (a.comp transpose4)

theorem Profile.flip (p : Profile a) : Profile (a.comp transpose4) := by
  refine ⟨?_,p.six.flip,p.other,?_⟩
  · intro x n
    rw [flip_row,flip_col]
    exact (p.plane x n).symm
  have e : (a.comp transpose4).comp transpose4 = a := by ext; rfl
  rw [e]
  exact p.table

def Rooms (a b : M →ₗ[F] (I → F)) : Prop :=
  PlaneRoom a b ∧ PlaneRoom (b.comp transpose4) (a.comp transpose4)

theorem all_caps (e : Exact a b c) (n : Fintype.card I ≤ 42)
    (pa : Profile a) (pb : Profile b) (pc : Profile c)
    (small : PlaneRoom b c) : AllCaps b c := by
  intro u v nu nv lo hi U sub _
  have f : Scene a b c u v :=
    ⟨e,n,pa.plane,pb.plane,pc.plane,pc.six,pa.table,pb.other,small,nu,nv,lo,hi⟩
  exact f.caps sub

theorem advance22 (e : Exact a b c) (n : Fintype.card I ≤ 42)
    (pa : Profile a) (pb : Profile b) (pc : Profile c)
    (right : PlaneRoom b c) (left : PlaneRoom (b.comp transpose4) (a.comp transpose4)) :
    RankOneEight b :=
  advance e n pa.plane pc.plane pa.six pb.six pc.six (all_caps e n pa pb pc right)
    (all_caps e.reverse n pc.flip pb.flip pa.flip left)

theorem all_eight (e : Exact a b c) (n : Fintype.card I ≤ 42)
    (pa : Profile a) (pb : Profile b) (pc : Profile c)
    (ab : Rooms a b) (bc : Rooms b c) (ca : Rooms c a) :
    RankOneEight a ∧ RankOneEight b ∧ RankOneEight c :=
  ⟨advance22 e.cycle.cycle n pc pa pb ab.1 ca.2,
   advance22 e n pa pb pc bc.1 ab.2,
   advance22 e.cycle n pb pc pa ca.1 bc.2⟩
end

-- EarlyRoom
/-! An eleven-dimensional neighbour has at most four dimensions left if it
also avoids a second test on the same ruling. The argument works for any
plane in that ruling. -/
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)}
  {u v t w : V} {x y z : M} {U H : Space} {s : Finset I}

theorem pivot22 {l : V →ₗ[F] (I → F)} (lo : Lower l 2 22)
    (n : Fintype.card I ≤ 42) (sp : 18 ≤ s.card) :
    2 ≤ finrank F ((readAt s).comp l).range := by
  let g := (readAt s).comp l
  have d := g.finrank_range_add_finrank_ker
  rw [vdim] at d
  have tri : Lower l 3 26 := next_lower lo (by intro m a b; omega)
  change 2 ≤ finrank F g.range
  by_contra! bad
  obtain ⟨P,le,k⟩ := take_dim g.ker (show 3 ≤ finrank F g.ker by omega)
  have cost := tri P k sᶜ (fun z i m =>
    congrFun (LinearMap.mem_ker.mp (le z.property)) ⟨i,by simpa using m⟩)
  rw [card_compl] at cost
  omega

omit [Fintype I] in
private theorem height_min (tab : Table c) (fit : Fits c H s) (cap : s.card ≤ 20)
    (d : 4 ≤ finrank F H) : 3 ≤ height H := by
  by_contra! z
  have := tab _ _ fit (by omega)
  unfold floorD at this
  split at this <;> omega

private theorem base_of (pc : Profile c) (fit : Fits c H s) (cap : s.card ≤ 20)
    (d : 5 ≤ finrank F H) (ht : height H ≤ 3) : Base H := by
  refine ⟨d,le_antisymm ht (height_min pc.table fit cap (by omega)),?_⟩
  intro L le k
  have a : Fits c L s := fun _ m => fit _ (le m)
  have w := height_min pc.other (fits_flip a) cap (by rw [dim_rev]; exact k)
  unfold height at w
  rw [rev_rev] at w
  exact ⟨w,height_min pc.table a cap k⟩

theorem plane_room (e : Exact a b c) (n : Fintype.card I ≤ 42)
    (pa : Plane22 a) (pb : Plane22 b) (pc : Profile c) : PlaneRoom b c := by
  intro u nu P dim H sub
  by_contra! big
  let S := univ.filter fun i => ∃ v : P, b (ruling u v.val) i ≠ 0
  have high : 22 ≤ S.card := by
    apply (pb u nu).1 P dim
    intro v i m
    exact of_not_not fun z => m (mem_filter.mpr ⟨mem_univ i,v,z⟩)
  have fit : Fits c H Sᶜ := by
    intro x hx i m
    obtain ⟨v,k⟩ := (mem_filter.mp (show i ∈ S by simpa using m)).2
    exact away_iff.mp (sub v.val v.property hx) i
      (mem_filter.mpr ⟨mem_univ _,(binary_scalar _).resolve_left k⟩)
  obtain ⟨s,h,inc⟩ := trim fit
  have cost := card_le_card inc
  rw [card_compl] at cost
  have cap : s.card ≤ 20 := by omega
  obtain ⟨v,mv',nv⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p:=P)
    (by intro q; rw [q,finrank_bot] at dim; omega)
  have kill : H ≤ (rowAction u).ker := by
    intro x hx
    apply LinearMap.mem_ker.mpr
    apply miss_row e nv
    intro i k
    exact away_iff.mp (sub v mv' hx) i (mem_filter.mpr ⟨mem_univ _,(binary_scalar _).resolve_left k⟩)
  have mu : u ∈ orth (rev H) := by
    apply mem_orth.mpr
    rintro _ ⟨y,hy,rfl⟩
    rw [see_row]
    exact LinearMap.mem_ker.mp (kill hy)
  have ht : height H ≤ 3 := by
    have pos : 0 < finrank F (orth (rev H)) := by
      by_contra! no
      rw [Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero no)] at mu
      exact nu mu
    have := dims (rev H)
    unfold height
    omega
  have base := base_of pc (s:=s) (H:=H) (fun x m => on_actual h ⟨x,m⟩) cap big ht
  have ub := (LinearMap.finrank_range_le (evaluate H)).trans vdim.le
  change width H ≤ 4 at ub
  have lb := (base.four H le_rfl (by omega)).1
  by_cases w : width H = 4
  · have full := surplus H (by omega)
    have fee := pays e full h (imageRuling (0 : V)) (ruling u)
      (fun z v w => common_kills _ v w z.val (by ext; simp [mv]))
      (fun z x y => Audit43.kills x u y ⟨z.val,kill z.property⟩)
    have := pivot22 (pb u nu).1 n (s:=s) (by omega)
    omega
  have sq : Cost H 18 := by
    intro J inst g r t rep
    by_contra! bad
    exact short_square (show Formula H g r t from rep) base (by omega) (by omega)
  obtain ⟨t,mt,nt⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p:=orth H)
    (by intro z; have eq := dims H; rw [z,finrank_bot] at eq; omega)
  have fee := pays e sq h (imageRuling t) (ruling u)
    (fun z v w => common_kills _ v w z.val (mem_orth.mp mt _ z.property))
    (fun z x y => Audit43.kills x u y ⟨z.val,kill z.property⟩)
  have l := pivot22 (pa t nt).2 n (s:=s) (by omega)
  have r := pivot22 (pb u nu).1 n (s:=s) (by omega)
  omega

theorem rooms (e : Exact a b c) (n : Fintype.card I ≤ 42)
    (pa : Profile a) (pb : Profile b) (pc : Profile c) : Rooms b c :=
  ⟨plane_room e n pa.plane pb.plane pc,
    plane_room e.reverse.cycle.cycle n pa.flip.plane pc.flip.plane pb.flip⟩

theorem eight_from_six (e : Exact a b c) (n : Fintype.card I ≤ 42)
    (pa : Profile a) (pb : Profile b) (pc : Profile c) :
    RankOneEight a ∧ RankOneEight b ∧ RankOneEight c :=
  all_eight e n pa pb pc (rooms e.cycle.cycle n pc pa pb)
    (rooms e n pa pb pc) (rooms e.cycle n pb pc pa)
end

-- FirstRoom
/-! A plane in a ruling has at most four dimensions of neighbours when the
plane-support bound is 21. No lower bound on individual weights is needed. -/
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)}
  {u v t w : V} {x y z : M} {U H : Space} {s : Finset I}

structure Starter (a : M →ₗ[F] (I → F)) : Prop where
  plane : Planes a
  full : FullRulings a
  table : Table a
  other : Table (a.comp transpose4)

omit [Fintype I] in
theorem Starter.flip (p : Starter a) : Starter (a.comp transpose4) := by
  refine ⟨p.plane.flip,?_,p.other,?_⟩
  · intro x n
    rw [flip_row,flip_col]
    exact (p.full x n).symm
  have e : (a.comp transpose4).comp transpose4 = a := by ext; rfl
  rw [e]
  exact p.table

namespace Starter

omit [Fintype I] in
private theorem height_min (tab : Table c) (fit : Fits c H s) (cap : s.card ≤ 21)
    (d : 4 ≤ finrank F H) : 3 ≤ height H := by
  by_contra! z
  have := tab _ _ fit (by omega)
  unfold floorD at this
  split at this <;> omega

omit [Fintype I] in
private theorem base_of (pc : Starter c) (fit : Fits c H s) (cap : s.card ≤ 21)
    (d : 5 ≤ finrank F H) (ht : height H ≤ 3) : Base H := by
  refine ⟨d,le_antisymm ht (height_min pc.table fit cap (by omega)),?_⟩
  intro L le k
  have a : Fits c L s := fun _ m => fit _ (le m)
  have w := height_min pc.other (fits_flip a) cap (by rw [dim_rev]; exact k)
  unfold height at w
  rw [rev_rev] at w
  exact ⟨w,height_min pc.table a cap k⟩

theorem plane_room (e : Exact a b c) (n : Fintype.card I ≤ 42)
    (pa : Planes a) (pb : Planes b) (pc : Starter c) : PlaneRoom b c := by
  intro u nu P dim H sub
  by_contra! big
  let S := univ.filter fun i => ∃ v : P, b (ruling u v.val) i ≠ 0
  have high : 21 ≤ S.card := by
    apply (pb u nu).1 P dim
    intro v i m
    exact of_not_not fun z => m (mem_filter.mpr ⟨mem_univ i,v,z⟩)
  have fit : Fits c H Sᶜ := by
    intro x hx i m
    obtain ⟨v,k⟩ := (mem_filter.mp (show i ∈ S by simpa using m)).2
    exact away_iff.mp (sub v.val v.property hx) i
      (mem_filter.mpr ⟨mem_univ _,(binary_scalar _).resolve_left k⟩)
  obtain ⟨s,h,inc⟩ := trim fit
  have cost := card_le_card inc
  rw [card_compl] at cost
  have cap : s.card ≤ 21 := by omega
  obtain ⟨v,mv',nv⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p:=P)
    (by intro q; rw [q,finrank_bot] at dim; omega)
  have kill : H ≤ (rowAction u).ker := by
    intro x hx
    apply LinearMap.mem_ker.mpr
    apply miss_row e nv
    intro i k
    exact away_iff.mp (sub v mv' hx) i (mem_filter.mpr ⟨mem_univ _,(binary_scalar _).resolve_left k⟩)
  have mu : u ∈ orth (rev H) := by
    apply mem_orth.mpr
    rintro _ ⟨y,hy,rfl⟩
    rw [see_row]
    exact LinearMap.mem_ker.mp (kill hy)
  have ht : height H ≤ 3 := by
    have pos : 0 < finrank F (orth (rev H)) := by
      by_contra! no
      rw [Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero no)] at mu
      exact nu mu
    have := dims (rev H)
    unfold height
    omega
  have base := base_of pc (s:=s) (H:=H) (fun x m => on_actual h ⟨x,m⟩) cap big ht
  have ub := (LinearMap.finrank_range_le (evaluate H)).trans vdim.le
  change width H ≤ 4 at ub
  have lb := (base.four H le_rfl (by omega)).1
  by_cases w : width H = 4
  · have full := surplus H (by omega)
    have fee := pays e full h (imageRuling (0 : V)) (ruling u)
      (fun z v w => common_kills _ v w z.val (by ext; simp [mv]))
      (fun z x y => Audit43.kills x u y ⟨z.val,kill z.property⟩)
    have := two_pivots (pb u nu).1 n (s:=s) (by omega)
    omega
  have sq : Cost H 18 := by
    intro J inst g r t rep
    by_contra! bad
    exact short_square (show Formula H g r t from rep) base (by omega) (by omega)
  obtain ⟨t,mt,nt⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p:=orth H)
    (by intro z; have eq := dims H; rw [z,finrank_bot] at eq; omega)
  have fee := pays e sq h (imageRuling t) (ruling u)
    (fun z v w => common_kills _ v w z.val (mem_orth.mp mt _ z.property))
    (fun z x y => Audit43.kills x u y ⟨z.val,kill z.property⟩)
  have l := two_pivots (pa t nt).2 n (s:=s) (by omega)
  have r := two_pivots (pb u nu).1 n (s:=s) (by omega)
  omega

end Starter
end

-- FirstView
/-! Consequences of a word of least weight four or five in the middle slot. -/
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)}
  {u v t w : V} {x y z : M} {U H : Space} {s : Finset I}

structure View (a b c : M →ₗ[F] (I → F)) (u v : V) : Prop where
  exact : Exact a b c
  card : Fintype.card I ≤ 42
  pa : Planes a
  pb : Planes b
  pc : Planes c
  fa : FullRulings a
  low : ∀ x : M, x ≠ 0 → weight b (ruling u v) ≤ weight c x
  ta : Table a
  tb : Table (b.comp transpose4)
  small : PlaneRoom b c
  row : u ≠ 0
  col : v ≠ 0
  window : 4 ≤ weight b (ruling u v) ∧ weight b (ruling u v) ≤ 5

theorem ruling42 (pc : Planes c) (d : RulingPair x y) :
    42 ≤ weight c x + weight c y + weight c (x+y) := by
  let s := supp c x ∪ supp c y
  have mx : onSet s (c x) := fun _ n => miss fun t => n (mem_union_left _ t)
  have my : onSet s (c y) := fun _ n => miss fun t => n (mem_union_right _ t)
  have lo : 21 ≤ s.card := by
    obtain ⟨u,v,w,nu,nv,nw,ne,eq⟩ := d
    rcases eq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact pair_plane (pc u nu).1 nv nw ne mx my
    exact pair_plane (pc u nu).2 nv nw ne mx my
  have b := card_union_add_card_inter (supp c x) (supp c y)
  have k := (TwentyOne.hit_pair (c.domRestrict ⊤) ⟨x,Submodule.mem_top⟩ ⟨y,Submodule.mem_top⟩).1
  change weight c (x+y) + 2 * (supp c x ∩ supp c y).card = weight c x + weight c y at k
  unfold s at lo
  unfold weight at *
  omega

variable {D : Finset M}

theorem tiny13 (pc : Planes c)
    (pairs : ∀ x ∈ D, ∀ y ∈ D, x ≠ y → rk (x+y) = 1 ∧ weight c (x+y) ≤ 13) :
    D.card ≤ 2 := by
  rcases D.eq_empty_or_nonempty with rfl|⟨x,m⟩
  · simp
  have lim : (D.erase x).card ≤ 1 := by
    apply card_le_one.mpr
    intro y hy z hz
    obtain ⟨ny,my⟩ := mem_erase.mp hy
    obtain ⟨nz,mz⟩ := mem_erase.mp hz
    by_contra ne
    obtain ⟨p,a⟩ := pairs y my x m ny
    obtain ⟨q,b⟩ := pairs x m z mz nz.symm
    have e : y+x+(x+z) = y+z := by rw [← add_assoc,add_assoc y,twice,add_zero]
    have h := pairs y my z mz ne
    rw [← e] at h
    have := ruling42 pc (common_factor p q h.1)
    omega
  rw [card_erase_of_mem m] at lim
  omega

namespace View
variable (f : View a b c u v)
include f

theorem four (x : M) (n : x ≠ 0) : 4 ≤ weight c x := f.window.1.trans (f.low x n)

theorem word_eq (p : supp c x = supp c y) : x = y := by
  by_contra ne
  have nz : x+y ≠ 0 := (Square.add_zero_iff x y).not.mpr ne
  have eq : weight c (x+y) ≤ (∅ : Finset I).card := by
    apply fit_le
    intro i _
    rw [map_add,Pi.add_apply]
    by_cases m : i ∈ supp c x
    · have n : i ∈ supp c y := p ▸ m
      rw [(mem_filter.mp m).2,(mem_filter.mp n).2,twice]
    have n : i ∉ supp c y := by rwa [← p]
    rw [miss m,miss n,add_zero]
  have := f.four _ nz
  rw [card_empty] at eq
  omega

theorem kills (m : x ∈ neighbour b c u v) : rowAction u x = 0 := by
  apply miss_row f.exact f.col
  intro i n
  exact away_iff.mp m i (mem_filter.mpr ⟨mem_univ _,(binary_scalar _).resolve_left n⟩)

theorem room (m : x ∈ neighbour b c u v) :
    let d := finrank F (hidden b c u x)
    1 ≤ d ∧ d ≤ 4 ∧ (3 ≤ d → weight c x ≤ 13) ∧ (d = 4 → weight c x ≤ 9) ∧
    (weight b (ruling u v) = 4 → (3 ≤ d → weight c x ≤ 12) ∧ (d = 4 → weight c x ≤ 7)) := by
  intro d
  have z := residual_cost (f.pb u f.row).1 f.col (Setup.contains m) (out_of _ _ _)
  have wt : 4 ≤ (ones (b.comp (ruling u)) univ v).card ∧
      (ones (b.comp (ruling u)) univ v).card ≤ 5 := f.window
  rw [card_compl] at z
  have n := f.card
  have pos : 0 < finrank F (hidden b c u x) := by
    by_contra! bad
    have h := Setup.contains m
    rw [Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero bad)] at h
    exact f.col h
  have bnd := (Submodule.finrank_le (hidden b c u x)).trans vdim.le
  change _ ∧ _ ∧ _ ∧ _ ∧ ((ones (b.comp (ruling u)) univ v).card = 4 → _)
  unfold weight
  unfold d
  dsimp only at z
  omega

theorem shadow (m : x ∈ neighbour b c u v) :
    depth b c x + 4*rk x ≤ 12 + finrank F (hidden b c u x) := by
  let K := rev (lineOf x)
  have mu : u ∈ orth K := by
    apply mem_orth.mpr
    rintro _ ⟨y,h,rfl⟩
    rw [see_row]
    rcases on_line h with rfl|rfl
    · exact map_zero _
    exact f.kills m
  let L := ruled b u (supp c x)
  let g := (readAt (supp c x)).comp ((b.comp transpose4).comp (pack K))
  have sub : L.range ≤ g.range := by
    rintro _ ⟨y,rfl⟩
    let t := fun i => y i • (⟨u,mu⟩ : orth K)
    have eq : transpose4 (pack K t) = ruling u y := by ext; rfl
    refine ⟨t,?_⟩
    change readAt _ (b (transpose4 (pack K t))) = _
    rw [eq]
    rfl
  have d := L.finrank_range_add_finrank_ker
  rw [vdim] at d
  have sz : 4 ≤ charge (b.comp transpose4) K (supp c x) + finrank F (hidden b c u x) :=
    d.symm.le.trans (Nat.add_le_add (Submodule.finrank_mono sub) le_rfl)
  have g := exact_charge_right f.exact.cycle.cycle (fits c x)
  rw [height_line] at g
  unfold K at sz
  unfold depth
  omega

theorem left_rule (r : rk x = 2) : SizeRule (leftLabels b (leftKey x)) c x := by
  apply rules (label_bound f.tb f.card (left_dim r)) (label_bound f.ta f.card (right_dim r))
  rw [add_comm (labelRank _ _ _)]
  exact split_cost f.exact r

theorem right_rule (r : rk x = 2) : SizeRule (labels a (nullPlane x)) c x :=
  rules (label_bound f.ta f.card (right_dim r)) (label_bound f.tb f.card (left_dim r))
    (split_cost f.exact r)

variable {A : Finset M} {P : Submodule F V}

theorem key_mem (m : x ∈ neighbour b c u v) : u ∈ leftKey x := by
  rw [key_zero,see_row]
  exact f.kills m

theorem by_plane {k : ℕ} (mem : ∀ x ∈ A, x ∈ neighbour b c u v)
    (rank : ∀ x ∈ A, rk x = 2)
    (per : ∀ P : Submodule F V, finrank F P = 2 → (A.filter fun x => leftKey x = P).card ≤ k) :
    A.card ≤ 7*k := by
  let Fm := fun x t => if t ∈ leftKey x then (1:ℕ) else 0
  have lower (x) (m : x ∈ A) : 2 ≤ ∑ t ∈ directions u, Fm x t := by
    simp only [Fm,sum_boole,Nat.cast_id]
    let T := univ.filter fun t => t ∈ leftKey x
    have sz : T.card = 4 := by
      have e := cardF (leftKey x)
      rw [left_dim (rank x m),Fintype.card_subtype] at e
      exact e
    have sub : (T.erase 0).erase u ⊆ (directions u).filter fun t => t ∈ leftKey x := by
      intro t mt
      simp only [T,directions,mem_erase,mem_filter,mem_univ] at mt ⊢
      tauto
    apply le_trans _ (card_le_card sub)
    have h := pred_card_le_card_erase (s:=T) (a:=(0 : V))
    have z := pred_card_le_card_erase (s:=T.erase 0) (a:=u)
    omega
  have upper (t) (m : t ∈ directions u) : (∑ x ∈ A, Fm x t) ≤ k := by
    simp only [Fm,sum_boole,Nat.cast_id]
    obtain ⟨n,p⟩ := mem_erase.mp m
    have d := plane_dim f.row (mem_erase.mp p).1 n.symm
    apply le_trans _ (per _ d)
    apply card_le_card
    intro x h
    obtain ⟨m,z⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨m,(key_eq d (sup_le
      ((Submodule.span_singleton_le_iff_mem _ _).mpr (f.key_mem (mem _ m)))
      ((Submodule.span_singleton_le_iff_mem _ _).mpr z)) (rank _ m)).symm⟩
  have l := sum_le_sum lower
  rw [sum_comm] at l
  have t := l.trans (sum_le_sum upper)
  simp only [sum_const,smul_eq_mul,direction_count f.row] at t
  omega

theorem key_rule (p : finrank F P = 2) (h : P ≤ leftKey x) (r : rk x = 2) :
    SizeRule (leftLabels b P) c x := by rw [key_eq p h r]; exact f.left_rule r

theorem key_light (p : finrank F P = 2) (h : P ≤ leftKey x) (nz : x ≠ 0)
    (w : weight c x ≤ 14)
    (charge : weight c x ≥ 8 → 4 ≤ labelRank (leftLabels b P) c x) : rk x = 1 := by
  have n := InvPair.nz_rank nz
  have d := key_dim p h
  by_contra bad
  have q := f.key_rule p h (show rk x = 2 by omega)
  have := q.i14 w
  have := charge q.low
  omega

end View
end

-- FirstShort
/-! Image-wise uniqueness of nines and tens. -/
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)}
  {u v t w : V} {x y z : M} {U H : Space} {s : Finset I}

variable {P : Submodule F V} {A : Finset M}

theorem label_free (e : Exact a b c) (key : P ≤ leftKey x) (d : weight c x = 4) :
    labelRank (leftLabels b P) c x = 0 := by
  have nz : x ≠ 0 := by
    rintro rfl
    simp [weight,supp,ones] at d
  have r := InvPair.nz_rank nz
  have cd := exact_charge e.cycle.cycle (fits c x)
  have bd := exact_charge_right e.cycle.cycle (fits c x)
  rw [height_line,charge_labels,rev_line] at bd
  have k := test_budget e x
  dsimp only at k
  have z : finrank F (marks (leftLabels b (leftKey x)) (supp c x)) = 0 := by
    unfold leftLabels leftKey nullPlane
    unfold weight rk at *
    omega
  have lim := Submodule.finrank_eq_zero.mp z
  apply Submodule.finrank_eq_zero.mpr
  apply bot_unique
  apply marks_le.mpr
  intro i m
  have h : mark (leftLabels b (leftKey x)) i = 0 := by
    have q : mark (leftLabels b (leftKey x)) i ∈ marks (leftLabels b (leftKey x)) (supp c x) := marked m
    rwa [lim] at q
  change mark (leftLabels b P) i = 0
  apply LinearMap.ext
  intro z
  exact LinearMap.congr_fun h (fun j => ⟨(z j).val,key (z j).property⟩)

namespace View
variable (f : View a b c u v)
include f

theorem short_room (m : x ∈ neighbour b c u v) (r : rk x = 2) (k : weight c x ≤ 10) :
    3 ≤ finrank F (hidden b c u x) ∧
    (weight c x ≤ 8 → finrank F (hidden b c u x) = 4) ∧
    (weight b (ruling u v) = 4 → weight c x = 9 → labelRank (labels a (nullPlane x)) c x = 0) := by
  have d := f.room m
  have s := f.shadow m
  have z := exact_charge_right f.exact.cycle.cycle (fits c x)
  rw [height_line,r,charge_labels,rev_line] at z
  have j : depth b c x + labelRank (leftLabels b (leftKey x)) c x + 4*2 = 16 := z
  have l := f.left_rule r
  have t := split_cost f.exact r
  dsimp only at d
  obtain ⟨_,_,p,q,_⟩ := l
  omega

theorem no_eight (m : x ∈ neighbour b c u v) (r : rk x = 2)
    (h : weight b (ruling u v) = 4) : 9 ≤ weight c x := by
  have l := (f.left_rule r).low
  have k := (f.room m).2.2.2.2 h
  by_contra! bad
  have d := (f.short_room m r (by omega)).2.1 (by omega)
  omega

theorem short_pair (p : finrank F P = 2)
    (mx : x ∈ neighbour b c u v) (my : y ∈ neighbour b c u v)
    (hx : P ≤ leftKey x) (hy : P ≤ leftKey y)
    (rx : rk x = 2) (ry : rk y = 2) (wx : 9 ≤ weight c x)
    (wy : 9 ≤ weight c y) (lx : weight c x ≤ 10) (ly : weight c y ≤ 10) : x = y := by
  wlog order : weight c x ≤ weight c y
  · exact (this f p my mx hy hx ry rx wy wx ly lx (by omega)).symm
  by_contra ne
  let g := leftLabels b P
  let S := marks g (supp c x)
  let T := marks g (supp c y)
  let s := supp c x ∪ supp c y
  have dx : finrank F S ≤ 1 := (f.key_rule p hx rx).i10 lx
  have dy : finrank F T ≤ 1 := (f.key_rule p hy ry).i10 ly
  have k := Submodule.finrank_sup_add_finrank_inf_eq S T
  have sizes := label_bound f.tb f.card p s
  unfold s at sizes
  rw [marks_union] at sizes
  change CapAt s.card (finrank F (S ⊔ T : Submodule F _)) at sizes
  have ub : weight c x + weight c y + weight c (x+y) ≤ 2 * s.card := union_budget _ _ _
  have lo := f.low _ ((Square.add_zero_iff _ _).not.mpr ne)
  have w := f.window
  have large := sizes.2.2.1 (by omega)
  have nine : weight c x = 9 := by
    by_contra bad
    have q := label_free f.exact (key_add hx hy) (by omega)
    have r := mark_xor g c x y
    dsimp only at r
    have h : finrank F (S ⊔ T : Submodule F _) ≤ 1 := by
      change labelRank g c (x+y) = 0 at q
      unfold S T at *
      omega
    have := sizes.2.1 h
    omega
  have cost : labelRank (labels a (nullPlane x)) c x = 0 := by
    by_cases four : weight b (ruling u v) = 4
    · exact (f.short_room mx rx lx).2.2 four nine
    have l : 1 ≤ finrank F S := by
      by_contra! bad
      have := sizes.2.1 (by omega)
      omega
    have e := split_cost f.exact rx
    rw [← key_eq p hx rx] at e
    change _ + finrank F S + 8 ≤ _ at e
    omega
  have ex := exact_charge f.exact.cycle.cycle (fits c x)
  rw [charge_labels] at ex
  change depth a c x + labelRank (labels a (nullPlane x)) c x + 4*rk x = 16 at ex
  have high := common_depth a (show supp c x ⊆ s from subset_union_left)
  change depth a c x + weight c x ≤ finrank F (away a s) + s.card at high
  have same := same_null_on f.exact
    (s:=s) (fun _ no => miss fun j => no (mem_union_left _ j))
    (fun _ no => miss fun j => no (mem_union_right _ j)) rx ry (by omega)
  have z := label_bound f.ta f.card (right_dim rx) s
  have ay := (f.right_rule ry).i10 ly
  rw [← same] at ay
  unfold s at z
  rw [marks_union,Submodule.finrank_eq_zero.mp (show finrank F (marks _ _) = 0 from cost)] at z
  rw [_root_.bot_sup_eq] at z
  change CapAt s.card (labelRank (labels a (nullPlane x)) c y) at z
  have c₁ := z.2.1 ay
  have c₂ := (f.short_room my ry ly).2.2 (by omega) (by omega)
  rw [← same] at c₂
  have := z.1 c₂.le
  omega

end View
end

-- FirstMiddle
/-! Pairwise differences throw the eleven- and twelve-position words into the
same allowance as the nines and tens whenever the minimum is four. -/
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)}
  {u v t w : V} {x y z : M} {U H : Space} {s : Finset I}

variable {P : Submodule F V} {A : Finset M}
namespace View
variable (f : View a b c u v)
include f

theorem eight_limit (sub : U ≤ neighbour b c u v) : (batch c U 2 8).card ≤ 1 := by
  apply card_le_one.mpr
  intro x hx y hy
  obtain ⟨mx,r,l⟩ := mem_batch.mp hx
  obtain ⟨my,q,k⟩ := mem_batch.mp hy
  have topx := (f.short_room (sub mx) r (by omega)).2.1 l
  have topy := (f.short_room (sub my) q (by omega)).2.1 k
  have eq := (Submodule.eq_top_of_finrank_eq (topx.trans vdim.symm)).trans
    (Submodule.eq_top_of_finrank_eq (topy.trans vdim.symm)).symm
  have m := sub mx
  by_contra ne
  let s := supp c x ∪ supp c y
  have fit (w : hidden b c u x) : onSet sᶜ ((b.comp (ruling u)) w.val) := by
    intro i no
    have h : i ∈ s := by simpa using no
    rcases mem_union.mp h with h|h
    · exact congrFun (LinearMap.mem_ker.mp w.property) ⟨i,h⟩
    exact congrFun (LinearMap.mem_ker.mp (show w.val ∈ hidden b c u y by rw [← eq]; exact w.property))
      ⟨i,h⟩
  have size := residual_cost (f.pb u f.row).1 f.col (Setup.contains m) fit
  have wt : 4 ≤ (ones (b.comp (ruling u)) univ v).card ∧
      (ones (b.comp (ruling u)) univ v).card ≤ 5 := f.window
  rw [card_compl] at size
  have mx : onSet s (c x) := fun _ no => miss fun j => no (mem_union_left _ j)
  have my : onSet s (c y) := fun _ no => miss fun j => no (mem_union_right _ j)
  have bound := area mx my
  have w₁ := (f.left_rule r).low
  have w₂ := (f.left_rule q).low
  have w₃ := f.four _ ((Square.add_zero_iff _ _).not.mpr ne)

  dsimp only at size
  have := f.card
  omega

theorem ten_limit (sub : U ≤ neighbour b c u v) :
    (batch c U 2 10).card ≤ (batch c U 2 8).card + 7 := by
  let A := batch c U 2 10
  let B := A.filter fun x => 9 ≤ weight c x
  have m (x) (h : x ∈ B) := mem_batch.mp (mem_filter.mp h).1
  have q : B.card ≤ 7*1 := by
    refine f.by_plane (fun _ h => sub (m _ h).1) (fun _ h => (m _ h).2.1) ?_
    intro P d
    apply card_le_one.mpr
    intro x hx y hy
    obtain ⟨i,ex⟩ := mem_filter.mp hx
    obtain ⟨j,ey⟩ := mem_filter.mp hy
    exact f.short_pair d (sub (m _ i).1) (sub (m _ j).1) ex.ge ey.ge
      (m _ i).2.1 (m _ j).2.1 (mem_filter.mp i).2 (mem_filter.mp j).2
      (m _ i).2.2 (m _ j).2.2
  have cover : A ⊆ batch c U 2 8 ∪ B := by
    intro x h
    obtain ⟨a,b,k⟩ := mem_batch.mp h
    by_cases n : weight c x ≤ 8
    · exact mem_union_left _ (mem_batch.mpr ⟨a,b,n⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨h,by omega⟩)
  exact (card_le_card cover).trans ((card_union_le _ _).trans (Nat.add_le_add le_rfl q))

theorem middle_pair (p : finrank F P = 2) (hx : P ≤ leftKey x) (hy : P ≤ leftKey y)
    (rx : rk x = 2) (ry : rk y = 2) (wx : 11 ≤ weight c x ∧ weight c x ≤ 12)
    (wy : 11 ≤ weight c y ∧ weight c y ≤ 12) (ne : x ≠ y) :
    rk (x+y) = 1 ∧ weight c (x+y) ≤ 13 := by
  let g := leftLabels b P
  let S := marks g (supp c x)
  let T := marks g (supp c y)
  have dx : finrank F S ≤ 2 := (f.key_rule p hx rx).i12 wx.2
  have dy : finrank F T ≤ 2 := (f.key_rule p hy ry).i12 wy.2
  have k := Submodule.finrank_sup_add_finrank_inf_eq S T
  have sizes := label_bound f.tb f.card p (supp c x ∪ supp c y)
  rw [marks_union] at sizes
  have b := union_budget c x y
  have e := mark_xor g c x y
  change CapAt _ (finrank F (S ⊔ T : Submodule F _)) at sizes
  have lo := sizes.2.2.2.1
  have hi := sizes.2.2.2.2.1
  dsimp only at e
  have w : weight c (x+y) ≤ 13 := by omega
  refine ⟨f.key_light p (key_add hx hy) ((Square.add_zero_iff _ _).not.mpr ne) (by omega) ?_,w⟩
  intro s
  change 4 ≤ labelRank g c (x+y)
  unfold S T at *
  omega

theorem through12 (sub : U ≤ neighbour b c u v) : (batch c U 2 12).card ≤ 22 := by
  let A := batch c U 2 12
  let B := A.filter fun x => 11 ≤ weight c x
  have m (x) (h : x ∈ B) := mem_batch.mp (mem_filter.mp h).1
  have q : B.card ≤ 7*2 := by
    refine f.by_plane (fun _ h => sub (m _ h).1) (fun _ h => (m _ h).2.1) ?_
    intro P d
    apply tiny13 f.pc
    intro x hx y hy ne
    obtain ⟨i,ex⟩ := mem_filter.mp hx
    obtain ⟨j,ey⟩ := mem_filter.mp hy
    exact f.middle_pair d ex.ge ey.ge (m _ i).2.1 (m _ j).2.1
      ⟨(mem_filter.mp i).2,(m _ i).2.2⟩ ⟨(mem_filter.mp j).2,(m _ j).2.2⟩ ne
  have cover : A ⊆ batch c U 2 10 ∪ B := by
    intro x h
    obtain ⟨a,b,k⟩ := mem_batch.mp h
    by_cases n : weight c x ≤ 10
    · exact mem_union_left _ (mem_batch.mpr ⟨a,b,n⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨h,by omega⟩)
  have bound := (card_le_card cover).trans (card_union_le _ _)
  have small := f.ten_limit sub
  have := f.eight_limit sub
  change A.card ≤ 22
  omega

theorem all_pair (h : weight b (ruling u v) = 4) (p : finrank F P = 2)
    (mx : x ∈ neighbour b c u v) (my : y ∈ neighbour b c u v)
    (hx : P ≤ leftKey x) (hy : P ≤ leftKey y)
    (rx : rk x = 2) (ry : rk y = 2) (wx : weight c x ≤ 12) (wy : weight c y ≤ 12)
    (ne : x ≠ y) : rk (x+y) = 1 ∧ weight c (x+y) ≤ 13 := by
  wlog order : weight c x ≤ weight c y
  · rw [add_comm]
    exact this f h p my mx hy hx ry rx wy wx ne.symm (by omega)
  by_cases mid : 11 ≤ weight c x
  · exact f.middle_pair p hx hy rx ry ⟨mid,wx⟩ ⟨mid.trans order,wy⟩ ne
  have lx := f.no_eight mx rx h
  have ly := f.no_eight my ry h
  have gy : 11 ≤ weight c y := by
    by_contra! bad
    exact ne (f.short_pair p mx my hx hy rx ry lx ly (by omega) (by omega))
  let g := leftLabels b P
  have dx : labelRank g c x ≤ 1 := (f.key_rule p hx rx).i10 (by omega)
  have dy : labelRank g c y ≤ 2 := (f.key_rule p hy ry).i12 wy
  have k := Submodule.finrank_sup_add_finrank_inf_eq (seen g c x) (seen g c y)
  have sizes := (label_bound f.tb f.card p (supp c x ∪ supp c y)).2.2.2.1
  rw [marks_union] at sizes
  have d := sizes ((Nat.le_add_right _ _).trans (k.le.trans (Nat.add_le_add dx dy)))
  have bound := union_budget c x y
  have n := InvPair.nz_rank ((Square.add_zero_iff _ _).not.mpr ne)
  have l := key_dim p (key_add hx hy)
  have no := f.no_eight (Submodule.add_mem _ mx my) (x:=x+y)
  constructor
  · by_contra bad
    have := no (by omega) h
    omega
  omega

theorem tight12 (h : weight b (ruling u v) = 4) (sub : U ≤ neighbour b c u v) :
    (batch c U 2 12).card ≤ 14 := by
  have m (x) (hx : x ∈ batch c U 2 12) := mem_batch.mp hx
  refine f.by_plane (k:=2) (fun _ h => sub (m _ h).1) (fun _ h => (m _ h).2.1) ?_
  intro P d
  apply tiny13 f.pc
  intro x hx y hy ne
  obtain ⟨i,ex⟩ := mem_filter.mp hx
  obtain ⟨j,ey⟩ := mem_filter.mp hy
  exact f.all_pair h d (sub (m _ i).1) (sub (m _ j).1) ex.ge ey.ge
    (m _ i).2.1 (m _ j).2.1 (m _ i).2.2 (m _ j).2.2 ne

end View
end

-- FirstCore
/-! Label intersections. Outside the two exceptional core sizes, each
label participates in at most two tests. -/
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)}
  {u v t w : V} {x y z : M} {U H : Space} {s : Finset I}

namespace View
variable (f : View a b c u v) {P : Submodule F V} (p : finrank F P = 2)
  {i : I}
include f p

local notation "Λ" => leftLabels b P

theorem exact_dim (hx : Fourteen c P x) : finrank F (seen Λ c x) = 3 :=
  (f.key_rule p hx.key hx.rank).exact14 hx.wt

theorem saturated (hx : Fourteen c P x) : i ∈ supp c x ↔ mark Λ i ∈ seen Λ c x := by
  refine ⟨fun m => marked m,fun h => ?_⟩
  by_contra no
  have inc : marks Λ (insert i (supp c x)) ≤ seen Λ c x := by
    apply marks_le.mpr
    intro j m
    rcases mem_insert.mp m with rfl|m
    · exact h
    exact marked m
  have z := (label_bound f.tb f.card p _).2.2.2.1
    ((Submodule.finrank_mono inc).trans_eq (f.exact_dim p hx))
  rw [card_insert_of_notMem no,show (supp c x).card = 14 from hx.wt] at z
  omega

theorem core_sub (hx : usesAt c P i x) : core Λ i ⊆ supp c x := by
  intro j m
  rw [f.saturated p hx.1]
  rcases (mem_filter.mp m).2 with z|z
  · rw [z]; exact Submodule.zero_mem _
  rw [z]
  exact marked hx.2

theorem core_pair (ni : mark Λ i ≠ 0) (hx : usesAt c P i x) (hy : usesAt c P i y) :
    meets c x y ∨
     ((supp c x ∩ supp c y = core Λ i) ∧ 6 ≤ (core Λ i).card ∧
      4 ≤ labelRank Λ c (x+y)) := by
  let S := seen Λ c x
  let T := seen Λ c y
  let Q := Submodule.span F {mark Λ i}
  have sub : Q ≤ S ⊓ T :=
    (Submodule.span_singleton_le_iff_mem _ _).mpr ⟨marked hx.2,marked hy.2⟩
  have d : finrank F Q = 1 := finrank_span_singleton ni
  have dl : finrank F S = 3 := f.exact_dim p hx.1
  have dr : finrank F T = 3 := f.exact_dim p hy.1
  have k := Submodule.finrank_sup_add_finrank_inf_eq S T
  have sk := Submodule.finrank_mono sub
  have cap := label_bound f.tb f.card p (supp c x ∪ supp c y)
  rw [marks_union] at cap
  change CapAt _ (finrank F (S ⊔ T : Submodule F _)) at cap
  have sz := union_budget c x y
  rw [hx.1.wt,hy.1.wt] at sz
  by_cases big : 2 ≤ finrank F (S ⊓ T : Submodule F _)
  · have a := cap.2.2.2.2.1 (by omega)
    left
    unfold meets
    omega
  have eq : Q = S ⊓ T := Submodule.eq_of_le_of_finrank_eq sub (by omega)
  have both : supp c x ∩ supp c y = core Λ i := by
    refine Subset.antisymm ?_ (subset_inter (f.core_sub p hx) (f.core_sub p hy))
    intro j m
    have t : mark Λ j ∈ Q := by
      rw [eq]
      exact ⟨marked (mem_inter.mp m).1,marked (mem_inter.mp m).2⟩
    exact mem_filter.mpr ⟨mem_univ _,on_line t⟩
  have w := cap.2.2.2.2.2 (by omega)
  have o := overlap c x y
  rw [both,hx.1.wt,hy.1.wt] at o
  have e := mark_xor Λ c x y
  change finrank F (S ⊔ T : Submodule F _) ≤
    labelRank Λ c (x+y) + finrank F (S ⊓ T : Submodule F _) at e
  exact Or.inr ⟨both,by omega,by omega⟩

theorem narrow_core (ni : mark Λ i ≠ 0) (neq : (core Λ i).card ≠ 6) (ne7 : (core Λ i).card ≠ 7)
    {A : Finset M} (uses : ∀ x ∈ A, usesAt c P i x) : A.card ≤ 2 := by
  apply tiny13 f.pc
  intro x mx y my ne
  obtain hx := uses x mx
  obtain hy := uses y my
  have pair := f.core_pair p ni hx hy
  have wt : weight c (x+y) ≤ 13 := by
    rcases pair with k|⟨e,s,_⟩
    · exact k.trans (by decide : 6 ≤ 13)
    have a := overlap c x y
    rw [e,hx.1.wt,hy.1.wt] at a
    omega
  refine ⟨f.key_light p (key_add hx.1.key hy.1.key)
    ((Square.add_zero_iff _ _).not.mpr ne) (by omega) ?_,wt⟩
  intro h
  exact (pair.resolve_left (fun k => (by unfold meets at k; omega))).2.2

end View
end

-- FirstPairs
/-! Six-position cores allow at most one pair of users at distance at most
six. Seven-position cores with such a pair have no additional user. -/
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)}
  {u v t w : V} {x y z : M} {U H : Space} {s : Finset I}

variable {X : Type} [AddCommGroup X] [Module F X] [FiniteDimensional F X]

private theorem first_too_many {p q r s : X} {Q : Submodule F X}
    (dim : finrank F Q ≤ 2) (hp : p ∈ Q) (hq : q ∈ Q) (hr : r ∈ Q) (hs : s ∈ Q)
    (np : p ≠ 0) (nq : q ≠ 0) (nr : r ≠ 0) (ns : s ≠ 0)
    (pq : p ≠ q) (pr : p ≠ r) (ps : p ≠ s) (qr : q ≠ r) (qs : q ≠ s) (rs : r ≠ s) :
    False := by
  obtain ⟨inst,_⟩ := binary_size X
  have inc : ({p,q,r,s,0} : Finset X) ⊆ univ.filter (fun x : X => x ∈ Q) := by
    intro x m
    simp only [mem_insert,mem_singleton] at m
    rcases m with rfl|rfl|rfl|rfl|rfl <;> simp [hp,hq,hr,hs]
  have sz := card_le_card inc
  rw [← Fintype.card_subtype,cardF,card_insert_of_notMem (by simp [pq,pr,ps,np]),
    card_insert_of_notMem (by simp [qr,qs,nq]),card_insert_of_notMem (by simp [rs,nr]),
    card_insert_of_notMem (by simp [ns]),card_singleton] at sz
  have k := Nat.pow_le_pow_right (by decide : 0 < 2) dim
  omega

namespace View
variable (f : View a b c u v) {P : Submodule F V} (p : finrank F P = 2)
  {i : I} {w : M}
include f

local notation "Λ" => leftLabels b P

theorem close_rank (n : x ≠ y) (h : meets c x y) : rk (x+y) = 1 := by
  have u := (test_budget f.exact (x+y)).1
  have l := InvPair.nz_rank ((Square.add_zero_iff x y).not.mpr n)
  unfold meets at h
  omega

include p

theorem remote (ni : mark Λ i ≠ 0) (_hx : usesAt c P i x) (hy : usesAt c P i y)
    (hz : usesAt c P i z) (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (d : meets c x y) : ¬ meets c x z := by
  intro h
  have a := f.close_rank xy.symm (sym_meets d)
  have b := f.close_rank xz h
  have e : y+x+(x+z) = y+z := by rw [← add_assoc,add_assoc y,twice,add_zero]
  have u := overlap c (y+x) (x+z)
  rw [e] at u
  have r := sym_meets d
  unfold meets at d h r
  have k : rk (y+z) = 1 := by
    refine f.key_light p (key_add hy.1.key hz.1.key)
      ((Square.add_zero_iff _ _).not.mpr yz) (by omega) ?_
    intro low
    exact ((f.core_pair p ni hy hz).resolve_left (by unfold meets; omega)).2.2
  have q := ruling42 f.pc (common_factor a b (by rw [e]; exact k))
  rw [e] at q
  omega

theorem endpoint {R : M} (ni : mark Λ i ≠ 0) (hx : usesAt c P i x) (hy : usesAt c P i y)
    (hz : usesAt c P i z) (hw : usesAt c P i w) (xy : x ≠ y) (xz : x ≠ z) (xw : x ≠ w)
    (yz : y ≠ z) (yw : y ≠ w) (d : meets c x y) (eq : R = x+y+(z+w)) :
    ∃ l ∈ seen Λ c R, l ≠ 0 ∧ l ∈ seen Λ c x ∧ l ∉ seen Λ c y ∧
      l ∉ seen Λ c z ∧ l ∉ seen Λ c w := by
  have ne : ¬supp c x ⊆ supp c y := fun le => xy
    (f.word_eq (eq_of_subset_of_card_le le (hy.1.wt.trans hx.1.wt.symm).le))
  obtain ⟨j,m,n⟩ := not_subset.mp ne
  have outside (q : M) (hq : usesAt c P i q) (a : x ≠ q) (b : y ≠ q) : j ∉ supp c q := by
    intro t
    have e := ((f.core_pair p ni hx hq).resolve_left (f.remote p ni hx hy hq xy a b d)).1
    exact n (f.core_sub p hy (e ▸ mem_inter.mpr ⟨m,t⟩))
  have oz := outside _ hz xz yz
  have ow := outside _ hw xw yw
  have hit : j ∈ supp c R := by
    rw [eq]
    apply mark_hit (mark_hit m n)
    intro t
    have f : c (z+w) j = 1 := (mem_filter.mp t).2
    rw [map_add,Pi.add_apply,miss oz,miss ow,add_zero] at f
    exact zero_ne_one f
  have missy := (f.saturated p hy.1).not.mp n
  exact ⟨mark Λ j,marked hit,fun e => missy (e.symm ▸ Submodule.zero_mem _),
    marked m,missy,(f.saturated p hz.1).not.mp oz,(f.saturated p hw.1).not.mp ow⟩

theorem no_two_pairs (ni : mark Λ i ≠ 0) (hx : usesAt c P i x) (hy : usesAt c P i y)
    (hz : usesAt c P i z) (hw : usesAt c P i w)
    (xy : x ≠ y) (xz : x ≠ z) (xw : x ≠ w) (yz : y ≠ z) (yw : y ≠ w) (zw : z ≠ w)
    (d : meets c x y) (e : meets c z w) : False := by
  let R := x+y+(z+w)
  obtain ⟨p₁,a₁,n₁,h₁,h₂,h₃,h₄⟩ := f.endpoint (R:=R) p ni hx hy hz hw xy xz xw yz yw d rfl
  obtain ⟨p₂,a₂,n₂,k₂,_,k₃,k₄⟩ := f.endpoint (R:=R) p ni hy hx hz hw xy.symm yz yw xz xw
    (sym_meets d) (by unfold R; rw [add_comm y x])
  obtain ⟨p₃,a₃,n₃,l₃,l₄,_,_⟩ := f.endpoint (R:=R) p ni hz hw hx hy zw xz.symm yz.symm
    xw.symm yw.symm e (add_comm _ _)
  obtain ⟨p₄,a₄,n₄,m₄,_,_,_⟩ := f.endpoint (R:=R) p ni hw hz hx hy zw.symm xw.symm yw.symm
    xz.symm yz.symm (sym_meets e) (by unfold R; rw [add_comm w z,add_comm (x+y)])
  have key : P ≤ leftKey R := key_add (key_add hx.1.key hy.1.key) (key_add hz.1.key hw.1.key)
  have nz : R ≠ 0 := by
    intro h
    have ins : seen Λ c R ≤ (⊥ : Submodule F _) := by
      apply marks_le.mpr
      simp [h,supp,ones]
    exact n₁ (ins a₁)
  have rk2 : rk R = 2 := by
    have lo := InvPair.nz_rank nz
    have hi := key_dim p key
    by_contra bad
    have q := ruling42 f.pc (common_factor (f.close_rank xy d) (f.close_rank zw e)
      (show rk R = 1 by omega))
    have k := overlap c (x+y) (z+w)
    unfold meets at d e
    omega
  have len : weight c R ≤ 12 := by
    have k := overlap c (x+y) (z+w)
    unfold meets at d e
    unfold R
    omega
  have dim := (f.key_rule p key rk2).i12 len
  exact first_too_many dim a₁ a₂ a₃ a₄ n₁ n₂ n₃ n₄
    (fun h => h₂ (h.symm ▸ k₂)) (fun h => h₃ (h.symm ▸ l₃)) (fun h => h₄ (h.symm ▸ m₄))
    (fun h => k₃ (h.symm ▸ l₃)) (fun h => k₄ (h.symm ▸ m₄)) (fun h => l₄ (h.symm ▸ m₄))

theorem no_extra (ni : mark Λ i ≠ 0) (seven : (core Λ i).card = 7)
    (hx : usesAt c P i x) (hy : usesAt c P i y) (hz : usesAt c P i z)
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) (d : meets c x y) : False := by
  have edge (q r : M) (m : usesAt c P i q) (n : usesAt c P i r) (ne : q ≠ r) :
      rk (q+r) = 1 ∧ weight c (q+r) ≤ 14 := by
    rcases f.core_pair p ni m n with a|⟨e,_,k⟩
    · exact ⟨f.close_rank ne a,a.trans (by decide : 6 ≤ 14)⟩
    have b := overlap c q r
    rw [e,seven,m.1.wt,n.1.wt] at b
    exact ⟨f.key_light p (key_add m.1.key n.1.key) ((Square.add_zero_iff _ _).not.mpr ne)
      (by omega) (fun _ => k), by omega⟩
  have a := f.close_rank xy d
  obtain ⟨b,bb⟩ := edge y z hy hz yz
  obtain ⟨c',cc⟩ := edge x z hx hz xz
  have e : x+y+(y+z) = x+z := by rw [← add_assoc,add_assoc x,twice,add_zero]
  have q := ruling42 f.pc (common_factor a b (by rw [e]; exact c'))
  rw [e] at q
  unfold meets at d
  omega

end View
end

-- FirstUsers
/-! For six positions in common, four mutually unpaired users exhaust
the 38 free positions. This excludes a fifth user paired to any one. -/
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)}
  {u v t w : V} {x y z : M} {U H : Space} {s : Finset I}

open Scene

namespace View
variable (f : View a b c u v) {P : Submodule F V} (p : finrank F P = 2)
  {i : I} {A : Finset M}
include f

theorem free_cap : (free b u v).card ≤ 38 := by
  rw [free,card_compl]
  have n := f.card
  have w := f.window
  unfold weight at w
  omega

include p
local notation "Λ" => leftLabels b P

theorem unpaired (ni : mark Λ i ≠ 0) (h : (core Λ i).card  = 6 ∨ (core Λ i).card = 7)
    (uses : ∀ x ∈ A, usesAt c P i x) (sub : ∀ x ∈ A, x ∈ neighbour b c u v)
    (apart : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → ¬ meets c x y) : A.card ≤ 4 ∧ (4 ≤ A.card → (core Λ i).card = 6 →
        (A.biUnion fun y => supp c y \ core Λ i) = free b u v \ core Λ i) := by
  rcases A.eq_empty_or_nonempty with rfl|⟨x,m⟩
  · simp
  let tail := fun y => supp c y \ core Λ i
  have size (y) (my : y ∈ A) : (tail y).card = 14-(core Λ i).card := by
    rw [show tail y = supp c y \ core Λ i from rfl,card_sdiff_of_subset (f.core_sub p (uses y my)),
      show (supp c y).card = 14 from (uses y my).1.wt]
  have many : (A.biUnion tail).card = A.card * (14-(core Λ i).card) := by
    rw [card_biUnion,Finset.sum_eq_card_nsmul size,smul_eq_mul]
    intro y my z mz ne
    have eq := ((f.core_pair p ni (uses y my) (uses z mz)).resolve_left
      (apart _ my _ mz ne)).1
    refine disjoint_left.mpr fun j h k => ?_
    obtain ⟨n,t⟩ := mem_sdiff.mp h
    exact t (eq ▸ mem_inter.mpr ⟨n,(mem_sdiff.mp k).1⟩)
  have bound : A.biUnion tail ⊆ free b u v \ core Λ i := by
    intro j hj
    obtain ⟨y,my,h⟩ := mem_biUnion.mp hj
    obtain ⟨n,t⟩ := mem_sdiff.mp h
    exact mem_sdiff.mpr ⟨in_free (sub y my) n,t⟩
  have cap := card_le_card bound
  rw [many,card_sdiff_of_subset ((f.core_sub p (uses x m)).trans (in_free (sub x m)))] at cap
  have := f.free_cap
  constructor
  · rcases h with h|h <;> rw [h] at cap <;> omega
  intro big six
  apply eq_of_subset_of_card_le bound
  rw [card_sdiff_of_subset ((f.core_sub p (uses x m)).trans (in_free (sub x m))),many,six]
  omega

theorem users4 (ni : mark Λ i ≠ 0)
    (uses : ∀ x ∈ A, usesAt c P i x) (sub : ∀ x ∈ A, x ∈ neighbour b c u v) : A.card ≤ 4 := by
  by_cases h : (core Λ i).card = 6 ∨ (core Λ i).card = 7
  · by_cases apart : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → ¬ meets c x y
    · exact (f.unpaired p ni h uses sub apart).1
    push Not at apart
    obtain ⟨x,mx,y,my,xy,m⟩ := apart
    have other : ∀ z ∈ A.erase x, ∀ w ∈ A.erase x, z ≠ w → ¬meets c z w := by
      intro z mz w mw zw e
      obtain ⟨xz,hz⟩ := mem_erase.mp mz
      obtain ⟨xw,hw⟩ := mem_erase.mp mw
      by_cases yz : y = z
      · subst z
        exact f.remote p ni (uses y my) (uses x mx) (uses w hw)
          xy.symm zw xw.symm (sym_meets m) e
      by_cases yw : y = w
      · subst w
        exact f.remote p ni (uses y my) (uses x mx) (uses z hz)
          xy.symm zw.symm xz.symm (sym_meets m) (sym_meets e)
      exact f.no_two_pairs p ni (uses x mx) (uses y my) (uses z hz) (uses w hw)
        xy xz.symm xw.symm yz yw zw m e
    by_contra! big
    have large : 4 ≤ (A.erase x).card := by rw [card_erase_of_mem mx]; omega
    have six : (core Λ i).card = 6 := by
      apply h.resolve_right
      intro seven
      have few : (A.erase x).card ≤ 1 := card_le_one.mpr fun z mz w mw =>
        have eq (r) (mr : r ∈ A.erase x) : y = r := of_not_not fun yr =>
          f.no_extra p ni seven (uses x mx) (uses y my) (uses r (mem_erase.mp mr).2) xy
            (mem_erase.mp mr).1.symm yr m
        (eq z mz).symm.trans (eq w mw)
      omega
    have all := (f.unpaired p ni h (fun _ k => uses _ (mem_erase.mp k).2)
      (fun _ k => sub _ (mem_erase.mp k).2) other).2 large six
    apply xy
    apply f.word_eq
    refine eq_of_subset_of_card_le ?_ ((uses y my).1.wt.trans (uses x mx).1.wt.symm).le
    intro j mj
    by_contra nj
    have absent : j ∉ core Λ i := fun a => nj (f.core_sub p (uses y my) a)
    obtain ⟨z,mz,q⟩ := mem_biUnion.mp (all.symm ▸ mem_sdiff.mpr ⟨in_free (sub x mx) mj,absent⟩)
    obtain ⟨zx,hz⟩ := mem_erase.mp mz
    have yz : y ≠ z := fun h => nj (h.symm ▸ (mem_sdiff.mp q).1)
    have far := f.remote p ni (uses x mx) (uses y my) (uses z hz) xy zx.symm yz m
    have eq := ((f.core_pair p ni (uses x mx) (uses z hz)).resolve_left far).1
    exact absent (eq ▸ mem_inter.mpr ⟨mj,(mem_sdiff.mp q).1⟩)
  push Not at h
  exact (f.narrow_core p ni h.1 h.2 uses).trans (by decide)

end View
end

end Audit43.Binary.Eight.Early
end
