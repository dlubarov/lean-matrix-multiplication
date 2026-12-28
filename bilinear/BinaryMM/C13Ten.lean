import BinaryMM.C12LastRow

/-!
# 13. Checking the ten-dimensional spaces
-/

set_option autoImplicit false

noncomputable section
namespace Audit43.Binary.Eight.Coverage
open Module Expansion Costing Twenty Nineteen Eighteen TwentyOne TwentyTwo TwentyThree Square Fixed
open scoped Classical

-- OrbitCuts
/-! Combine the tests on one label, symmetry, and all surviving labels in a single certificate. -/
section
variable {X : Type} [AddCommGroup X] [Module F X] [Fintype X]
    {r : X → ℕ} {q : X → F} {P N : Finset (Frequencies X)}
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)} {u v : V}
variable {j : X →ₗ[F] M}

inductive Forbidden (r : X → ℕ) (q : X → F) : Frequencies X → Prop
| initial (w : Cut r q) (L : ℤ) (bound : ∀ k, L ≤ walsh w.H k)
    (l : Frequencies X) (gap : 35*w.T-34*L-walsh w.H l < w.cost) : Forbidden r q l
| moved (m : X ≃ₗ[F] X) (rank : ∀ x, r (m x) = r x) (quad : ∀ x, q (m x) = q x)
    (l : Frequencies X) (bad : Forbidden r q l) : Forbidden r q (l.comp m.toLinearMap)

def Excluded (r : X → ℕ) (q : X → F) : Prop :=
  ∃ (w : Cut r q) (L : ℤ), 35*(w.T-L) < w.cost ∧
    ∀ l, L ≤ walsh w.H l ∨ Forbidden r q l

def Solved (r : X → ℕ) (q : X → F) : Prop :=
  ∃ m : X ≃ₗ[F] X, (∀ x, r (m x) = r x) ∧ Excluded r (q ∘ m)

variable (f : Setup a b c u v) (ind : IndependentPairs a b)
include f ind

theorem Forbidden.sound {l : Frequencies X} (bad : Forbidden r q l) :
    ¬ Occurs b c u v r q l := by
  induction bad with
  | initial w L bound l gap => exact forbid f ind w L bound l gap
  | moved m rank quad _ _ ih => exact propagate m rank quad ih

theorem Excluded.sound (e : Excluded r q)
    (inj : Function.Injective j) (sub : ∀ x, j x ∈ neighbour b c u v)
    (eq : r = ranks j) : q ≠ quadBit (c.comp j) := by
  obtain ⟨w,L,g,h⟩ := e
  exact restrict_columns f ind w L (fun l o => (h l).resolve_right
    (fun k => k.sound f ind o)) g inj sub eq

theorem Solved.sound (e : Solved r q)
    (inj : Function.Injective j) (sub : ∀ x, j x ∈ neighbour b c u v)
    (eq : r = ranks j) : q ≠ quadBit (c.comp j) := by
  obtain ⟨m,p,h⟩ := e
  intro same
  have d : r = ranks (j.comp m.toLinearMap) :=
    funext fun x => (p x).symm.trans (congrFun eq (m x))
  exact h.sound (j:=j.comp m.toLinearMap) f ind (inj.comp m.injective) (fun x => sub (m x)) d (funext fun x => congrFun same (m x))
end

-- TestPairs
/-! From the first inequality on the four frequencies to the final column tests. -/
section
variable {X : Type} [AddCommGroup X] [Module F X] [Fintype X]
    {r : X → ℕ} {q : X → F} {P N : Finset (Frequencies X)}
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)} {u v : V}
variable {j : X →ₗ[F] M}

def pairGain (w : Prices r) (l m : Frequencies X) : ℤ :=
  walsh w.h 0 - walsh w.h l - walsh w.h m - walsh w.h (l+m)

def planeBonus (w : Prices r) (q : X → F) := ∑ P ∈ w.B, w.z P * (planePay q P - 23)

def PairTable (w : Prices r) : Prop :=
  ∀ l m : Frequencies X, l ≠ 0 → m ≠ 0 → l ≠ m →
    w.G₀ + 4*planeBonus w (eitherBit l m) ≤ pairGain w l m → Solved r (eitherBit l m)

theorem pair_gain (w : Prices r) {l m : Frequencies X}
    (a : l ≠ 0) (b : m ≠ 0) (ne : l ≠ m) :
    gain {l,m,l+m} {0} w = pairGain w l m := by
  have s : l ∉ ({m,l+m} : Finset (Frequencies X)) := by simp [ne,b]
  have t : m ∉ ({l+m} : Finset (Frequencies X)) := by simp [a]
  rw [gain,Finset.sum_insert s,Finset.sum_insert t,Finset.sum_singleton,Finset.sum_singleton,pairGain]
  omega

theorem pair_table_out (f : Setup a b c u v) (ind : IndependentPairs a b)
    (inj : Function.Injective j) (sub : ∀ x, j x ∈ neighbour b c u v)
    {w : Prices (ranks j)} (table : PairTable w)
    {B : Submodule F (Frequencies X)} (p : P.card = 3) (n : N.card = 1)
    (z : 0 ∈ N) (dis : Disjoint P N) (cov : ∀ l, l ∈ P ∪ N ↔ l ∈ B)
    (inv : ∀ x, 2 * sign (quadBit (c.comp j) x) =
      (∑ l ∈ P, sign (l x)) - ∑ l ∈ N, sign (l x))
    (test : w.G₀ + 4*w.bonus (quadBit (c.comp j)) ≤ gain P N w) : False := by
  obtain ⟨l,m,nl,nm,ne,rfl,rfl⟩ := pair_support p n z dis cov
  have e := either_form nl nm ne inv
  rw [pair_gain _ nl nm ne,e] at test
  exact (table l m nl nm ne test).sound f ind inj sub rfl e.symm
end

end Audit43.Binary.Eight.Coverage
end

-- ChangeOutput
/-! The rank of each point and the ranks of all its equations survive a coordinate change on the output. -/
noncomputable section
namespace Audit43.Binary.Eight.Coverage
open Module Expansion Costing Twenty Nineteen Eighteen TwentyOne TwentyTwo TwentyThree Square Fixed
open scoped Classical
open Geo RowEnd

variable {Y Z : Type} [AddCommGroup Y] [Module F Y] [FiniteDimensional F Y]
    [AddCommGroup Z] [Module F Z] [FiniteDimensional F Z]

def changeOut (e : Y ≃ₗ[F] Z) : MatL (MatL V Y) (MatL V Z) where
  toFun x := e.toLinearMap.comp x
  map_add' _ _ := LinearMap.comp_add _ _ _
  map_smul' _ _ := LinearMap.comp_smul _ _ _

omit [FiniteDimensional F Y] [FiniteDimensional F Z] in
theorem undo (e : Y ≃ₗ[F] Z) (x : MatL V Y) :
    changeOut e.symm (changeOut e x) = x := LinearMap.ext fun _ => e.symm_apply_apply _

omit [FiniteDimensional F Y] [FiniteDimensional F Z] in
theorem change_inj (e : Y ≃ₗ[F] Z) : Function.Injective (changeOut e) :=
  Function.LeftInverse.injective (undo e)

omit [FiniteDimensional F Y] [FiniteDimensional F Z] in
theorem change_rank (e : Y ≃ₗ[F] Z) (x : MatL V Y) : rho (changeOut e x) = rho x := by
  change finrank F (e.toLinearMap.comp x).range = _
  rw [LinearMap.range_comp,← LinearMap.range_domRestrict,
    LinearMap.finrank_range_of_inj (show Function.Injective (e.toLinearMap.domRestrict x.range)
      from fun _ _ d => Subtype.ext (e.injective d))]

omit [FiniteDimensional F Y] [FiniteDimensional F Z] in
theorem change_dual (e : Y ≃ₗ[F] Z) (l : Geo.D (MatL V Z)) :
    pull (l.comp (changeOut e)) = (pull l).comp e.toLinearMap := by
  apply LinearMap.ext
  intro y
  apply (Module.evalEquiv F V).injective
  apply LinearMap.ext
  intro b
  change b (pull _ y) = b (pull l (e y))
  rw [pull_apply,pull_apply,LinearMap.comp_apply]
  apply congrArg l
  exact LinearMap.ext fun _ => map_smul e _ _

omit [FiniteDimensional F Y] [FiniteDimensional F Z] in
theorem change_atoms {A : Type} [AddCommGroup A] [Module F A]
    (e : Y ≃ₗ[F] Z) (j : MatL A (MatL V Y))
    (p : Atoms ((changeOut e).comp j).range) : Atoms j.range := by
  intro l m nz
  let r := l.comp (changeOut e.symm)
  have eq (x) : r (changeOut e x) = l x := by unfold r; rw [LinearMap.comp_apply,undo]
  have mem : r ∈ ((changeOut e).comp j).range.dualAnnihilator := by
    apply (Submodule.mem_dualAnnihilator _).mpr
    rintro _ ⟨x,rfl⟩
    change r (changeOut e (j x)) = 0
    rw [eq]
    exact (Submodule.mem_dualAnnihilator _).mp m _ ⟨x,rfl⟩
  have n : r ≠ 0 := fun h => nz (LinearMap.ext fun x =>
    (eq x).symm.trans (DFunLike.congr_fun h (changeOut e x)))
  have rank := p r mem n
  unfold r at rank
  rw [change_dual,rho,LinearMap.range_comp_of_range_eq_top _
    (LinearMap.range_eq_top.mpr e.symm.surjective)] at rank
  exact rank

end Audit43.Binary.Eight.Coverage
end

noncomputable section
namespace Audit43.Binary.Eight.FourSpace
open Module Expansion Costing Twenty Nineteen Eighteen TwentyOne TwentyTwo TwentyThree Square Fixed
open scoped Classical

-- FourBits
/-! On a binary four-space an affine derivative forces at least four quadratic zeros. -/
section
variable {X : Type} [AddCommGroup X] [Module F X] {Q : Finset X}
    (size : Q.card = 16) (closed : ∀ x ∈ Q, ∀ y ∈ Q, x+y ∈ Q)
include size closed

omit size [Module F X] in
theorem invariant_sum {y : X} (m : y ∈ Q) (g : X → ℤ) :
    ∑ x ∈ Q, g (x+y) = ∑ x ∈ Q, g x := by
  have inj : Function.Injective (fun x => x+y) := fun _ _ e => add_right_cancel e
  have inc : Q.image (fun x => x+y) ⊆ Q := Finset.image_subset_iff.mpr (fun x h => closed _ h _ m)
  have e := Finset.eq_of_subset_of_card_le inc (Finset.card_image_of_injective _ inj).ge
  exact (Finset.sum_image inj.injOn).symm.trans (congrArg (fun S => ∑ x ∈ S, g x) e)

theorem linear_hits (l : X →ₗ[F] F) :
    (∑ x ∈ Q, (one (l x) : ℤ)) = 0 ∨ (∑ x ∈ Q, (one (l x) : ℤ)) = 8 := by
  by_cases n : ∃ x ∈ Q, l x = 1
  · obtain ⟨y,m,h⟩ := n
    have w := invariant_sum closed m (fun x => (one (l x) : ℤ))
    have p (x) (_ : x ∈ Q) : (one (l (x+y)) : ℤ) = 1 - (one (l x) : ℤ) := by
      rw [map_add,h]
      exact (show ∀ a : F, (one (a+1) : ℤ) = 1 - (one a : ℤ) by decide) _
    rw [Finset.sum_congr rfl p,Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,size] at w
    exact Or.inr (by omega)
  push Not at n
  exact Or.inl (Finset.sum_eq_zero (fun x m => by simp [one,n x m]))

theorem quadratic_hits {q : X → F} (a : Quadratic q) :
    (∑ x ∈ Q, (one (q x) : ℤ)) ≤ 12 := by
  by_cases n : ∃ x ∈ Q, q x = 1
  · obtain ⟨y,m,h⟩ := n
    have w := invariant_sum closed m (fun x => (one (q x) : ℤ))
    have p (x) (_ : x ∈ Q) : (one (q x) : ℤ) + one (q (x+y)) ≤ 1 + (one (a.diff y x) : ℤ) := by
      rw [a.shift,h]
      exact (show ∀ u v : F, (one u : ℤ) + one (u+(1+v)) ≤ 1 + (one v : ℤ) by decide) _ _
    have t := Finset.sum_le_sum p
    rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,size,w] at t
    have r := linear_hits size closed (a.diff y)
    omega
  push Not at n
  rw [Finset.sum_eq_zero (fun x m => by simp [one,n x m])]
  decide
end

-- FourFloor
/-! Rank two or three gives a uniform parity-adjusted floor, and the total weight is divisible by eight. -/
section
variable {X : Type} [AddCommGroup X] [Module F X] {Q : Finset X}
    (size : Q.card = 16) (closed : ∀ x ∈ Q, ∀ y ∈ Q, x+y ∈ Q)
include size closed
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)}
    {u v : V} {j : X →ₗ[F] M} {r : X → ℕ}

omit size closed [Module F X] in
theorem point (f : Setup a b c u v) {x : M} (m : x ∈ neighbour b c u v)
    {k : ℕ} (e : k = rk x) (d : k = 2 ∨ k = 3) :
    (20 : ℤ) ≤ weight c x + (one (parity c x) : ℤ) + 2 * (one (quadBit c x) : ℤ) +
      8 * (if k = 2 then 1 else 0) + 4 * (if k = 3 ∧ weight c x ≤ 16 then 1 else 0) := by
  have l := Block.parity_w c x
  have val (s : F) : one s = s.val := by revert s; decide
  rw [val,val]
  rcases d with h|h
  · have a := (f.middle m (e.symm.trans h)).1
    rw [h]
    split_ifs <;> omega
  have b := (f.high m (e.symm.trans h)).1
  rw [h]
  split_ifs <;> omega

theorem divisible (j : X →ₗ[F] M) (c : M →ₗ[F] (I → F)) :
    8 ∣ ∑ x ∈ Q, (weight c (j x) : ℤ) := by
  simp_rw [Block.wmass,mass,Nat.cast_sum]
  rw [Finset.sum_comm]
  apply Finset.dvd_sum
  intro i _
  change 8 ∣ ∑ x ∈ Q, (one ((Block.column c i).comp j x) : ℤ)
  rcases linear_hits size closed ((Block.column c i).comp j) with e|e
  · rw [e]; exact dvd_zero _
  rw [e]
end

-- FourLocal
/-! A four-space can miss at most one ordinary column per rank-two or exceptional point. -/
section
variable {X : Type} [AddCommGroup X] [Module F X] {Q : Finset X}
    (size : Q.card = 16) (closed : ∀ x ∈ Q, ∀ y ∈ Q, x+y ∈ Q)
include size closed
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)}
    {u v : V} {j : X →ₗ[F] M} {r : X → ℕ}

theorem local_price (f : Setup a b c u v)
    (sub : ∀ x, j x ∈ neighbour b c u v) (label : ∀ x, r x = rk (j x))
    (zero : 0 ∈ Q) (rank : ∀ x ∈ Q, x ≠ 0 → r x = 2 ∨ r x = 3) :
    272 - 8*((Q.filter fun x => r x = 2).card : ℤ) -
    8*((Q.filter fun x => r x = 3 ∧ weight c (j x) ≤ 16).card : ℤ) ≤
    ∑ x ∈ Q, (weight c (j x) : ℤ) := by
  have p (x) (m : x ∈ Q) :
      (20:ℤ) - 20 * (if x = 0 then 1 else 0) ≤
       weight c (j x) + (one (parity (c.comp j) x) : ℤ) + 2 * (one (quadBit (c.comp j) x) : ℤ) +
       8 * (if r x = 2 then 1 else 0) +
       4 * (if r x = 3 ∧ weight c (j x) ≤ 16 then 1 else 0) := by
    by_cases e : x = 0
    · rw [ite_eq_left e]
      split_ifs <;> omega
    rw [ite_eq_right e,mul_zero,sub_zero]
    exact point f (sub x) (label x) (rank x m e)
  have z : Q.filter (fun x => x = 0) = {0} := by ext x; simp; intro h; exact h.symm ▸ zero
  have t := Finset.sum_le_sum p
  simp only [Finset.sum_const,nsmul_eq_mul,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    ← Finset.mul_sum,Finset.sum_boole,size,z,Finset.card_singleton] at t
  have ll := linear_hits size closed (parity (c.comp j))
  have qq := quadratic_hits size closed (paddedQuadratic (c.comp j))
  have div := divisible size closed j c
  omega
end

-- FourPriceData
/-! Weighted four-spaces and ruling planes. Both families contribute at the origin to the character transform. -/
section
variable {X : Type} [AddCommGroup X] [Module F X] [Fintype X]
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)} {u v : V}
variable {j : X →ₗ[F] M} {r : X → ℕ}

/-- The pointwise input needed from the analysis of a single four-space. -/
def Price (r : X → ℕ) (c : M →ₗ[F] (I → F)) (j : X →ₗ[F] M) :=
  ∀ Q : Finset X, Q.card = 16 → 0 ∈ Q →
    (∀ x ∈ Q, ∀ y ∈ Q, x + y ∈ Q) →
    (∀ x ∈ Q, x ≠ 0 → r x = 2 ∨ r x = 3) →
      272 - 8*((Q.filter fun x => r x = 2).card : ℤ) -
        8*((Q.filter fun x => r x = 3 ∧ weight c (j x) ≤ 16).card : ℤ)
        ≤ ∑ x ∈ Q, (weight c (j x) : ℤ)

/-- Charge at a point before adding the plane weights. -/
def load (A : Finset (Finset X)) (q : Finset X → ℤ) (x : X) :=
  ∑ Q ∈ A, if x ∈ Q then q Q else 0

def joint (A B : Finset (Finset X)) (q z : Finset X → ℤ) (x : X) :=
  load A q x + ∑ P ∈ B, if x ∈ insert 0 P then 4 * z P else 0

def cost (r : X → ℕ) (A : Finset (Finset X)) (q : Finset X → ℤ) :=
  ∑ Q ∈ A, q Q * ((Q.filter fun x => r x = 2).card : ℤ)

/-- Integer data for (95). Neither the four-spaces nor the ruling planes
    need to be exhaustive. C can be any upper bound on the rank-three load,
    and L any lower bound on the transform of the joint weights. -/
structure Certificate (r : X → ℕ) where
  A : Finset (Finset X)
  B : Finset (Finset X)
  q : Finset X → ℤ
  z : Finset X → ℤ
  C : ℤ
  L : ℤ
  size : ∀ Q ∈ A, Q.card = 16
  zero : ∀ Q ∈ A, 0 ∈ Q
  closed : ∀ Q ∈ A, ∀ x ∈ Q, ∀ y ∈ Q, x+y ∈ Q
  ranks : ∀ Q ∈ A, ∀ x ∈ Q, x ≠ 0 → r x = 2 ∨ r x = 3
  planes : ∀ P ∈ B, RankTriple r P
  nonneg : ∀ Q ∈ A, 0 ≤ q Q
  plane_nonneg : ∀ P ∈ B, 0 ≤ z P
  cap : 0 ≤ C
  bounded : ∀ x, r x = 3 → load A q x ≤ C
  columns : ∀ l, L ≤ walsh (joint A B q z) l
  gap : 16 * (11*C + cost r A q + 11*(∑ P ∈ B, z P)) < 34*L

section Count
variable {Y : Type} [Fintype Y]

theorem rearrange {J : Type} (A : Finset J) (P : J → Finset Y) (q : J → ℤ) (m : Y → ℤ) :
    (∑ x, (∑ i ∈ A, if x ∈ P i then q i else 0) * m x) =
      ∑ i ∈ A, q i * ∑ x ∈ P i, m x := by
  simp only [Finset.sum_mul,ite_mul,zero_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Finset.sum_ite_mem,Finset.univ_inter,Finset.mul_sum]

end Count

variable (A B : Finset (Finset X)) (q z : Finset X → ℤ)

omit [AddCommGroup X] [Module F X] in
theorem load_sum (m : X → ℤ) : ∑ x, load A q x * m x =
    ∑ Q ∈ A, q Q * ∑ x ∈ Q, m x :=
  rearrange A id q m

omit [Module F X] in
theorem joint_sum (m : X → ℤ) : ∑ x, joint A B q z x * m x =
    (∑ x, load A q x * m x) + ∑ P ∈ B, 4 * z P * ∑ x ∈ insert 0 P, m x := by
  simp only [joint,add_mul,Finset.sum_add_distrib]
  rw [rearrange B (fun P => insert 0 P) (fun P => 4*z P)]

omit [Fintype X] in
theorem plane_size {P : Finset X} (h : Triple j P) : (insert 0 P).card = 4 := by
  obtain ⟨x,y,nx,ny,ne,rfl,_⟩ := h
  have h0 : (0:X) ∉ ({x,y,x+y} : Finset X) := by
    have u := (Square.add_zero_iff x y).not.mpr ne
    simp [Ne.symm nx,Ne.symm ny,Ne.symm u]
  have h1 : x ∉ ({y,x+y} : Finset X) := by simp [ne,ny]
  have h2 : y ∉ ({x+y} : Finset X) := by simp [nx]
  rw [Finset.card_insert_of_notMem h0,Finset.card_insert_of_notMem h1,
    Finset.card_insert_of_notMem h2,Finset.card_singleton]

theorem total (size : ∀ Q ∈ A, Q.card = 16) (planes : ∀ P ∈ B, Triple j P) :
    (∑ x, joint A B q z x) = 16*(∑ Q ∈ A, q Q) + 16*(∑ P ∈ B, z P) := by
  have s := joint_sum A B q z (fun _ => 1)
  rw [load_sum] at s
  simp only [mul_one,Finset.sum_const,nsmul_eq_mul] at s
  rw [s,Finset.mul_sum,Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl (fun Q m => ?_)
    rw [size Q m,Nat.cast_ofNat,mul_comm]
  refine Finset.sum_congr rfl (fun P m => ?_)
  rw [plane_size (planes P m),Nat.cast_ofNat]
  ring
end

-- FourPriceLoss
/-! Charge each exceptional rank-three test at most once for every four-space containing it. -/
section
variable {X : Type} [AddCommGroup X] [Module F X] [Fintype X]
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)} {u v : V}
variable {j : X →ₗ[F] M} {r : X → ℕ}

variable (A : Finset (Finset X)) (q : Finset X → ℤ)

omit [AddCommGroup X] [Module F X] in
theorem charge (exception : X → Prop) [DecidablePred exception] {C : ℤ}
    (cap : 0 ≤ C) (point : ∀ x, exception x → load A q x ≤ C)
    (few : (Finset.univ.filter exception).card ≤ 11) :
    (∑ Q ∈ A, q Q * ((Q.filter exception).card : ℤ)) ≤ 11*C := by
  have upper := Finset.sum_le_sum (s:=Finset.univ.filter exception)
    (fun x h => point x (Finset.mem_filter.mp h).2)
  rw [Finset.sum_const,nsmul_eq_mul] at upper
  have eq := load_sum A q (fun x => if exception x then 1 else 0)
  simp only [mul_ite,mul_one,mul_zero,Finset.sum_boole] at eq
  rw [← eq,← Finset.sum_filter]
  exact upper.trans (mul_le_mul_of_nonneg_right (by omega) cap)

theorem exceptional (f : Setup a b c u v) (inj : Function.Injective j)
    (sub : ∀ x, j x ∈ neighbour b c u v) (label : ∀ x, r x = rk (j x))
    {C : ℤ} (cap : 0 ≤ C) (bounded : ∀ x, r x = 3 → load A q x ≤ C) :
    (∑ Q ∈ A, q Q * ((Q.filter fun x => r x = 3 ∧ weight c (j x) ≤ 16).card : ℤ)) ≤
      11*C := by
  apply charge A q _ cap (fun x h => bounded x h.1)
  let D := Finset.univ.filter fun x => r x = 3 ∧ weight c (j x) ≤ 16
  have cases (y) (m : y ∈ D.image j) :
      y ∈ neighbour b c u v ∧ rk y = 3 ∧ weight c y ≤ 16 := by
    obtain ⟨x,h,rfl⟩ := Finset.mem_image.mp m
    obtain ⟨p,t⟩ := (Finset.mem_filter.mp h).2
    exact ⟨sub x,(label x).symm.trans p,t⟩
  have e := (f.long_count (D.image j) (fun y m => (cases y m).1)
    (fun y m => (cases y m).2.1) (fun y m => (cases y m).2.2)).1
  rwa [Finset.card_image_of_injective _ inj] at e

theorem lower (f : Setup a b c u v) (inj : Function.Injective j)
    (sub : ∀ x, j x ∈ neighbour b c u v) (label : ∀ x, r x = rk (j x))
    (price : Price r c j)
    (size : ∀ Q ∈ A, Q.card = 16) (zero : ∀ Q ∈ A, 0 ∈ Q)
    (closed : ∀ Q ∈ A, ∀ x ∈ Q, ∀ y ∈ Q, x+y ∈ Q)
    (ranks : ∀ Q ∈ A, ∀ x ∈ Q, x ≠ 0 → r x = 2 ∨ r x = 3)
    (nonneg : ∀ Q ∈ A, 0 ≤ q Q)
    {C : ℤ} (cap : 0 ≤ C) (bounded : ∀ x, r x = 3 → load A q x ≤ C) :
    272*(∑ Q ∈ A, q Q) - 8 * cost r A q - 8*(11*C) ≤
      ∑ x, load A q x * (weight c (j x) : ℤ) := by
  have per (Q : Finset X) (m : Q ∈ A) :
      272*q Q - 8*(q Q * ((Q.filter fun x => r x = 2).card : ℤ)) -
        8*(q Q * ((Q.filter fun x => r x = 3 ∧ weight c (j x) ≤ 16).card : ℤ)) ≤
      q Q * ∑ x ∈ Q, (weight c (j x) : ℤ) := by
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
      (price Q (size Q m) (zero Q m) (closed Q m) (ranks Q m)) (nonneg Q m))
    ring
  have h := Finset.sum_le_sum per
  simp only [Finset.sum_sub_distrib,← Finset.mul_sum] at h
  have ex := exceptional A q f inj sub label cap bounded
  rw [load_sum,cost]
  omega
end

-- FourPriceCertificate
/-! Inequality (95) at the checker’s scale. The upper bound uses only the 34 ordinary coordinates. -/
section
variable {X : Type} [AddCommGroup X] [Module F X] [Fintype X]
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)} {u v : V}
variable {j : X →ₗ[F] M} {r : X → ℕ}

variable (A B : Finset (Finset X)) (q z : Finset X → ℤ)

theorem plane_lower (pc : Profile23 c)
    (planes : ∀ P ∈ B, Triple j P) (nonneg : ∀ P ∈ B, 0 ≤ z P) :
    (∑ x, load A q x * (weight c (j x) : ℤ)) + 184*(∑ P ∈ B, z P) ≤
      ∑ x, joint A B q z x * (weight c (j x) : ℤ) := by
  rw [joint_sum,Finset.mul_sum]
  apply add_le_add le_rfl (Finset.sum_le_sum _)
  intro P m
  have r := Coverage.raw_plane pc (planes P m)
  have eq (x) : mass ((c.comp j) x) = weight c (j x) := by
    simp only [mass,one,Finset.sum_boole,Nat.cast_id]; rfl
  simp_rw [eq] at r
  have h : 46 ≤ ∑ x ∈ insert 0 P, (weight c (j x) : ℤ) := by
    exact r.trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_insert _ _)
      (fun x _ _ => Int.natCast_nonneg _))
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h
    (mul_nonneg (by decide : (0:ℤ) ≤ 4) (nonneg P m)))
  ring

theorem upper (f : Setup a b c u v) (sub : ∀ x, j x ∈ neighbour b c u v)
    (h : X → ℤ) (L : ℤ) (columns : ∀ l, L ≤ walsh h l) :
    2*(∑ x, h x * (weight c (j x) : ℤ)) ≤ 34*((∑ x, h x) - L) := by
  let s := (supp b (ruling u v))ᶜ
  have size : s.card ≤ 34 := by
    have lim := f.card
    have sz : (supp b (ruling u v)).card = 8 := f.eight
    rw [Finset.card_compl]; omega
  have fit (x) : onSet s ((c.comp j) x) :=
    fun i n => away_iff.mp (sub x) i (by simpa [s] using n)
  have eq (x) : mass ((c.comp j) x) = weight c (j x) := by
    simp only [mass,one,Finset.sum_boole,Nat.cast_id]; rfl
  have h := weighted_length (c.comp j) h s fit size L columns
  simp_rw [eq] at h
  exact h

/-- A necessary inequality on arbitrary selected subspaces and weights. -/
theorem necessary (f : Setup a b c u v) (inj : Function.Injective j)
    (sub : ∀ x, j x ∈ neighbour b c u v) (label : ∀ x, r x = rk (j x))
    (price : Price r c j)
    (size : ∀ Q ∈ A, Q.card = 16) (zero : ∀ Q ∈ A, 0 ∈ Q)
    (closed : ∀ Q ∈ A, ∀ x ∈ Q, ∀ y ∈ Q, x+y ∈ Q)
    (ranks : ∀ Q ∈ A, ∀ x ∈ Q, x ≠ 0 → r x = 2 ∨ r x = 3)
    (planes : ∀ P ∈ B, RankTriple r P)
    (nonneg : ∀ Q ∈ A, 0 ≤ q Q) (plane_nonneg : ∀ P ∈ B, 0 ≤ z P)
    {C : ℤ} (cap : 0 ≤ C) (bounded : ∀ x, r x = 3 → load A q x ≤ C)
    {L : ℤ} (columns : ∀ l, L ≤ walsh (joint A B q z) l) :
    34*L ≤ 16 * (11*C + cost r A q + 11*(∑ P ∈ B, z P)) := by
  have raw := lower A q f inj sub label price size zero closed ranks nonneg cap bounded
  have trip (P) (m : P ∈ B) : Triple j P := by
    apply as_triple
    rw [← funext label]
    exact planes P m
  have pl := plane_lower A B q z f.pc trip plane_nonneg
  have up := upper f sub _ L columns
  rw [total A B q z size trip] at up
  omega

theorem Certificate.reject (w : Certificate r) (f : Setup a b c u v)
    (j : X →ₗ[F] M) (inj : Function.Injective j) (sub : ∀ x, j x ∈ neighbour b c u v)
    (label : ∀ x, r x = rk (j x)) (price : Price r c j) : False :=
  (not_lt_of_ge (necessary w.A w.B w.q w.z f inj sub label price w.size w.zero w.closed w.ranks
    w.planes w.nonneg w.plane_nonneg w.cap w.bounded w.columns)) w.gap
end

-- FourRejection
/-! A weighted certificate contradicts the actual formula. The proof needs no assumed point costs. -/
section
variable {X : Type} [AddCommGroup X] [Module F X]
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)}
    {u v : V} {j : X →ₗ[F] M} {r : X → ℕ}

theorem from_points (f : Setup a b c u v)
    (sub : ∀ x, j x ∈ neighbour b c u v) (label : ∀ x, r x = rk (j x)) : Price r c j :=
  fun _ n z h p => local_price n h f sub label z p

variable [Fintype X]
theorem reject (w : Certificate r) (f : Setup a b c u v)
    (j : X →ₗ[F] M) (inj : Function.Injective j) (sub : ∀ x, j x ∈ neighbour b c u v)
    (label : ∀ x, r x = rk (j x)) : False :=
  w.reject f j inj sub label (from_points f sub label)
end

end Audit43.Binary.Eight.FourSpace
end

noncomputable section
namespace Audit43.Binary.Eight.SixCosets
open Module Expansion Costing Twenty Nineteen Eighteen TwentyOne TwentyTwo TwentyThree Square Fixed Coverage
open scoped Classical

-- SixCosetData
/-! The four-dimensional spectral case and its canonical coset coordinates. -/
section
variable {X : Type} [AddCommGroup X] [Module F X]

abbrev Plane (X : Type) [AddCommGroup X] [Module F X] := Submodule F (Frequencies X)

/-- Project by evaluating the forms in B. In basis coordinates these are
the four bits used to label the sixteen cosets in Section 55. -/
def project (B : Plane X) : X →ₗ[F] Frequencies B := B.subtype.flip

/-- The part of the spectral alternatives specialized to d = 4. -/
structure Spectrum (q : X → F) (B : Plane X) (P N : Finset (Frequencies X)) : Prop where
  pos : P.card = 10
  neg : N.card = 6
  zero : 0 ∈ N
  apart : Disjoint P N
  covered : ∀ l, l ∈ P ∪ N ↔ l ∈ B
  invert : ∀ x, 4 * sign (q x) =
    (∑ l ∈ P, sign (l x)) - ∑ l ∈ N, sign (l x)

variable {q : X → F} {B : Plane X} {P N : Finset (Frequencies X)}

namespace Spectrum
variable (s : Spectrum q B P N)
include s

theorem factors {x y : X} (e : project B x = project B y) : q x = q y := by
  have w (l) (h : l ∈ P ∪ N) : sign (l x) = sign (l y) :=
    congrArg sign (DFunLike.congr_fun e (⟨l,(s.covered l).mp h⟩ : B))
  have a := s.invert x
  rw [Finset.sum_congr rfl (fun l h => w l (Finset.mem_union_left _ h)),
    Finset.sum_congr rfl (fun l h => w l (Finset.mem_union_right _ h)),←s.invert y] at a
  exact (show ∀ a b : F, 4*sign a = 4*sign b → a = b by decide) _ _ a

theorem at_zero : q 0 = 0 := by
  have h := s.invert 0
  simp only [map_zero,Finset.sum_const,nsmul_eq_mul,s.pos,s.neg,show sign 0 = 1 by decide] at h
  rcases binary_scalar (q 0) with k|k
  · exact k
  rw [k,show sign 1 = -1 by decide] at h
  omega

theorem size [Fintype B] : Fintype.card B = 16 := by
  have e : ∑ l ∈ P ∪ N, (1 : ℕ) = ∑ _ : B, (1 : ℕ) :=
    Finset.sum_subtype (P ∪ N) s.covered (fun _ => (1 : ℕ))
  simp [Finset.card_union_of_disjoint s.apart,s.pos,s.neg] at e
  omega

end Spectrum
end

-- SixCosetTransform
/-! The Walsh transform of the restricted spectrum. -/
section
variable {X : Type} [AddCommGroup X] [Module F X] [Fintype X]
    {q : X → F} {B : Plane X} {P N : Finset (Frequencies X)}

/-- Sixteen-point transform of the restricted spectrum of h. -/
def projected (B : Plane X) [Fintype B] (h : X → ℤ) (t : Frequencies B) : ℤ :=
  ∑ l : B, walsh h l.val * sign (t l)
end

-- SixCosetPlanes
/-! If the projected plane loses rank, a nonzero point projects to zero and its bit vanishes. -/
section
variable {X : Type} [AddCommGroup X] [Module F X]
    {q : X → F} {B : Plane X} {P N : Finset (Frequencies X)}

def collapses (B : Plane X) (A : Finset X) : Prop := ∃ x ∈ A, project B x = 0

namespace Spectrum
variable (s : Spectrum q B P N)
include s

theorem at_kernel (x : X) (m : project B x = 0) : q x = 0 :=
  (s.factors (m.trans (map_zero _).symm)).trans s.at_zero

theorem plane {r : X → ℕ} (zero : r 0 ≠ 1) {A : Finset X}
    (h : RankTriple r A) (m : collapses B A) : planePay q A = 24 := by
  obtain ⟨x,y,rfl,a,b,c⟩ := h
  have nx : x ≠ 0 := fun e => zero (e ▸ a)
  have ny : y ≠ 0 := fun e => zero (e ▸ b)
  have ne : x ≠ y := fun e => zero (((add_zero_iff _ _).mpr e) ▸ c)
  have d : ∑ z ∈ ({x,y,x+y} : Finset X), q z = 0 := by
    rw [Finset.sum_insert (by simp [ne,ny]),Finset.sum_insert (by simp [nx]),
      Finset.sum_singleton]
    obtain ⟨z,hz,v⟩ := m
    simp only [Finset.mem_insert,Finset.mem_singleton] at hz
    rcases hz with p | p | p <;> subst z
    · rw [s.at_kernel _ v,zero_add,s.factors (x:=x+y) (y:=y)
        (by rw [map_add,v,zero_add]),twice]
    · rw [s.at_kernel _ v,zero_add,s.factors (x:=x+y) (y:=x)
        (by rw [map_add,v,add_zero]),twice]
    rw [s.at_kernel _ v,add_zero,s.factors ((add_zero_iff _ _).mp
      ((map_add (project B) x y).symm.trans v)),twice]
  rw [planePay,d]
  decide

end Spectrum

variable [Fintype X] {r : X → ℕ}

/-- Total weight of planes forced to have bit zero by their projection. -/
def extra (w : Prices r) (B : Plane X) :=
  ∑ A ∈ w.B, if collapses B A then w.z A else 0

theorem Spectrum.extra_le (s : Spectrum q B P N) {j : X →ₗ[F] M}
    (w : Prices (ranks j)) : extra w B ≤ w.bonus q := by
  have zero : ranks j 0 ≠ 1 := fun e => nz_of_one e (map_zero j)
  refine Finset.sum_le_sum fun A m => ?_
  split
  next h => rw [s.plane zero (w.planes A m) h]; exact (mul_one _).symm.le
  apply mul_nonneg (w.coefficients A m)
  rw [planePay]
  exact (show ∀ a : F, (0:ℤ) ≤ 24 - (one a : ℤ) - 23 by decide) _
end

-- SixCosetAbsolute
/-! The absolute Walsh sum obstruction (103), from the pointwise inversion identity. -/
section
variable {X : Type} [AddCommGroup X] [Module F X] [Fintype X]
    {q : X → F} {B : Plane X} {P N : Finset (Frequencies X)}

def energy (B : Plane X) [Fintype B] (h : X → ℤ) := ∑ l : B, |walsh h l.val|

namespace Spectrum
variable (s : Spectrum q B P N)
include s

theorem inversion (h : X → ℤ) :
    4*corr h q = (∑ l ∈ P, walsh h l) - ∑ l ∈ N, walsh h l := by
  have step (x : X) : 4 * (h x * sign (q x)) =
      (∑ l ∈ P, h x * sign (l x)) - ∑ l ∈ N, h x * sign (l x) := by
    rw [mul_left_comm,s.invert,mul_sub,Finset.mul_sum,Finset.mul_sum]
  unfold corr
  rw [Finset.mul_sum]
  simp_rw [step]
  rw [Finset.sum_sub_distrib,Finset.sum_comm,Finset.sum_comm (t:=N)]
  rfl

variable [Fintype B]

theorem absolute (h : X → ℤ) : -4*corr h q ≤ energy B h := by
  have rewrite : energy B h = ∑ l ∈ P ∪ N, |walsh h l| :=
    (Finset.sum_subtype (P ∪ N) s.covered (fun l => |walsh h l|)).symm
  rw [rewrite,Finset.sum_union s.apart,neg_mul,s.inversion,neg_sub,
    sub_eq_neg_add,←Finset.sum_neg_distrib]
  exact add_le_add (Finset.sum_le_sum (fun _ _ => neg_le_abs _))
    (Finset.sum_le_sum (fun _ _ => le_abs_self _))

omit [Fintype X] in
theorem dimension [FiniteDimensional F X] : finrank F B = 4 := by
  have a := s.size
  rw [cardF] at a
  exact Nat.pow_right_injective (by decide : 2 ≤ 2) a

theorem necessary {j : X →ₗ[F] M} (w : Prices (ranks j))
    (bound : w.G₀ + 4*w.bonus q ≤ -2*corr w.h q) :
    2*w.G₀ ≤ energy B w.h := by
  have nonneg : 0 ≤ extra w B :=
    Finset.sum_nonneg (fun A h => by split <;> first | exact w.coefficients A h | exact le_rfl)
  have e := s.extra_le w
  have k := s.absolute w.h
  omega

end Spectrum
end

-- SixCosetFive
/-! A sorting-independent lower bound and its equality to the five smallest plus zero. -/
section
variable {T : Type} [Zero T] [Fintype T]

/-- A lower bound for the sum on any six labels including zero. With k
the fifth order statistic on the nonzero labels it is exact. -/
def sixBound (g : T → ℤ) (k : ℤ) :=
  g 0 + 5*k - ∑ t ∈ Finset.univ.erase (0 : T), max (k-g t) 0
end

-- SixCosetGap
/-! The universal projected-gap disqualification criterion in Section 55. -/
section
variable {X : Type} [AddCommGroup X] [Module F X] [Fintype X]
    {q : X → F} {B : Plane X} {P N : Finset (Frequencies X)}
    {r : X → ℕ} {j : X →ₗ[F] M}

/-- Equation (99), followed by the projected plane and coset estimates.
I accounts for sixteen times the mass of zero fibers. -/
def gap (w : Prices r) (B : Plane X) (I : ℤ) :=
  4 * (w.G₀ + 4*extra w B - 2*w.T) + I

/-- The check for a potential four-space may discard it by (103), or
exhibit one integer cutoff giving a strictly positive projected gap. -/
def Reject (w : Prices r) (B : Plane X) [Fintype B] [Fintype (Frequencies B)] :=
  2*w.G₀ ≤ energy B w.h → ∃ k, 0 < gap w B (sixBound (projected B w.h) k)
end

-- SixCosetTest
/-! The short-spectrum test and finiteness of the frequency space. -/
section
variable {X : Type} [AddCommGroup X] [Module F X] [Fintype X]
    {r : X → ℕ} {j : X →ₗ[F] M} {q : X → F}

/-- Certificate interface for Sections 54 and 55. The shifted estimate
uses D = G₀. The only finite checks specific to d = 4 are on supports,
independent of the signs of their frequencies. -/
structure Test (w : Prices r) where
  shift : ℤ
  U : X → ℤ
  positive : 0 ≤ shift
  lower : 0 < w.G₀ - 256*shift
  rows : ∀ i l, |row (fun x => w.h x-shift) i l| ≤ U i
  strict : 4*(∑ i, U i) < (w.G₀-256*shift)^2
  supports : ∀ (B : Plane X) [Fintype B] [Fintype (Frequencies B)],
    finrank F B = 4 → Reject w B

theorem dual_finite (Y : Type) [AddCommGroup Y] [Module F Y] [FiniteDimensional F Y] :
    Nonempty (Fintype (Frequencies Y)) := by
  obtain ⟨i,_⟩ := binary_size (Frequencies Y)
  exact ⟨i⟩
end

-- PairedSpectrum
/-! An absolute Walsh bound after adding one character. No projected point masses are needed. -/
section
variable {X : Type} [AddCommGroup X] [Module F X] [Fintype X]
    {q : X → F} {B : Plane X} [Fintype B] {P N : Finset (Frequencies X)}

/-- A single point x gives an extra signed sum of size four.
The shift c = 0 recovers the unmodified absolute bound. -/
def shifted (B : Plane X) [Fintype B] (h : X → ℤ) (x : X) (d c : ℤ) :=
  ∑ l : B, |d * walsh h l.val + c * sign (l.val x)|

theorem Spectrum.shifted_absolute (s : Spectrum q B P N) (h : X → ℤ) (x : X) (d c : ℤ) :
    -(d * (4*corr h q) + c * (4*sign (q x))) ≤ shifted B h x d c := by
  let g := fun l : Frequencies X => d * walsh h l + c * sign (l x)
  have all : shifted B h x d c = ∑ l ∈ P ∪ N, |g l| :=
    (Finset.sum_subtype (P ∪ N) s.covered (fun l => |g l|)).symm
  have lin : d * (4*corr h q) + c * (4*sign (q x)) =
      (∑ l ∈ P, g l) - ∑ l ∈ N, g l := by
    simp only [g,s.inversion,s.invert,Finset.sum_add_distrib,← Finset.mul_sum,mul_sub]
    abel
  rw [lin,all,Finset.sum_union s.apart,neg_sub,sub_eq_neg_add,← Finset.sum_neg_distrib]
  exact add_le_add (Finset.sum_le_sum (fun _ _ => neg_le_abs _))
    (Finset.sum_le_sum (fun _ _ => le_abs_self _))

theorem Spectrum.shifted_bound {j : X →ₗ[F] M}
    (s : Spectrum q B P N) (w : Prices (ranks j))
    (forced : w.G₀ + 4*w.bonus q ≤ -2*corr w.h q)
    (x : X) (d c : ℤ) (hd : 0 ≤ d) :
    2*d*(w.G₀ + 4*extra w B) ≤ shifted B w.h x d c + 4*|c| := by
  have m : w.G₀ + 4*extra w B ≤ -2*corr w.h q := by
    have := s.extra_le w
    omega
  have z : c * (4*sign (q x)) ≤ 4*|c| := by
    rcases binary_scalar (q x) with k|k
    · rw [k,show sign 0 = 1 by decide]
      have := le_abs_self c
      omega
    rw [k,show sign 1 = -1 by decide]
    have := neg_le_abs c
    omega
  calc
    _ ≤ 2*d*(-2*corr w.h q) := mul_le_mul_of_nonneg_left m (by omega)
    _ = -(d * (4*corr w.h q) + c * (4*sign (q x))) + c * (4*sign (q x)) := by ring
    _ ≤ _ := add_le_add (s.shifted_absolute w.h x d c) z
end

-- PairedSpectrumCheck
/-! One witness per surviving frequency space, with an optional test at zero shift. -/
section
variable {X : Type} [AddCommGroup X] [Module F X] [Fintype X]
    {q : X → F} {B : Plane X} [Fintype B] {P N : Finset (Frequencies X)}
    {r : X → ℕ} {j : X →ₗ[F] M} {w : Prices r}

/-- If the elementary bound (103) holds, exhibit a point and a shift
that contradict the stronger inequality with the projected plane weights. -/
def ShiftReject (w : Prices r) (B : Plane X) [Fintype B] : Prop :=
  2*w.G₀ ≤ energy B w.h →
    ∃ (x : X) (d c : ℤ), 0 ≤ d ∧ shifted B w.h x d c + 4*|c| < 2*d*(w.G₀ + 4*extra w B)

theorem shift_base (h : energy B w.h < 2*(w.G₀ + 4*extra w B)) :
    ShiftReject w B := by
  intro _
  refine ⟨0,1,0,by decide,?_⟩
  simpa only [shifted,energy,zero_mul,add_zero,one_mul,mul_one,abs_zero,mul_zero] using h

theorem shift_at (x : X) (d : ℤ) (hd : 0 ≤ d)
    (h : shifted B w.h x d w.T + 4*w.T < 2*d*(w.G₀ + 4*extra w B)) :
    ShiftReject w B := by
  have p : 0 ≤ w.T := Finset.sum_nonneg fun t _ => w.points t
  exact fun _ => ⟨x,d,w.T,hd,by rwa [abs_of_nonneg p]⟩

theorem Spectrum.shift_impossible (s : Spectrum q B P N)
    (w : Prices (ranks j)) (forced : w.G₀ + 4*w.bonus q ≤ -2*corr w.h q)
    (out : ShiftReject w B) : False := by
  obtain ⟨x,d,c,hd,lt⟩ := out (s.necessary w forced)
  exact (s.shifted_bound w forced x d c hd).not_gt lt
end

-- LocalSpectral
/-! The d = 2 branch is forced after the signed-correlation and four-space checks. -/
section
variable {X : Type} [AddCommGroup X] [Module F X] [Fintype X] [FiniteDimensional F X]
    {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)} {u v : V} {j : X →ₗ[F] M}

/-- Properties checked by the local second moment and the support search. -/
structure LocalTest {r : X → ℕ} (w : Prices r) : Prop where
  small : ∀ {q : X → F}, Quadratic q → w.G₀ ≤ -2*corr w.h q → walsh (sign ∘ q) 0 < -128
  supports : ∀ (B : Plane X) [Fintype B], finrank F B = 4 → ShiftReject w B

omit [FiniteDimensional F X] in
theorem LocalTest.bias {w : Prices (ranks j)} (t : LocalTest w)
    {q : X → F} (a : Quadratic q) (bound : w.G₀ + 4*w.bonus q ≤ -2*corr w.h q) :
    walsh (sign ∘ q) 0 < -128 := by
  have nn : 0 ≤ w.bonus q := by
    apply Finset.sum_nonneg
    intro A m
    refine mul_nonneg (w.coefficients A m) ?_
    rw [planePay]
    exact (show ∀ x : F, (0:ℤ) ≤ 24 - (one x : ℤ) - 23 by decide) _
  exact t.small a (by omega)

theorem LocalTest.excludes {w : Prices (ranks j)} (t : LocalTest w)
    {q : X → F} (bound : w.G₀ + 4*w.bonus q ≤ -2*corr w.h q) {B : Plane X}
    {P N : Finset (Frequencies X)} (s : Spectrum q B P N) : False := by
  obtain ⟨_,_⟩ := binary_size B
  exact s.shift_impossible w bound (t.supports B s.dimension)

/-- From the shifted-row and shifted support checks to the remaining
two-dimensional supports, with the exact necessary inequality for them. -/
theorem local_two (f : Setup a b c u v) (ind : IndependentPairs a b)
    (inj : Function.Injective j) (sub : ∀ x, j x ∈ neighbour b c u v)
    (dim : finrank F X = 10) (w : Prices (ranks j)) (test : LocalTest w) :
    ∃ P N : Finset (Frequencies X), P.card = 3 ∧ N.card = 1 ∧ 0 ∈ N ∧ Disjoint P N ∧
      (∀ l, l ∈ P ∪ N ↔ l ∈ LinearMap.range (polar (paddedQuadratic (c.comp j)))) ∧
      (∀ x, 2 * sign (quadBit (c.comp j) x) =
        (∑ l ∈ P, sign (l x)) - ∑ l ∈ N, sign (l x)) ∧
      w.G₀ + 4*w.bonus (quadBit (c.comp j)) ≤ Coverage.gain P N w := by
  obtain ⟨_⟩ := dual_finite X
  have bound := w.force_bonus f ind inj sub (q := quadBit (c.comp j)) (fun _ => rfl)
  have bias := test.bias (paddedQuadratic (c.comp j)) bound
  obtain ⟨d,P,N,cases,diff,sum,z,dis,sup,inv,price⟩ :=
    Coverage.alternatives (paddedQuadratic (c.comp j)) dim bias
  rcases cases with rfl|rfl
  · refine ⟨P,N,by omega,by omega,z,dis,sup,inv,?_⟩
    have e := price w.h
    unfold Coverage.gain
    omega
  exact (test.excludes bound (B := (polar (paddedQuadratic (c.comp j))).range)
    (P := P) (N := N) ⟨by omega,by omega,z,dis,sup,inv⟩).elim
end

end Audit43.Binary.Eight.SixCosets
end

noncomputable section
namespace Audit43.Binary.Eight.Coverage
open Module Expansion Costing Twenty Nineteen Eighteen TwentyOne TwentyTwo TwentyThree Square Fixed
open scoped Classical
open Geo RowEnd

-- TenChecks
/-! Separate the finite arithmetic and pencil classification from every tensor hypothesis. -/
section
abbrev Ten := Fin 10 → F
abbrev Box := MatL V Block.Trip

def Checked (r : Ten → ℕ) : Prop :=
  Nonempty (FourSpace.Certificate r) ∨
    ∃ w : Prices r, SixCosets.LocalTest w ∧ PairTable w

/-- It suffices to give coordinates on representatives of all ten-spaces
whose annihilator contains an equation of rank at least two. -/
def FiniteCover : Prop :=
  ∀ E : Submodule F Box, finrank F E = 10 → ¬ Atoms E →
    ∃ k : MatL Ten Box, Function.Injective k ∧ k.range ≤ E ∧ Checked (fun x => rho (k x))

variable {U : Space}

/-- Recover the original coordinates from the chart on the compressed ten-space. -/
theorem chart_of_cover (cover : FiniteCover) (dim : finrank F U = 10)
    (out : finrank F (Out U) = 3) (non : ¬ Atoms (compress U).range) :
    ∃ j : MatL Ten M, Function.Injective j ∧ (∀ x, j x ∈ U) ∧ Checked (ranks j) := by
  let e : Out U ≃ₗ[F] Block.Trip :=
    LinearEquiv.ofFinrankEq _ _ (by simpa [Block.Trip] using out)
  let L : MatL U Box := (changeOut e).comp (compress U)
  have inj : Function.Injective L := (change_inj e).comp (compress_inj U)
  have d := (LinearMap.finrank_range_of_inj inj).trans dim
  obtain ⟨k,h,p,c⟩ := cover L.range d (fun b => non (change_atoms e (compress U) b))
  obtain ⟨B,inv⟩ := backward L inj
  let j := U.subtype.comp (B.comp k)
  have back (x) : L (B (k x)) = k x := by
    obtain ⟨y,yh⟩ := p (show k x ∈ k.range from ⟨x,rfl⟩)
    rw [← yh,inv]
  have eq : ranks j = fun x => rho (k x) := by
    funext x
    change rk (B (k x)).val = _
    rw [compress_rank,← change_rank e]
    exact congrArg rho (back x)
  refine ⟨j,?_,fun x => (B (k x)).property,eq.symm ▸ c⟩
  intro x y v
  have t : B (k x) = B (k y) := Subtype.ext v
  exact h ((back x).symm.trans ((congrArg L t).trans (back y)))
end

-- StackEquiv
/-! The space of linear relations removes all changes of basis on the four columns. -/
section
/-- This kernel is the annihilator of the image of the stacked pair. -/
def relation (a b : Geo.D Box) := ((pull a).coprod (pull b)).ker

/-- Identify the two images through the common quotient and extend to the
entire target. No choice of complements is needed in the finite test. -/
theorem extend_from_kernel {X Y : Type} [AddCommGroup X] [Module F X]
    [AddCommGroup Y] [Module F Y] [FiniteDimensional F Y]
    {f g : MatL X Y} (h : f.ker = g.ker) :
    ∃ e : Y ≃ₗ[F] Y, ∀ x, e (f x) = g x := by
  let t := f.quotKerEquivRange.symm.trans
    ((Submodule.quotEquivOfEq _ _ h).trans g.quotKerEquivRange)
  obtain ⟨e,he⟩ := Submodule.exists_linearEquiv_restrict_eq t
  refine ⟨e,fun x => ?_⟩
  have s := he (f.quotKerEquivRange (f.ker.mkQ x))
  unfold t at s
  rw [LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply] at s
  exact s.symm

theorem stack_equiv {a b c d : Geo.D Box} (h : relation a b = relation c d) :
    ∃ e : V ≃ₗ[F] V, a.comp (pre e.toLinearMap) = c ∧ b.comp (pre e.toLinearMap) = d := by
  obtain ⟨e,w⟩ := extend_from_kernel (f := (pull a).coprod (pull b))
    (g := (pull c).coprod (pull d)) h
  refine ⟨e,pull_ext ?_,pull_ext ?_⟩
  · rw [pull_pre]
    apply LinearMap.ext
    intro x
    simpa only [LinearMap.comp_apply,LinearEquiv.coe_toLinearMap,
      LinearMap.coprod_apply,map_zero,add_zero] using w (x,0)
  · rw [pull_pre]
    apply LinearMap.ext
    intro x
    simpa only [LinearMap.comp_apply,LinearEquiv.coe_toLinearMap,
      LinearMap.coprod_apply,map_zero,zero_add] using w (0,x)
end

-- StackActionDefs
/-! The simultaneous row change and the three nonzero binary combinations. -/
section
inductive Pick
| x
| y
| xy
deriving DecidableEq

def Pick.use {X : Type} [AddCommGroup X] (i : Pick) (p q : X) : X :=
  match i with
  | .x => p
  | .y => q
  | .xy => p + q

def twist (e : Block.Trip ≃ₗ[F] Block.Trip) (i j : Pick)
    (x : Block.Trip × Block.Trip) := (e (i.use x.1 x.2), e (j.use x.1 x.2))
end

-- Panel
/-! Bit masks encode the simultaneous evaluation of a vector on all 64 inputs. -/
section
structure Panel where
  u : ℕ
  v : ℕ
  w : ℕ

def baseX : Panel := ⟨0xAAAAAAAAAAAAAAAA, 0xCCCCCCCCCCCCCCCC, 0xF0F0F0F0F0F0F0F0⟩
def baseY : Panel := ⟨0xFF00FF00FF00FF00, 0xFFFF0000FFFF0000, 0xFFFFFFFF00000000⟩

def digit (k n : ℕ) : F := if n.testBit k then 1 else 0

def Panel.read (p : Panel) (k : ℕ) : Block.Trip :=
  ![digit k p.u, digit k p.v, digit k p.w]

theorem digit_xor (k a b : ℕ) : digit k (a ^^^ b) = digit k a + digit k b := by
  simp only [digit, Nat.testBit_xor]
  cases a.testBit k <;> cases b.testBit k <;> decide

theorem digit_or (k a b : ℕ) : digit k (a ||| b) = 0 ↔ digit k a = 0 ∧ digit k b = 0 := by
  simp only [digit, Nat.testBit_or]
  cases a.testBit k <;> cases b.testBit k <;> decide

theorem digit_zero (k : ℕ) : digit k 0 = 0 := by simp [digit]

def slot (x y : Block.Trip) :=
  (x 0).val + 2 * (x 1).val + 4 * (x 2).val + 8 * (y 0).val + 16 * (y 1).val + 32 * (y 2).val

theorem panel_base (x y : Block.Trip) : baseX.read (slot x y) = x ∧ baseY.read (slot x y) = y := by
  have check : ∀ a b c d e f : F,
      let k := a.val + 2 * b.val + 4 * c.val + 8 * d.val + 16 * e.val + 32 * f.val
      digit k baseX.u = a ∧ digit k baseX.v = b ∧ digit k baseX.w = c ∧
        digit k baseY.u = d ∧ digit k baseY.v = e ∧ digit k baseY.w = f := by
    decide +kernel
  obtain ⟨a,b,c,d,e,f⟩ := check (x 0) (x 1) (x 2) (y 0) (y 1) (y 2)
  constructor <;> funext i <;> fin_cases i
  · exact a
  · exact b
  · exact c
  · exact d
  · exact e
  · exact f
end

-- PackLane
/-! Packed arithmetic over equal-width binary lanes. -/
section
def lane (w k v : ℕ) := (v >>> (w*k)) % (2^w)

theorem lane_eq (w k u : ℕ) : lane w k u = u / (2^w)^k % (2^w) := by
  rw [lane,Nat.shiftRight_eq_div_pow,pow_mul]

theorem lane_add {w n u v : ℕ} (p : ∀ k < n, lane w k u + lane w k v < 2^w) :
    ∀ k < n, lane w k (u+v) = lane w k u + lane w k v := by
  simp only [lane_eq] at p ⊢
  have step (k : ℕ) (hk : k ≤ n) :
      (u+v) / (2^w)^k = u / (2^w)^k + v / (2^w)^k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ,← Nat.div_div_eq_div_mul,← Nat.div_div_eq_div_mul,← Nat.div_div_eq_div_mul,
        ih (by omega),Nat.add_div (by positivity),ite_eq_right (not_le.mpr (p k hk)),add_zero]
  intro k hk
  rw [step k hk.le,Nat.add_mod,Nat.mod_eq_of_lt (p k hk)]

theorem lane_mul {w n c u : ℕ} (p : ∀ k < n, c * lane w k u < 2^w) :
    ∀ k < n, lane w k (c*u) = c * lane w k u := by
  simp only [lane_eq] at p ⊢
  have step (k : ℕ) (hk : k ≤ n) :
      (c*u) / (2^w)^k = c * (u / (2^w)^k) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ,← Nat.div_div_eq_div_mul,← Nat.div_div_eq_div_mul,ih (by omega)]
      let x := u / (2^w)^k
      have h : c*x = c*(x % 2^w) + 2^w * (c*(x / 2^w)) := by
        rw [mul_left_comm (2^w) c,← mul_add,Nat.mod_add_div]
      rw [h,Nat.add_mul_div_left _ _ (by positivity),Nat.div_eq_of_lt (p k hk),zero_add]
  intro k hk
  rw [step k hk.le,← Nat.mul_mod_mod,Nat.mod_eq_of_lt (p k hk)]

theorem lane_bit {w : ℕ} (hw : 0 < w) (k i : ℕ) :
    lane w k (1 <<< (w*i)) = if k=i then 1 else 0 := by
  have gt : 1 < 2^w := Nat.one_lt_two_pow hw.ne'
  rw [lane_eq,Nat.shiftLeft_eq,one_mul,pow_mul]
  rcases lt_trichotomy k i with q|rfl|q
  · rw [ite_eq_right q.ne,Nat.pow_div q.le (by positivity)]
    exact Nat.mod_eq_zero_of_dvd (dvd_pow_self _ (by omega : i-k ≠ 0))
  · rw [ite_eq_left rfl,Nat.div_self (by positivity),Nat.mod_eq_of_lt gt]
  rw [ite_eq_right q.ne',Nat.div_eq_of_lt (Nat.pow_lt_pow_right gt q),Nat.zero_mod]

theorem lane_bits (w k v : ℕ) (h : ∀ i, 0 < i → i < w → v.testBit (w*k+i) = false)
    (hw : 0 < w) : lane w k v = (v.testBit (w*k)).toNat := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [lane,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight,Nat.testBit_bool_toNat]
  by_cases z : i = 0
  · simp [z,hw]
  by_cases t : i < w
  · simp [z,h i (Nat.pos_of_ne_zero z) t]
  simp [z,t]
end

-- PackSum
/-! Carry-free summation of a list of packed nonnegative integers. -/
section
theorem lane_sum_bound {X : Type} (L : List X) (p c : X → ℕ) {w n : ℕ}
    (h : ∀ t ∈ L, ∀ k < n, lane w k (p t) ≤ c t) :
    ∀ k < n, (L.map (fun t => lane w k (p t))).sum ≤ (L.map c).sum := by
  intro k hk
  induction L with
  | nil => simp
  | cons t L ih =>
    rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons]
    exact Nat.add_le_add (h t (by simp) k hk) (ih fun u hu => h u (List.mem_cons_of_mem _ hu))

theorem lane_sum {X : Type} (L : List X) (p c : X → ℕ) {w n : ℕ}
    (h : ∀ t ∈ L, ∀ k < n, lane w k (p t) ≤ c t) (b : (L.map c).sum < 2^w) :
    ∀ k < n, lane w k ((L.map p).sum) = (L.map (fun t => lane w k (p t))).sum := by
  induction L with
  | nil => simp [lane_eq]
  | cons t L ih =>
    rw [List.map_cons,List.sum_cons] at b
    have tail : ∀ u ∈ L, ∀ k < n, lane w k (p u) ≤ c u :=
      fun u hu => h u (List.mem_cons_of_mem _ hu)
    have r := ih tail (by omega)
    have small (k : ℕ) (hk : k < n) :
        lane w k (p t) + lane w k (L.map p).sum < 2^w := by
      rw [r k hk]
      exact lt_of_le_of_lt (Nat.add_le_add (h t (by simp) k hk)
        (lane_sum_bound L p c tail k hk)) b
    intro k hk
    rw [List.map_cons,List.sum_cons,lane_add small k hk,r k hk,List.map_cons,List.sum_cons]

theorem lane_sum_le {X : Type} (L : List X) (p c : X → ℕ) {w n : ℕ}
    (h : ∀ t ∈ L, ∀ k < n, lane w k (p t) ≤ c t) (b : (L.map c).sum < 2^w) :
    ∀ k < n, lane w k ((L.map p).sum) ≤ (L.map c).sum := by
  intro k hk
  rw [lane_sum L p c h b k hk]
  exact lane_sum_bound L p c h k hk
end

-- PanelForm
/-! Each of the 64 possible extra columns acts on the relation space by one equation. -/
section
def rowBit (m : ℕ) : Geo.D Block.Trip :=
  digit 0 m • (LinearMap.proj 0) + digit 1 m • (LinearMap.proj 1) +
    digit 2 m • (LinearMap.proj 2)

def sixBit (m : ℕ) : Geo.D (Block.Trip × Block.Trip) :=
  (rowBit m).coprod (rowBit (m / 8))

theorem rowBit_apply (m : ℕ) (x : Block.Trip) :
    rowBit m x = digit 0 m * x 0 + digit 1 m * x 1 + digit 2 m * x 2 := rfl

structure Pencil where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ

def Pencil.col (p : Pencil) : Fin 4 → ℕ := ![p.a,p.b,p.c,p.d]

def Panel.line (p : Panel) (m : ℕ) : ℕ :=
  (if m.testBit 0 then p.u else 0) ^^^ (if m.testBit 1 then p.v else 0) ^^^
  (if m.testBit 2 then p.w else 0)

def bitLine (p q : Panel) (m : ℕ) : ℕ :=
  p.line m ^^^ q.line (m / 8)

def Pencil.out (s : Pencil) (p q : Panel) : ℕ :=
  bitLine p q s.a ||| bitLine p q s.b ||| bitLine p q s.c ||| bitLine p q s.d

theorem select_digit (m i k n : ℕ) :
    digit k (if m.testBit i then n else 0) = digit i m * digit k n := by
  unfold digit
  cases m.testBit i <;> simp

theorem panel_line (k m : ℕ) (p : Panel) : digit k (p.line m) = rowBit m (p.read k) := by
  simp only [Panel.line,digit_xor,select_digit]
  rfl

theorem bit_line (k m : ℕ) (p q : Panel) :
    digit k (bitLine p q m) = sixBit m (p.read k,q.read k) := by
  rw [bitLine,digit_xor,panel_line,panel_line]
  rfl
end

end Audit43.Binary.Eight.Coverage
end

-- Stripe
/-! Sparse bit masks for simultaneous evaluation on a binary cube. -/
noncomputable section
namespace Audit43.Binary.Eight.Coverage

/-- Grow a mask by doubling the number of width-`w` blocks at each step.
At step `i` keep only the upper copy. Choosing `i ≥ d` keeps both copies
throughout. -/
def stripeBuild (w i : ℕ) : ℕ → ℕ
  | 0 => 1
  | d+1 =>
    let t := stripeBuild w i d
    (if i = d then 0 else t) ||| (t <<< (w * 2^d))

def stripe (w d : ℕ) := stripeBuild w d d

def stripeVar (w d i : ℕ) := stripeBuild w i d

theorem stripeBuild_bit (w d i k j : ℕ) (hj : j < w) :
    (stripeBuild w i d).testBit (w*k+j) = true ↔
      k < 2^d ∧ j = 0 ∧ (d ≤ i ∨ k.testBit i = true) := by
  induction d generalizing k with
  | zero =>
    have hw : w ≠ 0 := by omega
    rw [stripeBuild,Nat.testBit_one_eq_true_iff_self_eq_zero]
    simp [hw]
  | succ d ih =>
    rw [stripeBuild,Nat.testBit_or,Nat.testBit_shiftLeft]
    by_cases h : k < 2^d
    · have l : w*k+j < w*2^d := calc
        w*k+j < w*k+w := Nat.add_lt_add_left hj _
        _ = w*(k+1) := (Nat.mul_succ _ _).symm
        _ ≤ w*2^d := Nat.mul_le_mul_left w h
      have gt : k < 2^(d+1) := by rw [pow_succ]; omega
      rw [decide_eq_false (Nat.not_le.mpr l),Bool.false_and,Bool.or_false]
      by_cases e : i = d
      · subst i
        simp [Nat.testBit_lt_two_pow h]
      rw [ite_eq_right e,ih]
      have eq : d ≤ i ↔ d+1 ≤ i := by omega
      simp [eq,h,gt]
    · obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt h)
      have ge : w*2^d ≤ w*(2^d+r)+j := by rw [Nat.mul_add]; omega
      have eq : w*(2^d+r)+j-w*2^d = w*r+j := by rw [Nat.mul_add]; omega
      have off : (if i = d then 0 else stripeBuild w i d).testBit (w*(2^d+r)+j) = false := by
        split
        · simp
        exact Bool.eq_false_iff.mpr (fun a => h ((ih _).mp a).1)
      rw [off,Bool.false_or,decide_eq_true ge,Bool.true_and,eq,ih]
      have gt : 2^d+r < 2^(d+1) ↔ r < 2^d := by rw [pow_succ]; omega
      rw [gt]
      by_cases hr : r < 2^d
      · rcases lt_trichotomy i d with h1|h1|h1
        · have h2 : ¬ d+1 ≤ i := by omega
          simp [Nat.testBit_two_pow_add_gt h1, Nat.not_le.mpr h1, h2]
        · subst i
          simp [Nat.testBit_two_pow_add_eq,Nat.testBit_lt_two_pow hr]
        · simp [h1.le,show d+1 ≤ i from h1]
      simp [hr]

theorem stripe_at (w d k : ℕ) (hw : 0 < w) (hk : k < 2^d) :
    (stripe w d).testBit (w*k) = true :=
  (stripeBuild_bit w d d k 0 hw).mpr ⟨hk,rfl,Or.inl le_rfl⟩

theorem stripe_var_at (w d i k : ℕ) (hw : 0 < w) (hi : i < d) (hk : k < 2^d) :
    (stripeVar w d i).testBit (w*k) = k.testBit i := by
  apply Bool.eq_iff_iff.mpr
  simpa [stripeVar,hk,Nat.not_le.mpr hi] using stripeBuild_bit w d i k 0 hw

theorem stripe_other (w d k j : ℕ) (hj : 0 < j) (h : j < w) (hk : k < 2^d) :
    (stripe w d).testBit (w*k+j) = false := by
  rw [Bool.eq_false_iff,ne_eq,stripe,stripeBuild_bit w d d k j h]
  simp [hk,hj.ne']

theorem stripe_var_other (w d i k j : ℕ) (hj : 0 < j) (h : j < w) :
    (stripeVar w d i).testBit (w*k+j) = false :=
  Bool.eq_false_iff.mpr fun e => hj.ne' ((stripeBuild_bit w d i k j h).mp e).2.1

theorem stripeBuild_lt (w d i : ℕ) (hw : 0 < w) :
    stripeBuild w i d < 2^(w*2^d) := by
  by_contra! h
  obtain ⟨n,hn,b⟩ := Nat.exists_ge_and_testBit_of_ge_two_pow h
  have eq := Nat.div_add_mod n w
  have bit := (stripeBuild_bit w d i (n/w) (n%w) (Nat.mod_lt _ hw)).mp (eq.symm ▸ b)
  have l := Nat.mul_le_mul_left w (Nat.succ_le_of_lt bit.1)
  rw [Nat.mul_succ] at l
  have := Nat.mod_lt n hw
  omega

theorem stripe_lt (w d : ℕ) (hw : 0 < w) : stripe w d < 2^(w*2^d) :=
  stripeBuild_lt w d d hw

end Audit43.Binary.Eight.Coverage
end

noncomputable section
namespace Audit43.Binary.Eight.Coverage
open Module Expansion Costing Twenty Nineteen Eighteen TwentyOne TwentyTwo TwentyThree Square Fixed
open scoped Classical
open Geo RowEnd

-- PackSumGuard
/-! A high bit in each 40-bit lane compares a packed value to a common scalar. -/
section
theorem stripe_lane_one (w d k : ℕ) (hw : 0 < w) (hk : k < 2^d) :
    lane w k (stripe w d) = 1 := by
  rw [lane_bits _ _ _ (fun i h t => stripe_other w d k i h t hk) hw,
    stripe_at w d k hw hk]
  rfl

theorem guard_bit (v k : ℕ) :
    v.testBit (40*k+39) = true ↔ 2^39 ≤ lane 40 k v := by
  have eq : v.testBit (40*k+39) = (lane 40 k v).testBit 39 := by
    rw [lane,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight]
    rfl
  rw [eq]
  constructor
  · intro t
    by_contra! l
    rw [Nat.testBit_lt_two_pow l] at t
    contradiction
  intro h
  have b : lane 40 k v < 2^40 := Nat.mod_lt _ (by positivity)
  obtain ⟨x,e⟩ := Nat.exists_eq_add_of_le h
  rw [e]
  rw [Nat.testBit_two_pow_add_eq,Nat.testBit_lt_two_pow (by omega : x < 2^39)]
  rfl

theorem guard_shift (mask k : ℕ) :
    (mask <<< 39).testBit (40*k+39) = mask.testBit (40*k) := by
  rw [Nat.testBit_shiftLeft,decide_eq_true (by omega),Bool.true_and,Nat.add_sub_cancel]

theorem guard_value {v d : ℕ} (hv : ∀ k < 1024, lane 40 k v < 2^39)
    (hd : d ≤ 2^39) (k : ℕ) (hk : k < 1024) :
    lane 40 k (v + d * stripe 40 10) = lane 40 k v + d := by
  have mul (j : ℕ) (hj : j < 1024) : d * lane 40 j (stripe 40 10) < 2^40 := by
    rw [stripe_lane_one 40 10 j (by decide) hj,mul_one]
    omega
  have e (j : ℕ) (hj : j < 1024) : lane 40 j (d * stripe 40 10) = d := by
    rw [lane_mul mul j hj,stripe_lane_one 40 10 j (by decide) hj,mul_one]
  have sm (j : ℕ) (hj : j < 1024) :
      lane 40 j v + lane 40 j (d * stripe 40 10) < 2^40 := by
    rw [e j hj]
    have := hv j hj
    omega
  rw [lane_add sm k hk,e k hk]
end

-- TenIndex
/-! Binary coordinates for the 1,024 points and all the linear functionals. -/
section
def unpack (m : ℕ) : Ten := fun i => digit i.val m

theorem unpack_xor (m n : ℕ) : unpack (m ^^^ n) = unpack m + unpack n :=
  funext fun i => digit_xor i.val m n

theorem unpack_zero : unpack 0 = 0 := funext fun i => digit_zero i.val

theorem unpack_inj {m n : ℕ} (hm : m < 1024) (hn : n < 1024) (h : unpack m = unpack n) :
    m = n := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 10
  · have e : digit i m = digit i n := congrFun h ⟨i,hi⟩
    unfold digit at e
    cases r : m.testBit i <;> cases s : n.testBit i <;> simp_all only [Bool.false_eq_true,
      ite_true,ite_false,zero_ne_one,one_ne_zero]
  have d : 1024 ≤ 2^i := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (show 10 ≤ i by omega)
  rw [Nat.testBit_lt_two_pow (hm.trans_le d),Nat.testBit_lt_two_pow (hn.trans_le d)]

def tenOrder : Fin 1024 ≃ Ten :=
  Equiv.ofBijective (fun t => unpack t.val) ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨fun i j h => Fin.ext (unpack_inj i.isLt j.isLt h),by rw [cardF Ten,finrank_pi]; simp⟩)

def key (t : Ten) := (tenOrder.symm t).val

theorem key_lt (t : Ten) : key t < 1024 := (tenOrder.symm t).isLt

theorem unpack_key (t : Ten) : unpack (key t) = t := tenOrder.apply_symm_apply t

theorem key_unpack {m : ℕ} (hm : m < 1024) : key (unpack m) = m :=
  unpack_inj (key_lt _) hm (unpack_key _)

theorem key_zero : key 0 = 0 := unpack_inj (key_lt _) (by decide)
  ((unpack_key _).trans unpack_zero.symm)

theorem key_add (s t : Ten) : key (s+t) = key s ^^^ key t :=
  unpack_inj (key_lt _) (Nat.xor_lt_two_pow (key_lt s) (key_lt t) (n:=10))
    (by rw [unpack_key,unpack_xor,unpack_key,unpack_key])

def frequency (t : Ten) : Geo.D Ten :=
  ∑ i, t i • (LinearMap.proj i : Geo.D Ten)

theorem frequency_eval (t u : Ten) : frequency t u = ∑ i, t i * u i := by
  simp [frequency,LinearMap.sum_apply]

theorem frequency_symm (t u : Ten) : frequency t u = frequency u t := by
  simp only [frequency_eval,mul_comm]

theorem frequency_all (l : Geo.D Ten) : ∃ t, l = frequency t := by
  let t : Ten := fun i => l (Pi.single i 1)
  refine ⟨t,LinearMap.ext fun x => ?_⟩
  have h : ∑ i, x i • (Pi.single i 1 : Ten) = x := by
    funext j
    simp [Finset.sum_apply,Pi.single_apply]
  have a := congrArg l h
  simp only [map_sum,map_smul,smul_eq_mul] at a
  rw [frequency_symm,frequency_eval]
  exact a.symm
end

end Audit43.Binary.Eight.Coverage
end

noncomputable section
namespace Audit43.Binary.Eight.Coverage
open Geo RowEnd Square
open scoped Classical

-- TenFlip
/-! Moving between the two lanes paired by a binary butterfly. -/
section
theorem low_xor_one (m : ℕ) (h : m % 2 ≠ 1) : m ^^^ 1 = m+1 := by
  have off : m % 2 = 0 := by omega
  have q : (m ^^^ 1) / 2 = m / 2 := by
    rw [Nat.xor_div_two_pow (n:=1)]
    exact Nat.xor_zero _
  have r : (m ^^^ 1) % 2 = 1 := by
    rw [Nat.xor_mod_two_pow (n:=1),pow_one,off,Nat.zero_xor]
  omega

theorem low_xor_pow (m i : ℕ) (h : m.testBit i = false) :
    m ^^^ 2^i = m + 2^i := by
  rw [Nat.testBit_eq_decide_div_mod_eq,decide_eq_false_iff_not] at h
  rw [← Nat.mod_add_div (m ^^^ 2^i) (2^i),Nat.xor_mod_two_pow,Nat.xor_div_two_pow,
    Nat.mod_self,Nat.xor_zero,Nat.div_self (by positivity),low_xor_one _ h,
    Nat.mul_succ,← add_assoc,Nat.mod_add_div]

theorem key_single (i : Fin 10) : key (Pi.single i 1) = 2^i.val := by
  have h : 2^i.val < 1024 := Nat.pow_lt_pow_right (by decide : 1 < (2:ℕ)) i.isLt
  have e : unpack (2^i.val) = Pi.single i 1 := by
    funext j
    simp [unpack,digit,Nat.testBit_two_pow,Pi.single_apply,Fin.val_inj,eq_comm]
  rw [← e,key_unpack h]

theorem key_digit (i : Fin 10) (x : Ten) : digit i.val (key x) = x i :=
  congrFun (unpack_key x) i

theorem key_test_zero (i : Fin 10) (x : Ten) :
    (key x).testBit i.val = false ↔ x i = 0 := by
  have h := key_digit i x
  rw [← h]
  unfold digit
  cases (key x).testBit i.val <;> decide

theorem key_flip_low (i : Fin 10) (x : Ten) (h : x i = 0) :
    key (x + Pi.single i 1) = key x + 2^i.val := by
  rw [key_add,key_single,low_xor_pow _ _ ((key_test_zero i x).mpr h)]

theorem key_flip_high (i : Fin 10) (x : Ten) (h : x i ≠ 0) :
    key x = key (x + Pi.single i 1) + 2^i.val := by
  have e : (x + Pi.single i 1 : Ten) i = 0 := by
    simp only [Pi.add_apply,Pi.single_eq_same]
    exact (show ∀ y : F, y ≠ 0 → y+1 = 0 by decide) _ h
  rw [← key_flip_low i _ e,add_assoc,twice,add_zero]
end

-- WalshSelect
/-! A lane-wide selector for each butterfly coordinate. -/
section
def sel (i : Fin 10) := (2^64-1) * stripeVar 64 10 i.val

def merge64 (i : Fin 10) (p q : ℕ) := p ^^^ ((p ^^^ q) &&& sel i)

theorem lane_xor (w k p q : ℕ) :
    lane w k (p ^^^ q) = lane w k p ^^^ lane w k q := by
  simp only [lane,Nat.shiftRight_eq_div_pow,Nat.xor_div_two_pow,Nat.xor_mod_two_pow]

theorem lane_and (w k p q : ℕ) :
    lane w k (p &&& q) = lane w k p &&& lane w k q := by
  simp only [lane,Nat.shiftRight_eq_div_pow,Nat.and_div_two_pow,Nat.and_mod_two_pow]

theorem stripeVar_lane (w d i k : ℕ) (hw : 0 < w) (hi : i < d) (hk : k < 2^d) :
    lane w k (stripeVar w d i) = (k.testBit i).toNat := by
  rw [lane_bits _ _ _ (fun j h t => stripe_var_other w d i k j h t) hw,
    stripe_var_at w d i k hw hi hk]

theorem sel_lane (i : Fin 10) (x : Ten) :
    lane 64 (key x) (sel i) = if x i = 0 then 0 else 2^64-1 := by
  have b (k : ℕ) (hk : k < 1024) :
      (2^64-1) * lane 64 k (stripeVar 64 10 i.val) < 2^64 := by
    rw [stripeVar_lane _ _ _ _ (by decide) i.isLt hk]
    cases k.testBit i.val <;> decide
  rw [sel,lane_mul b _ (key_lt x),stripeVar_lane _ _ _ _ (by decide) i.isLt (key_lt x)]
  simp only [← key_test_zero]
  cases (key x).testBit i.val <;> decide

theorem merge_lane (i : Fin 10) (p q : ℕ) (x : Ten) :
    lane 64 (key x) (merge64 i p q) =
      if x i = 0 then lane 64 (key x) p else lane 64 (key x) q := by
  rw [merge64,lane_xor,lane_and,lane_xor,sel_lane]
  split
  · rw [Nat.and_zero,Nat.xor_zero]
  have b (v : ℕ) : lane 64 (key x) v < 2^64 := Nat.mod_lt _ (by positivity)
  rw [Nat.and_two_pow_sub_one_of_lt_two_pow (Nat.xor_lt_two_pow (b p) (b q)),
    ← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]
end

end Audit43.Binary.Eight.Coverage
end

noncomputable section
namespace Audit43.Binary.Eight.Coverage
open Module Expansion Costing Twenty Nineteen Eighteen TwentyOne TwentyTwo TwentyThree Square Fixed
open scoped Classical
open Geo RowEnd

-- LaneDifference
/-! No borrow between fields. A high padding bit makes subtraction total. -/
section
theorem no_borrow {a b m : ℕ} (ha : a < m) (hb : b < m)
    (h : a ≤ (a + b) % m) : a+b < m := by
  by_contra! big
  have d : a+b-m < m := by omega
  rw [Nat.mod_eq_sub_mod big,Nat.mod_eq_of_lt d] at h
  omega

theorem lane_sub {w n u v q : ℕ} (eq : u + q = v)
    (h : ∀ k < n, lane w k u ≤ lane w k v) :
    ∀ k < n, lane w k u + lane w k q = lane w k v := by
  simp only [lane_eq] at h ⊢
  have go (k : ℕ) (hk : k ≤ n) :
      u / (2^w)^k + q / (2^w)^k = v / (2^w)^k ∧
      (k < n → u / (2^w)^k % 2^w + q / (2^w)^k % 2^w = v / (2^w)^k % 2^w) := by
    have d : u / (2^w)^k + q / (2^w)^k = v / (2^w)^k := by
      induction k with
      | zero => simpa
      | succ j ih =>
        have e := ih (by omega)
        have b := h j hk
        rw [← e,Nat.add_mod] at b
        have z := Nat.mod_lt (q / (2^w)^j) (by positivity : 0 < 2^w)
        have y := Nat.mod_lt (u / (2^w)^j) (by positivity : 0 < 2^w)
        have low : u / (2^w)^j % 2^w + q / (2^w)^j % 2^w < 2^w :=
          no_borrow y z b
        rw [pow_succ,← Nat.div_div_eq_div_mul,← Nat.div_div_eq_div_mul,
          ← Nat.div_div_eq_div_mul,← e,Nat.add_div (by positivity),
          ite_eq_right (Nat.not_le.mpr low),add_zero]
    refine ⟨d,fun m => ?_⟩
    have p := h k m
    rw [← d,Nat.add_mod] at p ⊢
    have z := Nat.mod_lt (q / (2^w)^k) (by positivity : 0 < 2^w)
    have y := Nat.mod_lt (u / (2^w)^k) (by positivity : 0 < 2^w)
    symm
    exact Nat.mod_eq_of_lt (no_borrow y z p)
  exact fun k hk => (go k hk.le).2 hk

theorem const64 {b : ℕ} (hb : b < 2^64) (k : ℕ) (hk : k < 1024) :
    lane 64 k (b * stripe 64 10) = b := by
  have m (j : ℕ) (hj : j < 1024) : b * lane 64 j (stripe 64 10) < 2^64 := by
    rw [stripe_lane_one _ _ _ (by decide) hj,mul_one]
    exact hb
  rw [lane_mul m k hk,stripe_lane_one _ _ _ (by decide) hk,mul_one]

def reflect64 (p b : ℕ) :=
  b * stripe 64 10 + (1 <<< (64*1024)) - p % (1 <<< (64*1024))

set_option exponentiation.threshold 70000 in
theorem truncate_lane (p k : ℕ) (hk : k < 1024) :
    lane 64 k (p % (1 <<< (64*1024))) = lane 64 k p := by
  rw [Nat.shiftLeft_eq,one_mul]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [lane,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight]
  by_cases a : i < 64
  · rw [decide_eq_true (show 64*k+i < 64*1024 by omega),Bool.true_and]
  simp [a]

theorem reflect_lane {p b : ℕ} (hb : b < 2^64) (h : ∀ k < 1024, lane 64 k p ≤ b)
    (k : ℕ) (hk : k < 1024) : lane 64 k (reflect64 p b) = b - lane 64 k p := by
  let u := p % (1 <<< (64*1024))
  let v := b * stripe 64 10 + (1 <<< (64*1024))
  have hu : u ≤ v := le_trans (Nat.mod_lt p (by rw [Nat.shiftLeft_eq]; positivity :
    0 < (1 : ℕ) <<< (64*1024))).le (Nat.le_add_left _ _)
  have a (j : ℕ) (hj : j < 1024) : lane 64 j (1 <<< (64*1024)) = 0 := by
    rw [lane_bit (by decide),ite_eq_right hj.ne]
  have e (j : ℕ) (hj : j < 1024) : lane 64 j v = b := by
    have m (i : ℕ) (hi : i < 1024) :
        lane 64 i (b * stripe 64 10) + lane 64 i (1 <<< (64*1024)) < 2^64 := by
      rw [a i hi,const64 hb i hi,add_zero]
      exact hb
    unfold v
    rw [lane_add m j hj,a j hj,add_zero,const64 hb j hj]
  have ok (j : ℕ) (hj : j < 1024) : lane 64 j u ≤ lane 64 j v := by
    unfold u
    rw [e j hj,truncate_lane p j hj]
    exact h j hj
  have t := lane_sub (Nat.add_sub_of_le hu) ok k hk
  rw [e k hk] at t
  change lane 64 k (v-u) = _
  unfold u at *
  rw [truncate_lane p k hk] at t
  omega
end

-- WalshMove
/-! Each shift by an integral number of 64-bit fields preserves alignment. -/
section
theorem lane_right (p d k : ℕ) : lane 64 k (p >>> (64*d)) = lane 64 (k+d) p := by
  rw [lane,lane,← Nat.shiftRight_add,add_comm (64*d),Nat.mul_add]

theorem lane_left (p d k : ℕ) : lane 64 (k+d) (p <<< (64*d)) = lane 64 k p := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [lane,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight,Nat.testBit_shiftLeft]
  rw [decide_eq_true (show 64*(k+d)+i ≥ 64*d by omega),Bool.true_and,
    show 64*(k+d)+i-64*d = 64*k+i by omega]

theorem lane_empty (p d k : ℕ) (h : k < d) : lane 64 k (p <<< (64*d)) = 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [lane,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight,Nat.testBit_shiftLeft,
    Nat.zero_testBit]
  by_cases hi : i < 64
  · rw [decide_eq_false (show ¬ 64*k+i ≥ 64*d by omega)]
    simp
  simp [hi]

def plusRow (p d : ℕ) := p + (p >>> (64*d))

def minusRow (p d b : ℕ) := (p <<< (64*d)) + reflect64 p (2*b)

theorem lane_plus {p b : ℕ} (bp : 4*b ≤ 2^64)
    (fit : ∀ k < 1024, lane 64 k p < 2*b)
    (k d : ℕ) (sm : k+d < 1024) :
    lane 64 k (plusRow p d) = lane 64 k p + lane 64 (k+d) p := by
  have r (i : ℕ) (hi : i < 1024-d) :
      lane 64 i p + lane 64 i (p >>> (64*d)) < 2^64 := by
    rw [lane_right]
    have := fit i (by omega)
    have := fit (i+d) (by omega)
    omega
  rw [plusRow,lane_add r k (by omega),lane_right]

theorem lane_minus {p b : ℕ} (bp : 4*b ≤ 2^64)
    (fit : ∀ k < 1024, lane 64 k p < 2*b)
    (k d : ℕ) (sm : k+d < 1024) :
    lane 64 (k+d) (minusRow p d b) =
      lane 64 k p + (2*b - lane 64 (k+d) p) := by
  have e (i : ℕ) (hi : i < 1024) :
      lane 64 i (reflect64 p (2*b)) = 2*b - lane 64 i p :=
    reflect_lane (by omega) (fun j hj => (fit j hj).le) i hi
  have r (i : ℕ) (hi : i < 1024) :
      lane 64 i (p <<< (64*d)) + lane 64 i (reflect64 p (2*b)) < 2^64 := by
    rw [e i hi]
    by_cases ii : i < d
    · rw [lane_empty p d i ii]; omega
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt ii)
    rw [add_comm d j,lane_left]
    have := fit j (by omega)
    omega
  rw [minusRow,lane_add r _ sm,lane_left,e _ sm]
end

end Audit43.Binary.Eight.Coverage
end

noncomputable section
namespace Audit43.Binary.Eight.Coverage
open Geo RowEnd Square
open scoped Classical

-- ButterflyEntry
/-! One Walsh butterfly replaces one identity factor with a two-point transform. -/
section
def butterfly (i : Fin 10) (f : Ten → ℤ) (x : Ten) : ℤ :=
  if x i = 0 then f x + f (x + Pi.single i 1) else f (x + Pi.single i 1) - f x

/-- In each untouched coordinate retain the identity matrix. -/
def factorAt (L : List (Fin 10)) (x y : Ten) (j : Fin 10) : ℤ :=
  if j ∈ L then sign (x j * y j) else if x j = y j then 1 else 0

def cubeEntry (L : List (Fin 10)) (x y : Ten) : ℤ := ∏ j, factorAt L x y j

theorem cube_empty (x y : Ten) : cubeEntry [] x y = if y = x then 1 else 0 := by
  by_cases eq : y = x
  · simp [cubeEntry,factorAt,eq]
  have diff : ∃ i, x i ≠ y i := by
    by_contra! same
    exact eq (funext same).symm
  obtain ⟨i,u⟩ := diff
  rw [ite_eq_right eq]
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  simp [factorAt,u]

theorem cube_factor (L : List (Fin 10)) (x y : Ten) (i : Fin 10) :
    cubeEntry L x y =
      factorAt L x y i * ∏ j ∈ Finset.univ.erase i, factorAt L x y j :=
  (Finset.mul_prod_erase _ _ (Finset.mem_univ i)).symm

theorem cube_step (L : List (Fin 10)) (i : Fin 10) (n : i ∉ L) (x y : Ten) :
    cubeEntry (L ++ [i]) x y =
      if x i = 0 then cubeEntry L x y + cubeEntry L (x + Pi.single i 1) y
      else cubeEntry L (x + Pi.single i 1) y - cubeEntry L x y := by
  have a : (∏ j ∈ Finset.univ.erase i, factorAt (L ++ [i]) x y j) =
      ∏ j ∈ Finset.univ.erase i, factorAt L x y j := by
    apply Finset.prod_congr rfl
    intro j m
    simp [factorAt,(Finset.mem_erase.mp m).1]
  have b : (∏ j ∈ Finset.univ.erase i, factorAt L (x + Pi.single i 1) y j) =
      ∏ j ∈ Finset.univ.erase i, factorAt L x y j := by
    apply Finset.prod_congr rfl
    intro j m
    simp [factorAt,Pi.single_eq_of_ne (Finset.mem_erase.mp m).1]
  have c : factorAt (L ++ [i]) x y i =
      if x i = 0 then factorAt L x y i + factorAt L (x + Pi.single i 1) y i
      else factorAt L (x + Pi.single i 1) y i - factorAt L x y i := by
    simp only [factorAt,List.mem_append,List.mem_singleton,n,false_or,ite_true,ite_false,
      Pi.add_apply,Pi.single_eq_same]
    exact (show ∀ x y : F, sign (x*y) =
      if x = 0 then (if x = y then (1:ℤ) else 0) + (if x+1 = y then 1 else 0)
      else (if x+1 = y then 1 else 0) - (if x = y then 1 else 0) by decide) _ _
  rw [cube_factor _ _ _ i, cube_factor L x y i, cube_factor L (x + Pi.single i 1) y i,a,b,c]
  split <;> simp only [add_mul,sub_mul]
end

-- Butterfly
/-! Any order visiting each coordinate once computes the Walsh transform. -/
section
theorem cube_sign (s : Finset (Fin 10)) (x y : Ten) :
    (∏ i ∈ s, sign (x i * y i)) = sign (∑ i ∈ s, x i * y i) := by
  induction s using Finset.induction with
  | empty => simp [sign]
  | @insert i s n ih => rw [Finset.prod_insert n,Finset.sum_insert n,sign_add,ih]

theorem cube_full (x y : Ten) :
    cubeEntry (List.finRange 10) x y = sign (frequency x y) := by
  simp only [cubeEntry,factorAt,List.mem_finRange,ite_true,cube_sign,frequency_eval]

theorem butterfly_list (L : List (Fin 10)) (unique : L.Nodup) (f : Ten → ℤ) (x : Ten) :
    (L.foldl (fun g i => butterfly i g) f) x = ∑ y, f y * cubeEntry L x y := by
  induction L using List.reverseRecOn generalizing x with
  | nil => simp [cube_empty]
  | append_singleton l i ih =>
    have h : i ∉ l ∧ l.Nodup := List.nodup_cons.mp (List.nodup_append_comm.mp unique)
    simp only [List.foldl_append,List.foldl_cons,List.foldl_nil,butterfly,ih h.2,
      cube_step l i h.1]
    split <;> simp only [mul_add,mul_sub,Finset.sum_add_distrib,Finset.sum_sub_distrib]

theorem butterfly_walsh (f : Ten → ℤ) (x : Ten) :
    ((List.finRange 10).foldl (fun g i => butterfly i g) f) x = walsh f (frequency x) := by
  rw [butterfly_list _ (List.nodup_finRange 10),walsh]
  simp only [cube_full]
end

end Audit43.Binary.Eight.Coverage
end

noncomputable section
namespace Audit43.Binary.Eight.Coverage
open Module Expansion Costing Twenty Nineteen Eighteen TwentyOne TwentyTwo TwentyThree Square Fixed
open scoped Classical
open Geo RowEnd

-- WalshStep
/-! A packed butterfly doubles the offset and maintains the signed transform. -/
section
def laneStage (p b : ℕ) (i : Fin 10) :=
  merge64 i (plusRow p (2^i.val)) (minusRow p (2^i.val) b)

def Stores (p b : ℕ) (f : Ten → ℤ) :=
  (∀ k < 1024, lane 64 k p < 2*b) ∧
  (∀ x : Ten, (lane 64 (key x) p : ℤ) = b + f x)

theorem stage_lane {p b : ℕ} {f : Ten → ℤ} (h : Stores p b f) (bp : 4*b ≤ 2^64)
    (i : Fin 10) (x : Ten) :
    lane 64 (key x) (laneStage p b i) < 2*(2*b) ∧
    (lane 64 (key x) (laneStage p b i) : ℤ) = ↑(2*b : ℕ) + butterfly i f x := by
  let y := x + Pi.single i 1
  have sx := key_lt x
  have sy := key_lt y
  have fx := h.1 _ sx
  have fy := h.1 _ sy
  have ex := h.2 x
  have ey := h.2 y
  rw [laneStage,merge_lane]
  unfold butterfly
  by_cases t : x i = 0
  · have e : key y = key x + 2^i.val := key_flip_low i x t
    rw [ite_eq_left t,ite_eq_left t,lane_plus bp h.1 _ _ (e ▸ sy),← e]
    change _ ∧ _ = _ + (f x + f y)
    omega
  have e : key x = key y + 2^i.val := key_flip_high i x t
  rw [ite_eq_right t,ite_eq_right t,e,lane_minus bp h.1 _ _ (e ▸ sx),← e]
  change _ ∧ _ = _ + (f y - f x)
  omega

theorem stage_stores {p b : ℕ} {f : Ten → ℤ} (h : Stores p b f) (bp : 4*b ≤ 2^64)
    (i : Fin 10) : Stores (laneStage p b i) (2*b) (butterfly i f) := by
  refine ⟨?_,fun x => (stage_lane h bp i x).2⟩
  intro k hk
  have t := (stage_lane h bp i (unpack k)).1
  rwa [key_unpack hk] at t
end

-- AbsGuard
/-! The top bit compares all 1,024 biased signed values to a common threshold. -/
section
def floor64 (v L : ℕ) : Bool :=
  ((v + (2^63-L) * stripe 64 10) &&& (stripe 64 10 <<< 63)) == (stripe 64 10 <<< 63)

def cap64 (v C : ℕ) : Bool :=
  ((v + (2^63-1-C) * stripe 64 10) &&& (stripe 64 10 <<< 63)) == 0

def lowerGuard (v U : ℕ) : Bool := floor64 v (2^62-U)

def absGuard (v U : ℕ) : Bool := lowerGuard v U && cap64 v (2^62+U)

theorem high_bit64 (v k : ℕ) :
    v.testBit (64*k+63) = true ↔ 2^63 ≤ lane 64 k v := by
  have eq : v.testBit (64*k+63) = (lane 64 k v).testBit 63 := by
    rw [lane,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight]
    rfl
  rw [eq]
  constructor
  · intro t
    by_contra! l
    rw [Nat.testBit_lt_two_pow l] at t
    contradiction
  intro h
  have b : lane 64 k v < 2^64 := Nat.mod_lt _ (by positivity)
  obtain ⟨x,e⟩ := Nat.exists_eq_add_of_le h
  rw [e,Nat.testBit_two_pow_add_eq,Nat.testBit_lt_two_pow (by omega : x < 2^63)]
  rfl

theorem high_stripe64 (k : ℕ) (hk : k < 1024) :
    (stripe 64 10 <<< 63).testBit (64*k+63) = true := by
  rw [Nat.testBit_shiftLeft,decide_eq_true (by omega),Bool.true_and,Nat.add_sub_cancel]
  exact stripe_at 64 10 k (by decide) hk

theorem high_add64 {v d : ℕ} (hp : ∀ k < 1024, lane 64 k v < 2^63)
    (hd : d ≤ 2^63) (k : ℕ) (hk : k < 1024) :
    lane 64 k (v + d * stripe 64 10) = lane 64 k v + d := by
  have hd' : d < 2^64 := by omega
  have p (i : ℕ) (hi : i < 1024) :
      lane 64 i v + lane 64 i (d * stripe 64 10) < 2^64 := by
    rw [const64 hd' _ hi]
    have := hp i hi
    omega
  rw [lane_add p _ hk,const64 hd' _ hk]

theorem floor64_ok {v L : ℕ} (h : floor64 v L = true) (hl : L ≤ 2^63)
    (hp : ∀ k < 1024, lane 64 k v < 2^63) (k : ℕ) (hk : k < 1024) :
    L ≤ lane 64 k v := by
  rw [floor64,beq_iff_eq] at h
  have bit := congrArg (fun z : ℕ => z.testBit (64*k+63)) h
  rw [Nat.testBit_and,high_stripe64 k hk,Bool.and_true,
    high_bit64,high_add64 hp (by omega) k hk] at bit
  omega

theorem cap64_ok {v C : ℕ} (h : cap64 v C = true) (hc : C < 2^63)
    (hp : ∀ k < 1024, lane 64 k v < 2^63) (k : ℕ) (hk : k < 1024) :
    lane 64 k v ≤ C := by
  rw [cap64,beq_iff_eq] at h
  have bit := congrArg (fun z : ℕ => z.testBit (64*k+63)) h
  rw [Nat.testBit_and,high_stripe64 k hk,Bool.and_true,Nat.zero_testBit,
    Bool.eq_false_iff,ne_eq,high_bit64,high_add64 hp (by omega) k hk] at bit
  omega

theorem lower_guard {v U : ℕ} (h : lowerGuard v U = true)
    (hp : ∀ k < 1024, lane 64 k v < 2^63) (k : ℕ) (hk : k < 1024) :
    -(U : ℤ) ≤ (lane 64 k v : ℤ) - 2^62 := by
  rw [lowerGuard] at h
  have := floor64_ok h (by omega) hp k hk
  omega

theorem abs_guard {v U : ℕ} (h : absGuard v U = true) (hu : U < 2^62)
    (hp : ∀ k < 1024, lane 64 k v < 2^63) (k : ℕ) (hk : k < 1024) :
    |(lane 64 k v : ℤ) - 2^62| ≤ (U : ℤ) := by
  rw [absGuard,Bool.and_eq_true] at h
  have := cap64_ok h.2 (by omega) hp k hk
  exact abs_le.mpr ⟨lower_guard h.1 hp k hk,by omega⟩
end

-- ShiftProductCell
/-! Form a signed product using nonnegative integer operations and a constant offset. -/
section
def values (h : ℕ) (x : Ten) : ℤ := lane 20 (key x) h

def productCell (h b j k : ℕ) : ℕ :=
  let u := lane 20 k h
  let v := lane 20 (k ^^^ j) h
  2^52 + u*v + b*b - b*(u+v)

def productPack (h b j : ℕ) : ℕ :=
  ((List.range 1024).map (fun k => productCell h b j k <<< (64*k))).sum

theorem values_lt (h k : ℕ) : lane 20 k h < 2^20 := Nat.mod_lt _ (by positivity)

theorem cell_fit (h b j k : ℕ) (hb : b < 2^20) :
    productCell h b j k < 2*2^52 := by
  have a := Nat.mul_le_mul (values_lt h k).le (values_lt h (k ^^^ j)).le
  have t := Nat.mul_le_mul hb.le hb.le
  dsimp only [productCell]
  omega

theorem cell_exact (h b j k : ℕ) (hb : b < 2^20) :
    (productCell h b j k : ℤ) =
      (2:ℤ)^52 + ((lane 20 k h : ℤ) - b) * ((lane 20 (k ^^^ j) h : ℤ) - b) := by
  have t := Nat.mul_le_mul hb.le
    (Nat.add_le_add (values_lt h k).le (values_lt h (k ^^^ j)).le)
  dsimp only [productCell]
  rw [Nat.cast_sub (by omega)]
  push_cast
  ring
end

-- ShiftProduct
/-! Scatter 1,024 products into disjoint 64-bit lanes and read them back. -/
section
theorem isolated_product {v : ℕ} (b : v < 2*2^52) (k i : ℕ) :
    lane 64 k (v <<< (64*i)) = if k = i then v else 0 := by
  have p (j : ℕ) (_ : j < k+1) : v * lane 64 j (1 <<< (64*i)) < 2^64 := by
    rw [lane_bit (by decide)]
    split <;> simp
    omega
  have e : v <<< (64*i) = v * (1 <<< (64*i)) := by
    rw [Nat.shiftLeft_eq,Nat.shiftLeft_eq,one_mul]
  rw [e,lane_mul p k (Nat.lt_succ_self _),lane_bit (by decide)]
  split <;> simp

theorem product_cell_lane (h b j : ℕ) (hb : b < 2^20) (k : ℕ) (hk : k < 1024) :
    lane 64 k (productPack h b j) = productCell h b j k := by
  let p := fun t => productCell h b j t <<< (64*t)
  have bound (t : ℕ) (_ : t ∈ List.range 1024) (i : ℕ) (_ : i < 1024) :
      lane 64 i (p t) ≤ 2*2^52 := by
    dsimp only [p]
    rw [isolated_product (cell_fit _ _ _ _ hb)]
    split
    · exact (cell_fit _ _ _ _ hb).le
    exact Nat.zero_le _
  have z : ((List.range 1024).map (fun _ => 2*2^52)).sum < 2^64 := by
    rw [List.map_const',List.sum_replicate,nsmul_eq_mul,List.length_range]
    decide
  rw [productPack,lane_sum _ p (fun _ => 2*2^52) bound z k hk,
    ← List.sum_toFinset _ List.nodup_range,Finset.sum_eq_single k]
  · exact (isolated_product (cell_fit _ _ _ _ hb) k k).trans (ite_eq_left rfl)
  · intro t _ ne
    exact (isolated_product (cell_fit _ _ _ _ hb) k t).trans (ite_eq_right ne.symm)
  simp [hk]

theorem product_fit (h b : ℕ) (hb : b < 2^20) (i : Ten) (k : ℕ) (hk : k < 1024) :
    lane 64 k (productPack h b (key i)) < 2*2^52 := by
  rw [product_cell_lane h b _ hb k hk]
  exact cell_fit _ _ _ _ hb

theorem product_lane (h b : ℕ) (hb : b < 2^20) (i x : Ten) :
    (lane 64 (key x) (productPack h b (key i)) : ℤ) =
      (2:ℤ)^52 + (values h x - b)*(values h (x+i) - b) := by
  rw [product_cell_lane h b _ hb _ (key_lt _),cell_exact _ _ _ _ hb,values,values,key_add]
end

-- PackedWalsh
/-! Ten simultaneous butterfly stages compute every Walsh coefficient. -/
section
def steps64 : List (Fin 10) → ℕ → ℕ → ℕ
  | [], p, _ => p
  | i::is, p, b => steps64 is (laneStage p b i) (2*b)

def walsh64 (p : ℕ) := steps64 (List.finRange 10) p (2^52)

theorem steps_stores (L : List (Fin 10)) {p b : ℕ} {f : Ten → ℤ}
    (h : Stores p b f) (le : 2 * (2^L.length * b) ≤ 2^64) :
    Stores (steps64 L p b) (2^L.length * b) (L.foldl (fun g i => butterfly i g) f) := by
  induction L generalizing p b f with
  | nil => simpa [steps64]
  | cons i is ih =>
    rw [steps64,List.length_cons,pow_succ,mul_assoc,List.foldl_cons]
    rw [List.length_cons,pow_succ,mul_assoc (2^is.length)] at le
    have ok : 4*b ≤ 2^64 := by
      have t : 2*b ≤ 2^is.length * (2*b) :=
        Nat.le_mul_of_pos_left _ (by positivity)
      omega
    exact ih (stage_stores h ok i) le

theorem walsh_stores {p : ℕ} {f : Ten → ℤ} (h : Stores p (2^52) f) :
    Stores (walsh64 p) (2^62) (fun x => walsh f (frequency x)) := by
  have s := steps_stores (List.finRange 10) h (by decide +kernel)
  have e : 2^(List.finRange 10).length * (2:ℕ)^52 = 2^62 := by decide +kernel
  rw [e,show (List.finRange 10).foldl (fun g i => butterfly i g) f =
    fun x => walsh f (frequency x) from funext (butterfly_walsh f)] at s
  exact s

def testRow (h b j u : ℕ) : Bool :=
  decide (u < 2^62) && absGuard (walsh64 (productPack h b j)) u

theorem test_row (h b : ℕ) (hb : b < 2^20) (i u : ℕ) (hi : i < 1024)
    (p : testRow h b i u = true) :
    ∀ l, |row (fun x => values h x - (b : ℤ)) (unpack i) l| ≤ (u : ℤ) := by
  obtain ⟨s,t⟩ := Bool.and_eq_true_iff.mp p
  have f : Stores (productPack h b (key (unpack i))) (2^52)
      (fun x => (values h x - b)*(values h (x + unpack i) - b)) :=
    ⟨product_fit h b hb (unpack i),product_lane h b hb (unpack i)⟩
  rw [key_unpack hi] at f
  have g := walsh_stores f
  intro l
  obtain ⟨x,rfl⟩ := frequency_all l
  have a := abs_guard t (of_decide_eq_true s) g.1 (key x) (key_lt _)
  rw [g.2] at a
  unfold row
  simpa using a
end

-- RawWalsh
/-! Evaluate the Walsh transform of the original point prices in 64-bit lanes. -/
section
def pricePack (h : ℕ) : ℕ :=
  ((List.range 1024).map (fun k => (2^52 + lane 20 k h) <<< (64*k))).sum

def rawWalsh (h : ℕ) := walsh64 (pricePack h)

def coefficient (v k : ℕ) : ℤ := (lane 64 k v : ℤ) - 2^62

theorem price_lane (h k : ℕ) (hk : k < 1024) :
    lane 64 k (pricePack h) = 2^52 + lane 20 k h := by
  let p := fun t => (2^52 + lane 20 t h) <<< (64*t)
  have fit (t : ℕ) : 2^52 + lane 20 t h < 2*2^52 := by
    have := values_lt h t
    omega
  have bound (t : ℕ) (_ : t ∈ List.range 1024) (i : ℕ) (_ : i < 1024) :
      lane 64 i (p t) ≤ 2*2^52 := by
    dsimp only [p]
    rw [isolated_product (fit t)]
    split
    · exact (fit t).le
    exact Nat.zero_le _
  have z : ((List.range 1024).map (fun _ => 2*2^52)).sum < 2^64 := by
    rw [List.map_const',List.sum_replicate,nsmul_eq_mul,List.length_range]
    decide
  rw [pricePack,lane_sum _ p (fun _ => 2*2^52) bound z k hk,
    ← List.sum_toFinset _ List.nodup_range,Finset.sum_eq_single k]
  · exact (isolated_product (fit k) k k).trans (ite_eq_left rfl)
  · intro t _ ne
    exact (isolated_product (fit t) k t).trans (ite_eq_right ne.symm)
  simp [hk]

theorem price_stores (h : ℕ) : Stores (pricePack h) (2^52) (values h) := by
  constructor
  · intro k hk
    rw [price_lane _ _ hk]
    have := values_lt h k
    omega
  intro x
  rw [price_lane _ _ (key_lt _),Nat.cast_add,values]

theorem raw_walsh (h k : ℕ) (hk : k < 1024) :
    coefficient (rawWalsh h) k = walsh (values h) (frequency (unpack k)) := by
  have e := (walsh_stores (price_stores h)).2 (unpack k)
  rw [key_unpack hk] at e
  rw [coefficient,rawWalsh,e]
  push_cast
  ring

theorem raw_total (h : ℕ) : coefficient (rawWalsh h) 0 = ∑ x, values h x := by
  rw [raw_walsh _ _ (by decide),unpack_zero,
    show frequency 0 = 0 by simp [frequency],walsh_zero]
end

end Audit43.Binary.Eight.Coverage
end

-- FourPriceRows
/-! Reading one four-space from the four generators in a price row. The coefficient is external to the row. -/
noncomputable section
namespace Audit43.Binary.Eight.FourSpace
open Module Expansion Costing Twenty Nineteen Eighteen TwentyOne TwentyTwo TwentyThree Square Fixed
open scoped Classical

variable {X : Type} [AddCommGroup X] [Module F X] {S : Finset X} {v : X}

def enlarge (S : Finset X) (v : X) : Finset X := S ∪ S.image (fun x => x + v)

def Closed (S : Finset X) := ∀ x ∈ S, ∀ y ∈ S, x+y ∈ S

omit [Module F X] in
theorem enlarge_zero (z : 0 ∈ S) (v : X) : 0 ∈ enlarge S v :=
  Finset.mem_union_left _ z

theorem enlarge_closed (h : Closed S) (v : X) : Closed (enlarge S v) := by
  intro x mx y my
  rcases Finset.mem_union.mp mx with m|m <;> rcases Finset.mem_union.mp my with n|n
  · exact Finset.mem_union_left _ (h x m y n)
  · obtain ⟨z,t,rfl⟩ := Finset.mem_image.mp n
    exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x+z,h _ m _ t,add_assoc _ _ _⟩)
  · obtain ⟨z,t,rfl⟩ := Finset.mem_image.mp m
    exact Finset.mem_union_right _ (Finset.mem_image.mpr
      ⟨z+y,h _ t _ n,by rw [add_right_comm]⟩)
  obtain ⟨a,t,rfl⟩ := Finset.mem_image.mp m
  obtain ⟨b,u,rfl⟩ := Finset.mem_image.mp n
  rw [add_add_add_comm,twice,add_zero]
  exact Finset.mem_union_left _ (h a t b u)

theorem split (h : Closed S) (n : v ∉ S) : Disjoint S (S.image fun x => x+v) := by
  apply Finset.disjoint_left.mpr
  intro a m p
  obtain ⟨x,t,rfl⟩ := Finset.mem_image.mp p
  have k := h x t _ m
  rw [← add_assoc,twice,zero_add] at k
  exact n k

theorem enlarge_size (h : Closed S) (n : v ∉ S) : (enlarge S v).card = 2*S.card := by
  rw [enlarge,Finset.card_union_of_disjoint (split h n),
    Finset.card_image_of_injective _ (fun _ _ e => add_right_cancel e)]
  omega

theorem enlarge_bias (h : Closed S) (n : v ∉ S) (l : X →ₗ[F] F) :
    bias (enlarge S v) l = if l v = 0 then 2 * bias S l else 0 := by
  rw [bias,enlarge,Finset.sum_union (split h n),Finset.sum_image
    (show Function.Injective (fun x : X => x+v) from fun _ _ e => add_right_cancel e).injOn]
  rcases binary_scalar (l v) with e|e
  · rw [ite_eq_left e,two_mul]; simp [e,bias]
  have t (x : F) : sign (x+1) = -sign x := (show ∀ x : F, sign (x+1) = -sign x by decide) _
  simp [map_add,e,t]

/-- The input order agrees with the successive doubling in the integer checker. -/
structure Row (X : Type) where
  a : X
  b : X
  c : X
  d : X

namespace Row
variable (R : Row X)

def points := enlarge (enlarge (enlarge (enlarge {0} R.a) R.b) R.c) R.d

def Independent :=
  R.a ≠ 0 ∧ R.b ∉ enlarge {0} R.a ∧ R.c ∉ enlarge (enlarge {0} R.a) R.b ∧
    R.d ∉ enlarge (enlarge (enlarge {0} R.a) R.b) R.c

omit [Module F X] in
theorem origin : 0 ∈ R.points :=
  enlarge_zero (enlarge_zero (enlarge_zero (enlarge_zero (Finset.mem_singleton_self _) _) _) _) _

theorem closed : Closed R.points := by
  apply enlarge_closed
  apply enlarge_closed
  apply enlarge_closed
  apply enlarge_closed
  simp [Closed]

theorem size (ok : R.Independent) : R.points.card = 16 := by
  have h : Closed ({0} : Finset X) := by simp [Closed]
  obtain ⟨a,b,c,d⟩ := ok
  have n : R.a ∉ ({0} : Finset X) := by simpa
  rw [points,enlarge_size (enlarge_closed (enlarge_closed (enlarge_closed h _) _) _) d,
    enlarge_size (enlarge_closed (enlarge_closed h _) _) c,
    enlarge_size (enlarge_closed h _) b,enlarge_size h n,Finset.card_singleton]

theorem transform (ok : R.Independent) (l : X →ₗ[F] F) :
    bias R.points l =
      if l R.a = 0 ∧ l R.b = 0 ∧ l R.c = 0 ∧ l R.d = 0 then 16 else 0 := by
  have h : Closed ({0} : Finset X) := by simp [Closed]
  obtain ⟨a,b,c,d⟩ := ok
  have n : R.a ∉ ({0} : Finset X) := by simpa
  rw [points,enlarge_bias (enlarge_closed (enlarge_closed (enlarge_closed h _) _) _) d,
    enlarge_bias (enlarge_closed (enlarge_closed h _) _) c,
    enlarge_bias (enlarge_closed h _) b,enlarge_bias h n]
  have z : bias ({0} : Finset X) l = 1 := by simp [bias,sign]
  rw [z]
  split_ifs <;> simp_all

end Row

end Audit43.Binary.Eight.FourSpace
end

noncomputable section
namespace Audit43.Binary.Eight.Coverage.PriceList
open Module Expansion Costing Twenty Nineteen Eighteen TwentyOne TwentyTwo TwentyThree Square Fixed
open scoped Classical
open Geo RowEnd FourSpace

-- PriceListRows
/-! An input row gives the weight and a choice of generators. Repetition is allowed. -/
section
structure Big where
  w : ℕ
  q : FourSpace.Row Ten

structure Small where
  w : ℕ
  x : Ten
  y : Ten

def Big.valid (t : Big) (r : Ten → ℕ) : Prop :=
  t.q.Independent ∧ ∀ x ∈ t.q.points, x ≠ 0 → r x = 2 ∨ r x = 3

def Small.valid (p : Small) (r : Ten → ℕ) : Prop :=
  p.x ≠ 0 ∧ p.y ≠ 0 ∧ p.x ≠ p.y ∧ r p.x = 1 ∧ r p.y = 1 ∧ r (p.x+p.y) = 1

def Big.hit (x : Ten) (t : Big) : ℕ := if x ∈ t.q.points then t.w else 0

def Big.loss (r : Ten → ℕ) (t : Big) : ℕ :=
  t.w * (t.q.points.filter fun x => r x = 2).card

def Big.miss (l : Geo.D Ten) (t : Big) : ℕ :=
  if l t.q.a = 0 ∧ l t.q.b = 0 ∧ l t.q.c = 0 ∧ l t.q.d = 0 then t.w else 0

def Small.miss (l : Geo.D Ten) (p : Small) : ℕ :=
  if l p.x = 0 ∧ l p.y = 0 then p.w else 0

def Big.key (t : Big) : Finset Ten := t.q.points

def Small.key (p : Small) : Finset Ten := {p.x,p.y,p.x+p.y}
end

-- PriceListAggregate
/-! Add all weights having the same key. Linear totals count every occurrence. -/
section
variable {T : Type}

def keys (xs : List T) (key : T → Finset Ten) : Finset (Finset Ten) :=
  (xs.map key).toFinset

def chargeAt (xs : List T) (key : T → Finset Ten) (w : T → ℕ) (k : Finset Ten) : ℤ :=
  ((xs.map fun t => if k = key t then w t else 0).sum : ℕ)

theorem from_keys {xs : List T} {key : T → Finset Ten} {k : Finset Ten}
    (h : k ∈ keys xs key) : ∃ t ∈ xs, key t = k :=
  List.mem_map.mp (List.mem_toFinset.mp h)

theorem charge_pos (xs : List T) (key : T → Finset Ten) (w : T → ℕ) (k : Finset Ten) :
    0 ≤ chargeAt xs key w k := Int.natCast_nonneg _

theorem aggregate_in (S : Finset (Finset Ten)) (xs : List T) (key : T → Finset Ten)
    (w : T → ℕ) (f : Finset Ten → ℤ) (g : T → ℕ) (m : ℤ)
    (sub : ∀ t ∈ xs, key t ∈ S)
    (h : ∀ t ∈ xs, (w t : ℤ) * f (key t) = m * g t) :
    (∑ k ∈ S, chargeAt xs key w k * f k) = m * ((xs.map g).sum : ℤ) := by
  induction xs with
  | nil => simp [chargeAt]
  | cons t xs ih =>
    have eq (k) : chargeAt (t :: xs) key w k =
        (if k = key t then (w t : ℤ) else 0) + chargeAt xs key w k := by
      simp [chargeAt,apply_ite]
    simp only [eq,add_mul,ite_mul,zero_mul,Finset.sum_add_distrib,
      Finset.sum_ite_eq',ite_eq_left (sub t List.mem_cons_self)]
    rw [ih (fun x p => sub _ (List.mem_cons_of_mem _ p))
      (fun x p => h _ (List.mem_cons_of_mem _ p)),h _ List.mem_cons_self]
    simp [mul_add]

theorem aggregate (xs : List T) (key : T → Finset Ten)
    (w : T → ℕ) (f : Finset Ten → ℤ) (g : T → ℕ) (m : ℤ)
    (h : ∀ t ∈ xs, (w t : ℤ) * f (key t) = m * g t) :
    (∑ k ∈ keys xs key, chargeAt xs key w k * f k) = m * ((xs.map g).sum : ℤ) :=
  aggregate_in _ xs key w f g m
    (fun t p => List.mem_toFinset.mpr (List.mem_map.mpr ⟨t,p,rfl⟩)) h
end

-- PriceListMiss
/-! Each generator test contributes sixteen times the weight of its row. -/
section
variable {r : Ten → ℕ} {p : Small} {t : Big}

theorem Small.triple (h : p.valid r) : RankTriple r p.key :=
  ⟨p.x,p.y,by ext x; simp [Small.key],h.2.2.2⟩

def liftPlane {X : Type} [Zero X] (P : Finset X) := insert (0:X) P

theorem Small.transform (h : p.valid r) (l : Geo.D Ten) :
    bias (liftPlane p.key) l = if l p.x = 0 ∧ l p.y = 0 then 4 else 0 := by
  have s : Closed ({0} : Finset Ten) := by simp [Closed]
  have n : p.x ∉ ({0} : Finset Ten) := by simpa using h.1
  have q : p.y ∉ enlarge {0} p.x := by simp [enlarge,h.2.1,Ne.symm h.2.2.1]
  have e : liftPlane p.key = enlarge (enlarge {0} p.x) p.y := by
    ext x
    simp [Small.key,liftPlane,enlarge,Finset.image_insert]
    tauto
  have z : bias ({0} : Finset Ten) l = 1 := by simp [bias,sign]
  rw [e,enlarge_bias (enlarge_closed s _) q,enlarge_bias s n,z]
  split_ifs <;> simp_all

theorem big_miss (h : t.valid r) (l : Geo.D Ten) :
    (t.w : ℤ) * bias t.key l = 16 * Big.miss l t := by
  rw [Big.key,t.q.transform h.1,Big.miss]
  split <;> simp [mul_comm]

theorem small_miss (h : p.valid r) (l : Geo.D Ten) :
    (p.w : ℤ) * (4 * bias (liftPlane p.key) l) = 16 * Small.miss l p := by
  rw [Small.transform h,Small.miss]
  split <;> simp [mul_comm]
end

-- PriceListTotals
/-! Recover the load, cost and character sum of the list before keys were grouped. -/
section
variable (A : List Big) (B : List Small) {r : Ten → ℕ}

theorem load_list (x : Ten) :
    FourSpace.load (keys A Big.key) (chargeAt A Big.key Big.w) x =
      ((A.map (Big.hit x)).sum : ℤ) := by
  have h := aggregate A Big.key Big.w (fun k => if x ∈ k then 1 else 0) (Big.hit x) 1
    (by intro t _; by_cases e : x ∈ t.q.points <;> simp [Big.hit,Big.key,e])
  simp only [mul_ite,mul_one,mul_zero,one_mul] at h
  rw [← h,FourSpace.load]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  by_cases v : x ∈ k <;> simp [v]

theorem cost_list (r : Ten → ℕ) :
    FourSpace.cost r (keys A Big.key) (chargeAt A Big.key Big.w) =
      ((A.map (Big.loss r)).sum : ℤ) := by
  have h := aggregate A Big.key Big.w
    (fun k => (k.filter fun x => r x = 2).card) (Big.loss r) 1
    (by intro t _; simp [Big.loss,Big.key])
  rw [one_mul] at h
  exact h

theorem plane_list :
    (∑ k ∈ keys B Small.key, chargeAt B Small.key Small.w k) =
      ((B.map Small.w).sum : ℤ) := by
  have h := aggregate B Small.key Small.w (fun _ => 1) Small.w 1 (by simp)
  simpa only [mul_one,one_mul] using h

theorem walsh_list (ha : ∀ t ∈ A, t.valid r) (hb : ∀ p ∈ B, p.valid r) (l : Geo.D Ten) :
    walsh (joint (keys A Big.key) (keys B Small.key)
      (chargeAt A Big.key Big.w) (chargeAt B Small.key Small.w)) l =
      16 * ((A.map (Big.miss l)).sum : ℤ) + 16 * ((B.map (Small.miss l)).sum : ℤ) := by
  rw [walsh,joint_sum,load_sum]
  congr 1
  · exact aggregate A Big.key Big.w (fun k => bias k l) (Big.miss l) 16
      (fun t m => big_miss (ha t m) l)
  rw [← aggregate B Small.key Small.w (fun k => 4 * bias (liftPlane k) l) (Small.miss l) 16
      (fun t m => small_miss (hb t m) l)]
  exact Finset.sum_congr rfl fun k _ => by rw [mul_comm 4,mul_assoc]; rfl
end

-- PriceList
/-! A certificate from two weighted lists. The column bound in the input is divided by sixteen. -/
section
theorem price_list {r : Ten → ℕ} (A : List Big) (B : List Small) (C L : ℕ)
    (ha : ∀ t ∈ A, t.valid r) (hb : ∀ p ∈ B, p.valid r)
    (cap : ∀ x, r x = 3 → (A.map (Big.hit x)).sum ≤ C)
    (floor : ∀ l, L ≤ (A.map (Big.miss l)).sum + (B.map (Small.miss l)).sum)
    (gap : 11*C + (A.map (Big.loss r)).sum + 11*(B.map Small.w).sum < 34*L) :
    Nonempty (FourSpace.Certificate r) := by
  refine ⟨{
    A := keys A Big.key
    B := keys B Small.key
    q := chargeAt A Big.key Big.w
    z := chargeAt B Small.key Small.w
    C := C
    L := 16 * (L : ℤ)
    size := ?_
    zero := ?_
    closed := ?_
    ranks := ?_
    planes := ?_
    nonneg := fun k _ => charge_pos _ _ _ k
    plane_nonneg := fun k _ => charge_pos _ _ _ k
    cap := Int.natCast_nonneg _
    bounded := ?_
    columns := ?_
    gap := ?_
  }⟩
  · intro k m
    obtain ⟨t,p,rfl⟩ := from_keys m
    exact t.q.size (ha t p).1
  · intro k m
    obtain ⟨t,_,rfl⟩ := from_keys m
    exact t.q.origin
  · intro k m
    obtain ⟨t,_,rfl⟩ := from_keys m
    exact t.q.closed
  · intro k m
    obtain ⟨t,p,rfl⟩ := from_keys m
    exact (ha t p).2
  · intro k m
    obtain ⟨t,p,rfl⟩ := from_keys m
    exact Small.triple (hb t p)
  · intro x e
    rw [load_list]
    exact Int.ofNat_le.mpr (cap x e)
  · intro l
    rw [walsh_list A B ha hb]
    have := floor l
    omega
  rw [cost_list,plane_list]
  omega
end

end Audit43.Binary.Eight.Coverage.PriceList
end

-- TenMask
/-! Testing one equation on every ten-bit point, at arbitrary spacing. -/
noncomputable section
namespace Audit43.Binary.Eight.Coverage
open Module Expansion Costing Twenty Nineteen Eighteen TwentyOne TwentyTwo TwentyThree Square Fixed
open scoped Classical
open Geo RowEnd

def maskPart (w m : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => maskPart w m i ^^^ (if m.testBit i then stripeVar w 10 i else 0)

def tenMask (w m : ℕ) := maskPart w m 10

theorem mask_part {w k : ℕ} (hw : 0 < w) (hk : k < 1024) (m d : ℕ) (hd : d ≤ 10) :
    digit (w*k) (maskPart w m d) = ∑ i : Fin d, digit i.val m * digit i.val k := by
  induction d with
  | zero => simp [maskPart,digit_zero]
  | succ i ih =>
    rw [maskPart,digit_xor,ih (by omega),select_digit,Fin.sum_univ_castSucc]
    have eq : digit (w*k) (stripeVar w 10 i) = digit i k := by
      unfold digit
      rw [stripe_var_at w 10 i k hw hd hk]
    rw [eq]; rfl

theorem ten_mask {w k : ℕ} (hw : 0 < w) (hk : k < 1024) (m : ℕ) :
    digit (w*k) (tenMask w m) = frequency (unpack m) (unpack k) := by
  rw [frequency_eval,tenMask,mask_part hw hk _ _ le_rfl]; rfl

theorem ten_value {w : ℕ} (hw : 0 < w) (x : Ten) (m : ℕ) :
    digit (w*key x) (tenMask w m) = frequency (unpack m) x := by
  rw [ten_mask hw (key_lt _),unpack_key]

theorem mask_off {w k j : ℕ} (hj : 0 < j) (h : j < w) (m d : ℕ) :
    (maskPart w m d).testBit (w*k+j) = false := by
  induction d with
  | zero => simp [maskPart]
  | succ i ih =>
    rw [maskPart,Nat.testBit_xor,ih]
    have z : (stripeVar w 10 i).testBit (w*k+j) = false :=
      Bool.eq_false_iff.mpr fun a => hj.ne' ((stripeBuild_bit w 10 i k j h).mp a).2.1
    split <;> simp [z]

end Audit43.Binary.Eight.Coverage
end

-- PackedBigDefs
/-! Read one weighted row as five integers. -/
noncomputable section
namespace Audit43.Binary.Eight.Coverage.PriceList
open FourSpace
open scoped Classical

structure BlockRow where
  w : ℕ
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ

def BlockRow.big (t : BlockRow) : Big :=
  ⟨t.w,⟨unpack t.a,unpack t.b,unpack t.c,unpack t.d⟩⟩

def grow (l : List ℕ) (y : ℕ) := l ++ l.map (fun x => x ^^^ y)

def BlockRow.points (t : BlockRow) :=
  grow (grow (grow (grow [0] t.a) t.b) t.c) t.d

/-- Dividing by two tests for ranks two and three with one lookup. -/
def BlockRow.ok (t : BlockRow) (r : ℕ → ℕ) : Bool :=
  decide (t.a < 1024) && decide (t.b < 1024) &&
    decide (t.c < 1024) && decide (t.d < 1024) &&
    t.points.tail.all (fun x => x != 0 && (r x / 2 == 1))

def BlockRow.cost (t : BlockRow) (r : ℕ → ℕ) :=
  t.w * (t.points.filter fun x => r x == 2).length

end Audit43.Binary.Eight.Coverage.PriceList
end

-- PackedMissDefs
/-! The packed masks select frequencies annihilating all the listed generators. -/
noncomputable section
namespace Audit43.Binary.Eight.Coverage.PriceList
open Module Expansion Costing Twenty Nineteen Eighteen TwentyOne TwentyTwo TwentyThree Square Fixed
open scoped Classical
open Geo RowEnd

structure PlaneRow where
  w : ℕ
  x : ℕ
  y : ℕ

def PlaneRow.small (p : PlaneRow) : Small := ⟨p.w,unpack p.x,unpack p.y⟩

def PlaneRow.misses (p : PlaneRow) : ℕ :=
  p.w * (stripe 40 10 ^^^ (tenMask 40 p.x ||| tenMask 40 p.y))

def BlockRow.misses (t : BlockRow) : ℕ :=
  t.w * (stripe 40 10 ^^^ (tenMask 40 t.a ||| tenMask 40 t.b |||
    tenMask 40 t.c ||| tenMask 40 t.d))

def PlaneRow.ok (p : PlaneRow) (r : ℕ → ℕ) : Bool :=
  decide (0 < p.x) && decide (p.x < 1024) && decide (0 < p.y) && decide (p.y < 1024) &&
    p.x != p.y && (r p.x == 1) && (r p.y == 1) && (r (p.x ^^^ p.y) == 1)

theorem plane_valid (p : PlaneRow) (r : ℕ → ℕ) (h : p.ok r = true) :
    p.small.valid (fun x => r (key x)) := by
  simp only [PlaneRow.ok,Bool.and_eq_true,decide_eq_true_eq,bne_iff_ne,beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hx,bx⟩,hy⟩,by'⟩,ne⟩,x⟩,y⟩,z⟩ := h
  simp only [PlaneRow.small,Small.valid,key_add,key_unpack bx,key_unpack by']
  exact ⟨fun e => hx.ne' (unpack_inj bx (by decide : 0 < 1024) (e.trans unpack_zero.symm)),
    fun e => hy.ne' (unpack_inj by' (by decide : 0 < 1024) (e.trans unpack_zero.symm)),
    fun e => ne (unpack_inj bx by' e),x,y,z⟩

end Audit43.Binary.Eight.Coverage.PriceList
end

-- PricedPlanes
/-! The three nonzero members of a plane contribute four misses less the weight. -/
noncomputable section
namespace Audit43.Binary.Eight.Coverage.PriceList
open FourSpace Square Fixed
open scoped Classical

def tripleSet (B : List PlaneRow) := keys (B.map PlaneRow.small) Small.key

def triplePay (B : List PlaneRow) := chargeAt (B.map PlaneRow.small) Small.key Small.w

theorem triple_total (B : List PlaneRow) :
    (∑ P ∈ tripleSet B, triplePay B P) = ((B.map PlaneRow.w).sum : ℕ) := by
  rw [tripleSet,triplePay,plane_list,List.map_map]
  rfl

theorem triple_nonneg (B : List PlaneRow) (P : Finset Ten) : 0 ≤ triplePay B P :=
  charge_pos _ _ _ P

theorem triple_valid (B : List PlaneRow) (r : ℕ → ℕ) (hb : ∀ p ∈ B, p.ok r = true)
    (P : Finset Ten) (m : P ∈ tripleSet B) : RankTriple (fun x => r (key x)) P := by
  obtain ⟨t,u,rfl⟩ := from_keys m
  obtain ⟨p,v,rfl⟩ := List.mem_map.mp u
  exact Small.triple (plane_valid _ _ (hb p v))

theorem small_bias_plus {p : Small} {r : Ten → ℕ} (hp : p.valid r) (l : Geo.D Ten) :
    (p.w : ℤ) * (bias p.key l + 1) = 4 * Small.miss l p := by
  have nz := (Square.add_zero_iff p.x p.y).not.mpr hp.2.2.1
  have z : 0 ∉ p.key := by
    simp [Small.key,Ne.symm hp.1,Ne.symm hp.2.1,Ne.symm nz]
  have e : bias p.key l + 1 = bias (liftPlane p.key) l := by
    have eq : liftPlane p.key = insert (0 : Ten) p.key := by ext x; simp [liftPlane]
    rw [eq,bias,bias,Finset.sum_insert z,map_zero,add_comm]
    rfl
  rw [e,Small.transform hp,Small.miss]
  split <;> simp [mul_comm]

theorem triple_bias (B : List PlaneRow) (r : ℕ → ℕ) (hb : ∀ p ∈ B, p.ok r = true)
    (l : Geo.D Ten) :
    (∑ P ∈ tripleSet B, triplePay B P * bias P l) + ((B.map PlaneRow.w).sum : ℕ) =
      4 * (((B.map PlaneRow.small).map (Small.miss l)).sum : ℕ) := by
  rw [← triple_total,← Finset.sum_add_distrib]
  have e := aggregate (B.map PlaneRow.small) Small.key Small.w
    (fun P => bias P l + 1) (Small.miss l) 4 (by
      intro p m
      obtain ⟨u,v,rfl⟩ := List.mem_map.mp m
      exact small_bias_plus (plane_valid _ _ (hb u v)) l)
  simp only [mul_add,mul_one] at e
  exact e

theorem combined_list (h : Ten → ℤ) (B : List PlaneRow) (r : ℕ → ℕ)
    (hb : ∀ p ∈ B, p.ok r = true) (l : Geo.D Ten) :
    walsh (totalWeight h (tripleSet B) (triplePay B)) l =
      walsh h l + 4 * (((B.map PlaneRow.small).map (Small.miss l)).sum : ℕ) -
        ((B.map PlaneRow.w).sum : ℕ) := by
  change (∑ x, (h x + FourSpace.load (tripleSet B) (triplePay B) x) * sign (l x)) = _
  simp only [add_mul,Finset.sum_add_distrib]
  rw [load_sum,← triple_bias B r hb l]
  simp only [walsh,bias,← add_assoc,add_sub_cancel_right]

end Audit43.Binary.Eight.Coverage.PriceList
end

-- PackedMiss
/-! Each lane gives the weight once precisely at the annihilating frequencies. -/
noncomputable section
namespace Audit43.Binary.Eight.Coverage.PriceList
open Module Expansion Costing Twenty Nineteen Eighteen TwentyOne TwentyTwo TwentyThree Square Fixed
open scoped Classical
open Geo RowEnd

theorem miss_lane (v : ℕ)
    (off : ∀ k < 1024, ∀ i, 0 < i → i < 40 → v.testBit (40*k+i) = false)
    (k : ℕ) (hk : k < 1024) :
    lane 40 k (stripe 40 10 ^^^ v) = if digit (40*k) v = 0 then 1 else 0 := by
  have z (i : ℕ) (hi : 0 < i) (t : i < 40) :
      (stripe 40 10 ^^^ v).testBit (40*k+i) = false := by
    rw [Nat.testBit_xor,stripe_other 40 10 k i hi t hk,off k hk i hi t]
    rfl
  rw [lane_bits _ _ _ z (by decide),Nat.testBit_xor,stripe_at 40 10 k (by decide) hk]
  unfold digit
  cases v.testBit (40*k) <;> decide

theorem weighted_miss (v w : ℕ) (b : w < 2^40)
    (off : ∀ k < 1024, ∀ i, 0 < i → i < 40 → v.testBit (40*k+i) = false)
    (k : ℕ) (hk : k < 1024) :
    lane 40 k (w * (stripe 40 10 ^^^ v)) = if digit (40*k) v = 0 then w else 0 := by
  have small (j : ℕ) (hj : j < 1024) :
      w * lane 40 j (stripe 40 10 ^^^ v) < 2^40 := by
    rw [miss_lane v off j hj]
    split
    · simpa only [mul_one] using b
    simp
  rw [lane_mul small k hk,miss_lane v off k hk]
  split <;> simp

theorem plane_miss (p : PlaneRow) (b : p.w < 2^40) (k : ℕ) (hk : k < 1024) :
    lane 40 k p.misses = Small.miss (frequency (unpack k)) p.small := by
  have off (j : ℕ) (_ : j < 1024) (i : ℕ) (hi : 0 < i) (ht : i < 40) :
      (tenMask 40 p.x ||| tenMask 40 p.y).testBit (40*j+i) = false := by
    simp only [Nat.testBit_or,tenMask,mask_off hi ht]
    rfl
  rw [PlaneRow.misses,weighted_miss _ _ b off k hk]
  simp only [digit_or,ten_mask (by decide : 0 < 40) hk,Small.miss,PlaneRow.small,
    frequency_symm (unpack p.x),frequency_symm (unpack p.y)]
  exact ite_congr rfl (fun _ => rfl) (fun _ => rfl)

theorem block_miss (t : BlockRow) (b : t.w < 2^40) (k : ℕ) (hk : k < 1024) :
    lane 40 k t.misses = Big.miss (frequency (unpack k)) t.big := by
  have off (j : ℕ) (_ : j < 1024) (i : ℕ) (hi : 0 < i) (ht : i < 40) :
      (tenMask 40 t.a ||| tenMask 40 t.b ||| tenMask 40 t.c ||| tenMask 40 t.d).testBit
        (40*j+i) = false := by
    simp only [Nat.testBit_or,tenMask,mask_off hi ht]
    rfl
  rw [BlockRow.misses,weighted_miss _ _ b off k hk]
  simp only [digit_or,ten_mask (by decide : 0 < 40) hk,Big.miss,BlockRow.big,and_assoc,
    frequency_symm (unpack t.a),frequency_symm (unpack t.b),
    frequency_symm (unpack t.c),frequency_symm (unpack t.d)]
  exact ite_congr rfl (fun _ => rfl) (fun _ => rfl)

end Audit43.Binary.Eight.Coverage.PriceList
end

-- PackSumTests
/-! Lower bounds on all 1024 lanes and upper bounds on selected lanes. -/
noncomputable section
namespace Audit43.Binary.Eight.Coverage
open Module Expansion Costing Twenty Nineteen Eighteen TwentyOne TwentyTwo TwentyThree Square Fixed
open scoped Classical
open Geo RowEnd

def floorTest (v L : ℕ) : Bool :=
  ((v + (2^39-L)*stripe 40 10) &&& (stripe 40 10 <<< 39)) == (stripe 40 10 <<< 39)

def capTest (v C mask : ℕ) : Bool :=
  ((v + (2^39-1-C)*stripe 40 10) &&& (mask <<< 39)) == 0

theorem floor_ok {v L : ℕ} (t : floorTest v L = true)
    (hv : ∀ k < 1024, lane 40 k v < 2^39) (hl : L ≤ 2^39) :
    ∀ k < 1024, L ≤ lane 40 k v := by
  intro k hk
  rw [floorTest,beq_iff_eq] at t
  have bit := congrArg (fun z : ℕ => z.testBit (40*k+39)) t
  rw [Nat.testBit_and,guard_shift,stripe_at 40 10 k (by decide) hk,Bool.and_true,
    guard_bit,guard_value hv (by omega) k hk] at bit
  omega

theorem cap_ok {v C mask : ℕ} (t : capTest v C mask = true)
    (hv : ∀ k < 1024, lane 40 k v < 2^39) (hc : C < 2^39) :
    ∀ k < 1024, mask.testBit (40*k) = true → lane 40 k v ≤ C := by
  intro k hk m
  rw [capTest,beq_iff_eq] at t
  have bit := congrArg (fun z : ℕ => z.testBit (40*k+39)) t
  rw [Nat.testBit_and,guard_shift,m,Bool.and_true,Nat.zero_testBit,
    Bool.eq_false_iff,ne_eq,guard_bit,guard_value hv (by omega) k hk] at bit
  omega

end Audit43.Binary.Eight.Coverage
end

-- PackedMissSum
/-! Adding the two packed lists proves a common lower bound at all frequencies. -/
noncomputable section
namespace Audit43.Binary.Eight.Coverage.PriceList
open Module Expansion Costing Twenty Nineteen Eighteen TwentyOne TwentyTwo TwentyThree Square Fixed
open scoped Classical
open Geo RowEnd

theorem misses_at {X Y : Type} (A : List X) (w v : X → ℕ) (read : X → Y)
    (f : Geo.D Ten → Y → ℕ)
    (correct : ∀ t : X, w t < 2^40 → ∀ k < 1024,
      lane 40 k (v t) = f (frequency (unpack k)) (read t))
    (small : ∀ (t : X) (l : Geo.D Ten), f l (read t) ≤ w t)
    (wt : (A.map w).sum < 2^40) :
    ∀ k < 1024, lane 40 k (A.map v).sum =
      ((A.map read).map (f (frequency (unpack k)))).sum ∧
      lane 40 k (A.map v).sum ≤ (A.map w).sum := by
  have each (t : X) (m : t ∈ A) :=
    correct t (lt_of_le_of_lt (List.le_sum_of_mem (List.mem_map.mpr ⟨t,m,rfl⟩)) wt)
  have bound (t : X) (m : t ∈ A) (k : ℕ) (hk : k < 1024) :
      lane 40 k (v t) ≤ w t := (each t m k hk).le.trans (small _ _)
  intro k hk
  refine ⟨?_,lane_sum_le A v w bound wt k hk⟩
  rw [lane_sum A v w bound wt k hk,List.map_map]
  exact congrArg List.sum (List.map_congr_left (fun t h => each _ h k hk))

theorem all_misses (A : List BlockRow) (B : List PlaneRow) (L : ℕ)
    (ht : (A.map BlockRow.w).sum + (B.map PlaneRow.w).sum < 2^39) (hl : L ≤ 2^39)
    (hb : floorTest ((A.map BlockRow.misses).sum + (B.map PlaneRow.misses).sum) L = true)
    (l : Geo.D Ten) :
    L ≤ ((A.map BlockRow.big).map (Big.miss l)).sum +
      ((B.map PlaneRow.small).map (Small.miss l)).sum := by
  have a := misses_at A BlockRow.w BlockRow.misses BlockRow.big Big.miss block_miss
    (by intro t f; rw [Big.miss]; split; exact le_rfl; exact Nat.zero_le _) (by omega)
  have b := misses_at B PlaneRow.w PlaneRow.misses PlaneRow.small Small.miss plane_miss
    (by intro t f; rw [Small.miss]; split; exact le_rfl; exact Nat.zero_le _) (by omega)
  have small (k : ℕ) (hk : k < 1024) :
      lane 40 k (A.map BlockRow.misses).sum + lane 40 k (B.map PlaneRow.misses).sum < 2^39 :=
    lt_of_le_of_lt (Nat.add_le_add (a k hk).2 (b k hk).2) ht
  have e := lane_add (fun k hk => lt_trans (small k hk) (by decide : 2^39 < (2:ℕ)^40))
  have v := floor_ok hb (fun k hk => (e k hk).trans_lt (small k hk)) hl
  obtain ⟨x,rfl⟩ := frequency_all l
  have t := v (key x) (key_lt x)
  rwa [e _ (key_lt x),(a _ (key_lt x)).1,(b _ (key_lt x)).1,unpack_key] at t

end Audit43.Binary.Eight.Coverage.PriceList
end

-- QuoteData
/-! The point and plane prices used in the seven spectral tests. -/
noncomputable section
namespace Audit43.Binary.Eight.Coverage.Search
open Module Expansion Costing Twenty Nineteen Eighteen TwentyOne TwentyTwo TwentyThree Square Fixed
open scoped Classical
open Geo RowEnd PriceList SixCosets

structure Quote where
  h : ℕ
  B : List PlaneRow
  C : ℕ
  J : ℤ
  K : ℤ
  D : ℤ

def Quote.Z (s : Quote) := (s.B.map PlaneRow.w).sum

def Quote.tests (s : Quote) (r : ℕ → ℕ) : Bool :=
  let v := rawWalsh s.h
  let p := (s.B.map PlaneRow.misses).sum
  decide (s.Z < 2^40) && s.B.all (fun t => t.ok r) &&
    decide (3 * coefficient v 0 - 13 * (s.Z : ℤ) - 8 * (11 * (s.C : ℤ)) + 35 * s.J = s.D) &&
    (List.range 1024).all fun i =>
      let a := lane 20 i s.h
      let y := coefficient v i
      (a == 0 || r i == 3) && decide (a ≤ s.C) && decide (s.K ≤ y) &&
        decide (s.J ≤ y + 4 * (lane 40 i p : ℤ) - (s.Z : ℤ))

structure Good (s : Quote) (r : ℕ → ℕ) : Prop where
  small : s.Z < 2^40
  planes : ∀ p ∈ s.B, p.ok r = true
  gap : 3 * (∑ x, values s.h x) - 13 * (s.Z : ℤ) - 8 * (11 * (s.C : ℤ)) + 35 * s.J = s.D
  check : ∀ i < 1024,
    ((lane 20 i s.h = 0 ∨ r i = 3) ∧ lane 20 i s.h ≤ s.C) ∧
    s.K ≤ coefficient (rawWalsh s.h) i ∧
    s.J ≤ coefficient (rawWalsh s.h) i +
      4 * (lane 40 i (s.B.map PlaneRow.misses).sum : ℤ) - (s.Z : ℤ)

theorem quote_good {s : Quote} {r : ℕ → ℕ} (h : s.tests r = true) : Good s r := by
  simp only [Quote.tests,Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true,beq_iff_eq,
    List.all_eq_true,List.mem_range,raw_total] at h
  obtain ⟨⟨⟨a,b⟩,c⟩,t⟩ := h
  exact ⟨a,b,c,fun i m => and_assoc.mp (t i m)⟩

variable {s : Quote} {r : ℕ → ℕ}

theorem Good.limits (e : Good s r) (l : Geo.D Ten) :
    s.K ≤ walsh (values s.h) l ∧
    s.J ≤ walsh (totalWeight (values s.h) (tripleSet s.B) (triplePay s.B)) l := by
  obtain ⟨x,rfl⟩ := frequency_all l
  have u := (e.check (key x) (key_lt x)).2
  have b := misses_at s.B PlaneRow.w PlaneRow.misses PlaneRow.small Small.miss
    plane_miss (fun p f => by unfold Small.miss; split <;> simp [PlaneRow.small]) e.small
  rw [raw_walsh _ _ (key_lt x),(b _ (key_lt x)).1,unpack_key] at u
  rw [combined_list _ _ _ e.planes]
  exact u

end Audit43.Binary.Eight.Coverage.Search
end

noncomputable section
namespace Audit43.Binary.Eight.Coverage.LocalCorr
open Module Expansion Costing Twenty Nineteen Eighteen TwentyOne TwentyTwo TwentyThree Square Fixed
open scoped Classical
open SixCosets

-- LocalCorrAverage
/-! Cauchy on a family of translates. Repetition is allowed. -/
section
variable {X : Type} [AddCommGroup X] [Module F X] [Fintype X]
    {J : Type} [Fintype J]

theorem translate_square (f : X → ℤ) (u : J → X) :
    ((Fintype.card J : ℤ) * ∑ x, f x)^2 ≤
      (Fintype.card X : ℤ) * ∑ i, ∑ j, ∑ x, f x * f (x + (u i + u j)) := by
  let s (x) := ∑ i, f (x + u i)
  have total : (∑ x, s x) = (Fintype.card J : ℤ) * ∑ x, f x := by
    unfold s
    rw [Finset.sum_comm]
    have e (i) : ∑ x, f (x + u i) = ∑ x, f x := Equiv.sum_comp (Equiv.addRight (u i)) f
    simp only [e,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  have c : (∑ x, s x)^2 ≤ (Fintype.card X : ℤ) * ∑ x, (s x)^2 := by
    simpa using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : X => (1:ℤ)) s
  rw [total] at c
  apply c.trans_eq
  congr 1
  unfold s
  simp only [pow_two,Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  have e := Equiv.sum_comp (Equiv.addRight (u i)) (fun x => f x * f (x + (u i + u j)))
  change (∑ x, f (x + u i) * f (x + u i + (u i + u j))) = _ at e
  have r (x : X) : x + u i + (u i + u j) = x + u j := by
    rw [add_assoc,← add_assoc (u i) (u i),twice,zero_add]
  simp only [r] at e
  exact e
end

-- LocalCorrBound
/-! Only differences of the chosen shifts require row estimates. -/
section
variable {X : Type} [AddCommGroup X] [Module F X] [Fintype X]
    {J : Type} [Fintype J]

omit [Fintype J] in
theorem row_formula (g : X → ℤ) {q : X → F} (a : Quadratic q) (v : X) :
    (∑ x, (g x * sign (q x)) * (g (x+v) * sign (q (x+v)))) =
      sign (q v) * row g v (a.diff v) := by
  unfold row walsh
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [a.shift,sign_add]
  rw [mul_mul_mul_comm,← mul_assoc (sign (q x)),sign_sq,one_mul]
  ac_rfl

theorem differences (g : X → ℤ) {q : X → F} (a : Quadratic q)
    (u : J → X) (U : J → J → ℤ)
    (bound : ∀ i j l, |row g (u i + u j) l| ≤ U i j) :
    ((Fintype.card J : ℤ) * corr g q)^2 ≤
      (Fintype.card X : ℤ) * ∑ i, ∑ j, U i j := by
  refine (translate_square (fun x => g x * sign (q x)) u).trans
    (mul_le_mul_of_nonneg_left ?_ (Int.natCast_nonneg _))
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  rw [row_formula g a]
  have h := abs_le.mp (bound i j (a.diff (u i + u j)))
  rcases binary_scalar (q (u i + u j)) with e|e
  · rw [e,show sign 0 = 1 by decide,one_mul]
    exact h.2
  rw [e,show sign 1 = -1 by decide,neg_one_mul]
  omega

theorem bias_family (h : X → ℤ) {q : X → F} (a : Quadratic q)
    (G : ℤ) (forced : G ≤ -2*corr h q)
    (b : ℤ) (hb : 0 ≤ b) (pos : 0 < G - 256*b)
    (u : J → X) (U : J → J → ℤ)
    (bound : ∀ i j l, |row (fun x => h x-b) (u i + u j) l| ≤ U i j)
    (gap : 4 * (Fintype.card X : ℤ) * (∑ i, ∑ j, U i j) <
      ((Fintype.card J : ℤ) * (G-256*b))^2) :
    walsh (sign ∘ q) 0 < -128 := by
  by_contra! high
  have k := mul_le_mul_of_nonneg_left high hb
  rw [mul_comm b (-128:ℤ)] at k
  have low : G-256*b ≤ -2*corr (fun x => h x-b) q := by rw [shift_corr]; omega
  have d := mul_le_mul_of_nonneg_left low (Int.natCast_nonneg (Fintype.card J))
  have p := mul_nonneg (Int.natCast_nonneg (Fintype.card J)) pos.le
  have est := mul_le_mul d d p (p.trans d)
  rw [← pow_two,← pow_two,mul_left_comm _ (-2:ℤ),mul_pow (-2:ℤ),show (-2:ℤ)^2 = 4 by decide] at est
  have v := differences (fun x => h x-b) a u U bound
  rw [mul_assoc 4] at gap
  exact (not_lt_of_ge (est.trans (mul_le_mul_of_nonneg_left v (by decide : (0:ℤ) ≤ 4)))) gap
end

-- LocalCorrList
/-! Concrete lists of translates. Both repeated inputs and repeated differences are allowed. -/
section
variable {X : Type} [AddCommGroup X] [Module F X] [Fintype X]

theorem get_sum {T : Type} (xs : List T) (f : T → ℤ) :
    (∑ i : Fin xs.length, f (xs.get i)) = (xs.map f).sum := by
  rw [← List.sum_ofFn]
  change (List.ofFn (f ∘ xs.get)).sum = _
  rw [← List.map_ofFn,List.ofFn_get]

theorem bias_list (h : X → ℤ) {q : X → F} (a : Quadratic q)
    (G : ℤ) (forced : G ≤ -2*corr h q)
    (b : ℤ) (hb : 0 ≤ b) (pos : 0 < G - 256*b)
    (H : List X) (U : X → ℤ)
    (bound : ∀ i ∈ H, ∀ j ∈ H, ∀ l, |row (fun x => h x-b) (i+j) l| ≤ U (i+j))
    (gap : 4 * (Fintype.card X : ℤ) * (H.map (fun i => (H.map (fun j => U (i+j))).sum)).sum <
      ((H.length : ℤ) * (G-256*b))^2) :
    walsh (sign ∘ q) 0 < -128 := by
  apply bias_family h a G forced b hb pos H.get (fun i j => U (H.get i + H.get j))
  · exact fun _ _ => bound _ (List.get_mem _ _) _ (List.get_mem _ _)
  have e (i : X) := get_sum H (fun j => U (i+j))
  simp_rw [e]
  rw [get_sum H (fun i => (H.map (fun j => U (i+j))).sum),Fintype.card_fin]
  exact gap

theorem bias_closed (h : X → ℤ) {q : X → F} (a : Quadratic q)
    (G : ℤ) (forced : G ≤ -2*corr h q)
    (b : ℤ) (hb : 0 ≤ b) (pos : 0 < G - 256*b)
    (H : List X) (nd : H.Nodup) (closed : ∀ i ∈ H, ∀ j ∈ H, i+j ∈ H)
    (U : X → ℤ) (bound : ∀ i ∈ H, ∀ l, |row (fun x => h x-b) i l| ≤ U i)
    (gap : 4 * (Fintype.card X : ℤ) * (H.map U).sum <
      (H.length : ℤ) * (G-256*b)^2) :
    walsh (sign ∘ q) 0 < -128 := by
  apply bias_list h a G forced b hb pos H U
  · exact fun i mi j mj => bound _ (closed i mi j mj)
  have e (i) (hi : i ∈ H) : (H.map (fun j => U (i+j))).sum = (H.map U).sum := by
    have t : (H.map (fun j => i+j)).Perm H := by
      apply (List.perm_ext_iff_of_nodup (nd.map (add_right_injective i)) nd).mpr
      intro x
      rw [List.mem_map]
      constructor
      · rintro ⟨j,m,rfl⟩
        exact closed i hi j m
      exact fun m => ⟨i+x,closed i hi x m,by rw [← add_assoc,twice,zero_add]⟩
    simpa only [List.map_map,Function.comp_def] using (t.map U).sum_eq
  rw [List.map_congr_left e,List.map_const',List.sum_replicate,nsmul_eq_mul]
  rw [mul_pow,sq (H.length : ℤ),mul_assoc (H.length : ℤ),
    mul_left_comm (4 * (Fintype.card X : ℤ))]
  have ne : H ≠ [] := by intro z; simp [z] at gap
  have hp := List.length_pos_of_ne_nil ne
  exact mul_lt_mul_of_pos_left gap (by omega : 0 < (H.length : ℤ))
end

-- LocalCorrDataRows
/-! Check a chosen additive set of ten-bit shifts and an upper bound at each shift. -/
section
def closedKeys (S : List ℕ) : Bool :=
  decide S.Nodup && S.all (fun i => S.all (fun j => S.contains (i ^^^ j)))

def subsetOK (T : List (ℕ × ℕ)) (rowCheck : ℕ → ℕ → Bool) : Bool :=
  closedKeys (T.map Prod.fst) &&
    T.all (fun t => decide (t.1 < 1024) && rowCheck t.1 t.2)

/-- A table with distinct keys extends to a total function, used only on its keys. -/
theorem table_bounds (T : List (ℕ × ℕ)) (nd : (T.map Prod.fst).Nodup)
    (small : ∀ t ∈ T, t.1 < 1024) :
    ((T.map Prod.fst).map unpack).Nodup ∧
    ∃ U : Ten → ℤ, ∀ t ∈ T, U (unpack t.1) = (t.2 : ℤ) := by
  induction T with
  | nil => exact ⟨by simp,fun _ => 0,by simp⟩
  | cons t T ih =>
    rw [List.map_cons,List.nodup_cons] at nd
    obtain ⟨a,U,u⟩ := ih nd.2 (fun y m => small y (List.mem_cons_of_mem _ m))
    have disj (s) (m : s ∈ T) : unpack s.1 ≠ unpack t.1 := by
      intro e
      have z := unpack_inj (small s (List.mem_cons_of_mem _ m)) (small t List.mem_cons_self) e
      exact nd.1 (List.mem_map.mpr ⟨s,m,z⟩)
    refine ⟨?_,fun x => if x = unpack t.1 then t.2 else U x,?_⟩
    · rw [List.map_cons,List.map_cons,List.nodup_cons]
      refine ⟨?_,a⟩
      intro e
      obtain ⟨x,m,rfl'⟩ := List.mem_map.mp e
      obtain ⟨y,p,rfl⟩ := List.mem_map.mp m
      exact disj y p rfl'
    intro s m
    rcases List.mem_cons.mp m with rfl|p
    · simp
    simp [disj s p,u s p]

theorem table_closed (S : List ℕ) (a : closedKeys S = true) :
    ∀ i ∈ S.map unpack, ∀ j ∈ S.map unpack, i+j ∈ S.map unpack := by
  simp only [closedKeys,Bool.and_eq_true,List.all_eq_true,List.contains_iff_mem] at a
  intro i m j n
  obtain ⟨x,h,rfl⟩ := List.mem_map.mp m
  obtain ⟨y,p,rfl⟩ := List.mem_map.mp n
  exact List.mem_map.mpr ⟨_,a.2 x h y p,unpack_xor _ _⟩
end

end Audit43.Binary.Eight.Coverage.LocalCorr
end
