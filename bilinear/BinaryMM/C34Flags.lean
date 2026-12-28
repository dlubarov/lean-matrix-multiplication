import BinaryMM.C33BlockCases

/-!
# 34. Flag bounds at eleven positions
-/

set_option autoImplicit false

noncomputable section
namespace Audit43.Binary.Eight.Early.TableProof
open Module Expansion Costing Twenty Nineteen Eighteen TwentyOne TwentyTwo TwentyThree Square Geo Finset
open Fixed
open scoped Classical

-- ElevenSuffix
/-! Lower bounds on the number of positions and ranks used by
a suffix of a flag of relations. -/
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)}
  {u v : V} {H G : Space}  {s p q t : Finset I}

variable {h : H →ₗ[F] (I → F)}

variable {D : Submodule F (I → F)} {i j : I}

namespace Change

variable {e f g : Change h} {d v : I → F} {m : ℕ}

variable {k : ℕ}

def stepCost : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k+1, u => Nat.log2 u + 1 + stepCost k ((u+1)/2)

def stepLen : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k+1, u => u + stepLen k ((u+1)/2)

theorem suffix_length (e : Change h)
    (many : finrank F (e.inside D s) + k ≤ finrank F D)
    (low : LowerStep e D s m) :
    s.card + stepLen k m ≤ Fintype.card I := by
  induction k generalizing e s m with
  | zero => simpa [stepLen] using card_le_univ s
  | succ k ih =>
    obtain ⟨f,fix,d,md,nz,q⟩ := pick (e:=e) (s:=s) (D:=D) (by omega)
    have le := low _ fix _ md nz
    have req := (residual md q).down
      (show (m+1)/2 ≤ (hit s (f.f d)).card.succ / 2 by omega)
    have num := increase md nz q
    rw [fix.inside] at num
    have z := ih f (by omega) req
    rw [card_union_of_disjoint (hit_disjoint _ _)] at z
    rw [stepLen]
    omega

theorem suffix_price (e : Change h)
    (many : finrank F (e.inside D s) + k ≤ finrank F D)
    (low : LowerStep e D s m) (pos : 0 < m) (act : Active h)
    (ort : ∀ z (p : D) y, tri (h z) p.val (b y) = 0) :
    e.spent b s + stepCost k m + finrank F b.range ≤ Fintype.card I := by
  induction k generalizing e s m with
  | zero => simpa [stepCost] using e.spent_room b s
  | succ k ih =>
    obtain ⟨f,fix,d,md,nz,q⟩ := pick (e:=e) (s:=s) (D:=D) (by omega)
    have le := low _ fix _ md nz
    have req := (residual md q).down
      (show (m+1)/2 ≤ (hit s (f.f d)).card.succ / 2 by omega)
    have num := increase md nz q
    rw [fix.inside] at num
    have z := ih f (by omega) req (by omega)
    have p := patch ort f md s
    have upper := patch_log act md q
    dsimp only at upper p
    have log : Nat.log2 m < readRank h (hit s (f.f d)) :=
      (Nat.log2_lt pos.ne').mpr (le.trans_lt upper)
    rw [fix.cost] at p
    rw [stepCost]
    omega
end Change
end

-- ElevenCharges
/-! Exact charges on the eleven remaining positions and their
six-position residual. -/
section
variable {I : Type} [Fintype I] {b : M →ₗ[F] (I → F)}
  {u v : V} {H G : Space}  {s p q t : Finset I}

variable {h : H →ₗ[F] (I → F)}

variable {D : Submodule F (I → F)} {i j : I}

namespace Change

variable {e f g : Change h} {d v : I → F} {m : ℕ}

variable {k : ℕ}

structure Eleven (e : Change h) (s : Finset I) (D : Submodule F (I → F))
    (b : M →ₗ[F] (I → F)) : Prop where
  size : Fintype.card I = 33
  q : s.card = 22
  paid : 9 ≤ e.spent b s
  dim : finrank F D = 6
  inside : finrank F (e.inside D s) = 2
  low : LowerStep e D s 5
  cnt : 16 ≤ finrank F b.range
  act : Active h
  ort : ∀ z (p : D) y, tri (h z) p.val (b y) = 0

namespace Eleven
variable (a : Eleven e s D b)
include a

theorem move (fix : Fix e s f) : Eleven f s D b :=
  ⟨a.size,a.q,by rw [fix.cost]; exact a.paid,a.dim,by rw [fix.inside]; exact a.inside,
    fun _ k => a.low _ (fix.trans k),a.cnt,a.act,a.ort⟩

theorem first : ∃ f : Change h, Eleven f s D b ∧ ∃ d ∈ D, (hit s (f.f d)).card = 5 := by
  obtain ⟨g,fix,d,md,nz,req⟩ := pick (e:=e) (s:=s) (D:=D) (by rw [a.dim,a.inside]; decide)
  refine ⟨g,a.move fix,d,md,le_antisymm ?_ (a.low _ fix _ md nz)⟩
  by_contra! high
  have count : finrank F (g.inside D s) + 4 ≤ finrank F D := by
    rw [fix.inside,a.dim,a.inside]
  have lim := suffix_length g count (req.down (show 6 ≤ _ from high))
  rw [a.size,a.q] at lim
  exact (by decide : ¬ 22 + stepLen 4 6 ≤ 33) lim

theorem five (md : d ∈ D) (x : (hit s (e.f d)).card = 5) :
    Fresh h (hit s (e.f d)) ∧ readRank h (hit s (e.f d)) = 3 := by
  let U := hit s (e.f d)
  have low : LowerStep e D s U.card := x.symm ▸ a.low
  have fresh : Fresh h U := fun _ _ i j => distinct md low i j
  have many : finrank F (e.inside D (s ∪ U)) + 3 ≤ finrank F D := by
    have m := increase md (grows.mp (by rw [x]; decide)) low
    rw [a.inside] at m
    unfold U
    rw [m,a.dim]
  have req := residual md low
  rw [x] at req
  have use := suffix_price e many req (by decide) a.act a.ort
  have p := patch a.ort e md s
  change e.spent b s + readRank h U ≤ e.spent b (s ∪ U) at p
  change e.spent b (s ∪ U) + 5 + _ ≤ _ at use
  have limit := fresh.count a.act
  rw [show U.card = 5 from x] at limit
  have r : 3 ≤ readRank h U := (Nat.log2_lt (by decide : 5 ≠ 0)).mpr limit
  have := a.paid
  have := a.cnt
  have := a.size
  exact ⟨fresh,show readRank h U = 3 by omega⟩

theorem three (md : d ∈ D) (x : (hit s (e.f d)).card = 5)
    (mv : v ∈ D) (y : (hit (s ∪ hit s (e.f d)) (e.f v)).card = 3) :
    Fresh h (hit (s ∪ hit s (e.f d)) (e.f v)) ∧
      readRank h (hit (s ∪ hit s (e.f d)) (e.f v)) = 2 := by
  let U := hit s (e.f d)
  let T := s ∪ U
  let V := hit T (e.f v)
  have dlow : LowerStep e D s (hit s (e.f d)).card := by rw [x]; exact a.low
  have vlow : LowerStep e D T (hit T (e.f v)).card := by
    have l := residual md dlow
    rw [x] at l
    rw [show (hit T (e.f v)).card = 3 from y]
    exact l
  have fresh : Fresh h V := fun _ _ i j => distinct mv vlow i j
  have m := increase md (grows.mp (by rw [x]; decide)) dlow
  rw [a.inside] at m
  have l := increase mv (grows.mp (by rw [show (hit T (e.f v)).card = 3 from y]; decide)) vlow
  have many : finrank F (e.inside D (T ∪ V)) + 2 ≤ finrank F D := by
    change finrank F (e.inside D T) = 2+1 at m
    unfold V
    rw [l,m,a.dim]
  have req := residual mv vlow
  rw [show (hit T (e.f v)).card = 3 from y] at req
  have use := suffix_price e many req (by decide) a.act a.ort
  have p := patch a.ort e md s
  change e.spent b s + readRank h U ≤ e.spent b T at p
  have q := patch a.ort e mv T
  change e.spent b T + readRank h V ≤ e.spent b (T ∪ V) at q
  change e.spent b (T ∪ V) + 3 + _ ≤ _ at use
  have limit := fresh.count a.act
  rw [show V.card = 3 from y] at limit
  have r : 2 ≤ readRank h V := (Nat.log2_lt (by decide : 3 ≠ 0)).mpr limit
  have := a.paid
  have := a.cnt
  have := a.size
  have z : readRank h U = 3 := (a.five md x).2
  exact ⟨fresh,show readRank h V = 2 by omega⟩

end Eleven
end Change
end

-- ElevenShorten
/-! Shortening at any one of the six final positions leaves a
two-dimensional code on five, with a word of weight at most three. -/
section
variable {I : Type} [Fintype I] {b : M →ₗ[F] (I → F)}
  {u v : V} {H G : Space}  {s p q t : Finset I}

variable {h : H →ₗ[F] (I → F)}

variable {D : Submodule F (I → F)} {i j : I}

namespace Change

variable {e f g : Change h} {d v : I → F} {m : ℕ}

variable {k : ℕ}

theorem omit_one (size : Fintype.card I = 33) (len : s.card = 27)
    (dim : finrank F D = 6) (num : finrank F (e.inside D s) = 3)
    (low : LowerStep e D s 3) (out : i ∉ s) :
    ∃ f : Change h, Fix e s f ∧ ∃ d ∈ D, (hit s (f.f d)).card = 3 ∧ i ∉ hit s (f.f d) := by
  let g := (LinearMap.proj i).comp e.f.toLinearMap
  let U := D ⊓ g.ker
  let T := insert i s
  have big : 5 ≤ finrank F U := by
    have := scalar_cut g
    have := (D ⊔ g.ker).finrank_le
    have := Submodule.finrank_sup_add_finrank_inf_eq D g.ker
    unfold U
    omega
  have inc : e.inside U T ≤ e.inside D s := by
    intro v m
    obtain ⟨k,p⟩ := inside_iff.mp m
    refine inside_iff.mpr ⟨k.1,fun j n => ?_⟩
    by_cases eq : j = i
    · rw [eq]
      exact LinearMap.mem_ker.mp k.2
    exact p j (fun m => (mem_insert.mp m).elim eq n)
  have short := (Submodule.finrank_mono inc).trans_eq num
  have room : finrank F (e.inside U T) + 2 ≤ finrank F U := by omega
  have nope : ¬ LowerStep e U T 4 := by
    intro r
    have lim := suffix_length e room r
    rw [size,show T.card = 28 by unfold T; rw [card_insert_of_notMem out,len]] at lim
    exact (by decide : ¬ 28 + stepLen 2 4 ≤ 33) lim
  unfold LowerStep at nope
  push Not at nope
  obtain ⟨f,fix,d,md,nz,small⟩ := nope
  have keep : Fix e s f := fix.smaller (subset_insert _ _)
  have z : f.f d i = 0 := (fix.first d i (mem_insert_self _ _)).trans (LinearMap.mem_ker.mp md.2)
  have eq : hit s (f.f d) = hit T (f.f d) := by
    ext j
    rw [has,has]
    by_cases p : j = i
    · simp [p,z]
    simp [T,p]
  have n : ¬ onSet s (f.f d) := fun t => nz fun k u => t k (fun l => u (mem_insert_of_mem l))
  refine ⟨f,keep,d,md.1,le_antisymm (by rw [eq]; omega) (low f keep d md.1 n),?_⟩
  exact fun m => (has.mp m).2 z

namespace Eleven
variable (a : Eleven e s D b)
include a

theorem skip (md : d ∈ D) (x : (hit s (e.f d)).card = 5)
    (out : i ∉ s ∪ hit s (e.f d)) :
    ∃ f : Change h, Eleven f s D b ∧ f.f d = e.f d ∧
      ∃ v ∈ D, (hit (s ∪ hit s (e.f d)) (f.f v)).card = 3 ∧
        i ∉ hit (s ∪ hit s (e.f d)) (f.f v) := by
  have low : LowerStep e D s (hit s (e.f d)).card := by rw [x]; exact a.low
  have sz : (s ∪ hit s (e.f d)).card = 27 := by
    rw [card_union_of_disjoint (hit_disjoint _ _),a.q,x]
  have n := increase md (grows.mp (by rw [x]; decide)) low
  rw [a.inside] at n
  have l := residual md low
  rw [x] at l
  obtain ⟨f,fix,r⟩ := omit_one a.size sz a.dim n l out
  exact ⟨f,a.move (fix.smaller subset_union_left),fix.all (covered _ _),r⟩

end Eleven
end Change
end

-- ElevenLift
/-! Of the two lifts of the word of weight three, at least one
has weight five. It meets the first support on two positions. -/
section
variable {I : Type} [Fintype I] {b : M →ₗ[F] (I → F)}
  {u v : V} {H G : Space}  {s p q t : Finset I}

variable {h : H →ₗ[F] (I → F)}

variable {D : Submodule F (I → F)} {i j : I}

namespace Change

variable {e f g : Change h} {d v : I → F} {m : ℕ}

variable {k : ℕ}

namespace Eleven
variable (a : Eleven e s D b)
include a

theorem lift (md : d ∈ D) (x : (hit s (e.f d)).card = 5)
    (mv : v ∈ D) (y : (hit (s ∪ hit s (e.f d)) (e.f v)).card = 3) :
    ∃ u ∈ D, (hit s (e.f u)).card = 5 ∧
      hit s (e.f u) \ hit s (e.f d) = hit (s ∪ hit s (e.f d)) (e.f v) := by
  let X := hit s (e.f d)
  let Y := hit s (e.f v)
  let Z := hit s (e.f (v+d))
  let T := hit (s ∪ X) (e.f v)
  have a1 : X.card = 5 := x
  have a2 : T.card = 3 := y
  have p : Y \ X = T := by
    ext i
    simp only [Y,T,mem_sdiff,has,mem_union]
    tauto
  have q : Z \ X = T := by
    ext i
    simp only [Z,T,mem_sdiff,has,mem_union,map_add,Pi.add_apply]
    by_cases n : i ∈ s ∪ X
    · have := mem_union.mp n
      tauto
    rw [covered s (e.f d) i n,add_zero]
    tauto
  have all : Y ∪ Z ⊆ X ∪ T := by
    intro i m
    by_cases u : i ∈ X
    · exact mem_union_left _ u
    apply mem_union_right
    rcases mem_union.mp m with k|k
    · rw [← p]; exact mem_sdiff.mpr ⟨k,u⟩
    rw [← q]; exact mem_sdiff.mpr ⟨k,u⟩
  have both : Y ∩ Z ⊆ T := by
    intro i m
    obtain ⟨u,n⟩ := mem_inter.mp m
    rw [← p]
    refine mem_sdiff.mpr ⟨u,fun w => (has.mp n).2 ?_⟩
    rw [map_add,Pi.add_apply,(binary_scalar _).resolve_left (has.mp u).2,
      (binary_scalar _).resolve_left (has.mp w).2,twice]
  have bound := (card_le_card all).trans (card_union_le X T)
  have sub := card_le_card both
  have := card_union_add_card_inter Y Z
  by_cases h : Y.card ≤ 5
  · have nz : ¬ onSet s (e.f v) := by
      apply grows.mp
      have : T.card ≤ Y.card := card_le_card (p ▸ sdiff_subset)
      change 0 < Y.card
      omega
    exact ⟨v,mv,le_antisymm h (a.low _ (Fix.refl _ _) _ mv nz),p⟩
  have nz : ¬ onSet s (e.f (v+d)) := by
    apply grows.mp
    have : T.card ≤ Z.card := card_le_card (q ▸ sdiff_subset)
    change 0 < Z.card
    omega
  have m := D.add_mem mv md
  exact ⟨v+d,m,le_antisymm (show Z.card ≤ 5 by omega) (a.low _ (Fix.refl _ _) _ m nz),q⟩

end Eleven
end Change
end

-- ElevenSpan
/-! A three-space already holding five positions can contain only
one further label. A full line missing it is disjoint from that span. -/
section
variable {I : Type} [Fintype I] {b : M →ₗ[F] (I → F)}
  {u v : V} {H G : Space}  {s p q t : Finset I}

variable {h : H →ₗ[F] (I → F)}

variable {D : Submodule F (I → F)} {i j : I}

namespace Change

variable {e f g : Change h} {d v : I → F} {m : ℕ}

variable {k : ℕ}

variable {X Y T : Finset I}

theorem extra_label (size : Fintype.card I = 33) (q : s.card = 22)
    (concentration : ∀ W : Finset I, 7 ≤ W.card → 4 ≤ readRank h W)
    (len : X.card = 5) (small : readRank h X = 3) :
    ∃ i ∉ s ∪ X, ∀ j ∉ s ∪ X, j ≠ i → mark h j ∉ marks h X := by
  let W := univ.filter (fun j => mark h j ∈ marks h X)
  have sub : X ⊆ W := fun _ m => mem_filter.mpr ⟨mem_univ _,marked m⟩
  have cap : W.card ≤ 6 := by
    have short : marks h W ≤ marks h X := marks_le.mpr fun _ m => (mem_filter.mp m).2
    have le := Submodule.finrank_mono short
    by_contra! big
    have k := concentration W big
    rw [marks_rank,marks_rank] at le
    unfold readRank at small k
    omega
  have rem : (W \ X).card ≤ 1 := by rw [card_sdiff_of_subset sub]; omega
  by_cases p : ∃ i ∉ s ∪ X, mark h i ∈ marks h X
  · obtain ⟨i,m,t⟩ := p
    have mi : i ∈ W \ X := mem_sdiff.mpr
      ⟨mem_filter.mpr ⟨mem_univ _,t⟩,fun k => m (mem_union_right _ k)⟩
    exact ⟨i,m,fun j mj ne k => ne (card_le_one.mp rem j (mem_sdiff.mpr
      ⟨mem_filter.mpr ⟨mem_univ _,k⟩,fun x => mj (mem_union_right _ x)⟩) i mi)⟩
  have lim := card_union_le s X
  obtain ⟨i,mi⟩ := card_pos.mp (show 0 < (s ∪ X)ᶜ.card by rw [card_compl]; omega)
  exact ⟨i,mem_compl.mp mi,fun j mj _ k => p ⟨j,mj,k⟩⟩

omit [Fintype I] in
theorem disjoint_line (act : Active h) (s5 : Y.card = 5) (s3 : T.card = 3)
    (eq : Y \ X = T)
    (one : Fresh h Y) (two : Fresh h T)
    (ry : readRank h Y = 3) (rt : readRank h T = 2)
    (out : ∀ i ∈ T, mark h i ∉ marks h X) : False := by
  let P := Y ∩ X
  have p : P.card = 2 := by
    have m := card_sdiff_add_card_inter Y X
    rw [eq] at m
    unfold P
    omega
  have f := (one.sub (show P ⊆ Y from inter_subset_left)).count act
  rw [p] at f
  have l : 2 ≤ readRank h P := (Nat.log2_lt (by decide : 2 ≠ 0)).mpr f
  have le : marks h P ≤ marks h X := marks_le.mpr fun _ m => marked (mem_inter.mp m).2
  have bot : marks h P ⊓ marks h T = ⊥ := by
    apply le_bot_iff.mp
    intro x m
    change x = 0
    by_contra ne
    obtain ⟨i,mi,r⟩ := two.fills act (by rw [s3,rt]; decide) m.2 ne
    exact out i mi (r.symm ▸ le m.1)
  have u : P ∪ T = Y := by
    rw [← eq]
    ext i
    simp only [P,mem_union,mem_inter,mem_sdiff]
    tauto
  have m := Submodule.finrank_sup_add_finrank_inf_eq (marks h P) (marks h T)
  rw [← marks_union,u,bot,finrank_bot,marks_rank,marks_rank,marks_rank] at m
  unfold readRank at l rt ry
  omega
end Change
end

-- ElevenLeft
/-! At length thirty-three a prefix using twenty-two positions
cannot leave a four-dimensional code at distance five. -/
section
variable {I : Type} [Fintype I] {b : M →ₗ[F] (I → F)}
  {u v : V} {H G : Space}  {s p q t : Finset I}

variable {h : H →ₗ[F] (I → F)}

variable {D : Submodule F (I → F)} {i j : I}

namespace Change

variable {e f g : Change h} {d v : I → F} {m : ℕ}

variable {k : ℕ}

theorem eleven_left (e : Change h) (s : Finset I)
    (size : Fintype.card I = 33) (q : s.card = 22)
    (r : 9 ≤ e.spent b s) (dim : finrank F D = 6)
    (inside : finrank F (e.inside D s) = 2) (low : LowerStep e D s 5)
    (cnt : 16 ≤ finrank F b.range) (act : Active h)
    (ort : ∀ z (p : D) y, tri (h z) p.val (b y) = 0)
    (concentration : ∀ W : Finset I, 7 ≤ W.card → 4 ≤ readRank h W) : False := by
  have a : Eleven e s D b := ⟨size,q,r,dim,inside,low,cnt,act,ort⟩
  obtain ⟨f,l,d,md,x⟩ := a.first
  obtain ⟨i,mi,out⟩ := extra_label size q concentration x (l.five md x).2
  obtain ⟨g,u,eq,v,mv,y,miss⟩ := l.skip md x mi
  rw [← eq] at x y miss out
  obtain ⟨w,mw,z,meet⟩ := u.lift md x mv y
  obtain ⟨ft,rt⟩ := u.three md x mv y
  obtain ⟨fy,ry⟩ := u.five mw z
  exact disjoint_line act z y meet fy ft ry rt
    (fun j mj => out j (has.mp mj).1 (fun e => miss (e ▸ mj)))
end Change
end

end Audit43.Binary.Eight.Early.TableProof
end

noncomputable section
namespace Audit43.Binary.Eight.Early.FullThirtyThree
open Module Expansion Costing Twenty Nineteen Eighteen TwentyOne TwentyTwo TwentyThree Square Geo Finset
open Fixed TableProof TableProof.Board Weak Boundary ShortFour ShortPlane WideGrowth FullFive TableProof.Change
open scoped Classical

-- FlagCheck33
/-! The six-message calculation on thirty-three positions. Two extra tests suffice. -/
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)}
  {u v : V} {H G : Space}  {s p q t : Finset I}

variable {h : H →ₗ[F] (I → F)}

variable {D : Submodule F (I → F)} {i j : I}

variable {k q r u p v : ℕ}

def valid (k q r : ℕ) : Bool :=
  decide (2*r+k ≤ q+7 ∧ halfFee (16+r-q) + q + k ≤ 33)

def fee (q v : ℕ) : ℕ := max (Nat.log2 v + 1)
  (if q = 0 ∨ 11 ≤ v then 5 else if 7 ≤ v then 4 else 0)

def adjust (k q r u p v : ℕ) : ℕ :=
  if u = 6 ∧ v = 3 then p+6 else
    if 15 ≤ u ∧ q = u ∧ v = 8 ∧ k = 4 then 10 else r + fee q v

def minimum (u : ℕ) := max 1 ((u+1)/2)

def breaks (k q r v : ℕ) : Bool := decide (k=4 ∧ q=22 ∧ 9 ≤ r ∧ 5 ≤ v)

def check : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, q, r, _, _ => !(valid 0 q r)
  | k+1, q, r, u, p => !(valid (k+1) q r) ||
      (List.range (34-q-minimum u)).all fun i =>
        let v := minimum u + i
        breaks (k+1) q r v || check k (q+v) (adjust k q r u p v) v r

theorem next_step (ck : check (k+1) q r u p = true) (good : valid (k+1) q r = true)
    (v : ℕ) (lo : minimum u ≤ v) (hi : q+v ≤ 33) (ok : breaks (k+1) q r v = false) :
    check k (q+v) (adjust k q r u p v) v r = true := by
  rw [check,good,Bool.not_true,Bool.false_or,List.all_eq_true] at ck
  have use := ck (v-minimum u) (List.mem_range.mpr (by omega))
  simp only [Nat.add_sub_of_le lo,ok,Bool.false_or] at use
  exact use

set_option maxHeartbeats 2200000 in
theorem closed : check 6 0 0 0 0 = true := by decide +kernel
end

-- FlagSides33
/-! The large opening has three sectors, each occupying at least seven positions. -/
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)}
  {u v : V} {H G : Space}  {s p q t : Finset I}

variable {h : H →ₗ[F] (I → F)}

variable {D : Submodule F (I → F)} {i j : I}

variable {e : Change h} {d v : I → F}

theorem large_sectors (md : d ∈ D) (mv : v ∈ D)
    (x : hit ∅ (e.f d) = s) (y : hit ∅ (e.f v) = t)
    (lo : LowerStep e D ∅ s.card) (big : 15 ≤ s.card) (eight : (t \ s).card = 8) :
    7 ≤ (s ∩ t).card ∧ 7 ≤ (s \ t).card := by
  have a : hit ∅ (e.f (d+v)) = (s \ t) ∪ (t \ s) := by
    rw [← x,← y]
    ext i
    simp only [mem_union,mem_sdiff,has,map_add,Pi.add_apply]
    rcases binary_scalar (e.f d i) with h|h <;> rcases binary_scalar (e.f v i) with g|g <;>
      simp [h,g,twice]
  have p : Disjoint (s \ t) (t \ s) :=
    disjoint_left.mpr fun i m n => (mem_sdiff.mp m).2 (mem_sdiff.mp n).1
  have c := card_sdiff_add_card_inter t s
  rw [inter_comm] at c
  have j : (hit ∅ (e.f (d+v))).card = (s \ t).card + 8 := by
    rw [a,card_union_of_disjoint p,eight]
  have z := lo e (Fix.refl _ _) _ (D.add_mem md mv) (grows.mp (by omega))
  have z' := lo e (Fix.refl _ _) _ mv (grows.mp (by rw [y]; omega))
  rw [y] at z'
  omega

theorem two_charges (md : d ∈ D) (mv : v ∈ D)
    (x : hit ∅ (e.f d) = s) (y : hit ∅ (e.f v) = t)
    (ort : ∀ z (p : D) y, tri (h z) p.val (b y) = 0) :
    readRank h s + readRank h (t \ s) ≤ e.spent b (s ∪ t) := by
  have i := patch ort e md ∅
  have j := patch ort e mv s
  have eq : hit s (e.f v) = t \ s := by rw [← y]; ext; simp [has]; tauto
  dsimp only at i j
  rw [x,empty_union] at i
  rw [eq,show s ∪ (t \ s) = s ∪ t by ext; simp] at j
  omega
end

-- FlagLarge33
/-! Reading the first two messages in both orders forces a rank gain of ten. -/
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)}
  {u v : V} {H G : Space}  {s p q t : Finset I}

variable {h : H →ₗ[F] (I → F)}

variable {D : Submodule F (I → F)} {i j : I}

theorem large_opening (e : Change h) (size : Fintype.card I = 33)
    (rows : finrank F H = 8) (form : Formula H h a b)
    (ort : ∀ z (p : D) y, tri (h z) p.val (b y) = 0)
    (price : ∀ W : Finset I, 7 ≤ W.card → 4 ≤ readRank h W)
    {v : I → F} (mv : v ∈ D) {p : ℕ} (prev : History e D b s s.card p)
    (big : 15 ≤ s.card) (eight : (hit s (e.f v)).card = 8)
    (next : finrank F (e.inside D (s ∪ hit s (e.f v))) + 4 = finrank F D) :
    10 ≤ e.spent b (s ∪ hit s (e.f v)) := by
  obtain ⟨A,d,md,lo,len,eq,_⟩ := prev (by omega)
  have z := card_union_of_disjoint (hit_disjoint A (e.f d))
  rw [eq,len] at z
  have : A = ∅ := card_eq_zero.mp (by omega)
  subst A
  rw [empty_union] at eq
  let t := hit ∅ (e.f v)
  have y : hit s (e.f v) = t \ s := by ext; simp [t,has];tauto
  have i : (t \ s).card = 8 := y ▸ eight
  have j : s ∪ hit s (e.f v) = s ∪ t := by rw [y];ext;simp
  rw [j] at next ⊢
  obtain ⟨sm,l⟩ := large_sectors md mv eq (rfl : hit ∅ (e.f v) = t) lo big i
  have r := price _ sm
  have u := price _ l
  have w := price (t \ s) (by omega)
  have left := two_charges md mv eq (rfl : hit ∅ (e.f v) = t) ort
  have right := two_charges mv md (rfl : hit ∅ (e.f v) = t) eq ort
  rw [union_comm] at right
  have lim := Change.rank_union h (s ∩ t) s t
  rw [show s ∩ t ∪ s = s by ext; simp,show s ∩ t ∪ t = t by ext; simp] at lim
  have room := tail_cost form e ort (s ∪ t) (unrestricted _)
  have d := tail_size h (s ∪ t)
  have card : (s ∪ t).card = s.card + 8 := by
    rw [← j,card_union_of_disjoint (hit_disjoint _ _),eight]
  unfold squareFee at room
  unfold t at *
  split_ifs at room <;> omega
end

-- FlagState33
/-! The inequalities used by the length-thirty-three calculation. -/
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)}
  {u v : V} {H G : Space}  {s p q t : Finset I}

variable {h : H →ₗ[F] (I → F)}

variable {D : Submodule F (I → F)} {i j : I}

variable {k r : ℕ}

def First (h : H →ₗ[F] (I → F)) (D : Submodule F (I → F)) : Prop :=
  ∀ (e : Change h) (d : I → F), d ∈ D → d ≠ 0 → 5 ≤ readRank h (hit ∅ (e.f d))

structure State (h : H →ₗ[F] (I → F)) (a b : M →ₗ[F] (I → F))
    (D : Submodule F (I → F)) : Prop where
  form : Formula H h a b
  width : Costing.width H = 2
  rows : finrank F H = 8
  size : Fintype.card I = 33
  dim : finrank F D = 6
  act : Active h
  ort : ∀ z (p : D) y, tri (h z) p.val (b y) = 0
  bound : ∀ (e : Change h) (s : Finset I), 2*e.spent b s ≤ s.card + finrank F (e.inside D s) + 1
  cnt : 16 ≤ finrank F b.range
  price : ∀ s, (11 ≤ s.card → 5 ≤ readRank h s) ∧ (7 ≤ s.card → 4 ≤ readRank h s)
  init : First h D

namespace State
variable (f : State h a b D) {e : Change h} {d : I → F}
include f

theorem valid_at (count : finrank F (e.inside D s) + k = 6) (pay : r ≤ e.spent b s) :
    valid k s.card r = true := by
  have high := e.residual_price f.rows f.width f.form f.act f.ort s
  rw [f.dim,f.size] at high
  have big : finrank F (away (e.back b) s) + s.card = 16 + e.spent b s := by
    have z := e.budget b s
    change e.spent b s + finrank F ((readAt s).comp (e.back b)).range = _ at z
    have := ((readAt s).comp (e.back b)).finrank_range_add_finrank_ker.trans Weak.matrix_dim
    unfold away
    omega
  have := f.bound e s
  unfold valid
  apply decide_eq_true
  refine ⟨by omega,?_⟩
  unfold halfFee at high ⊢
  split_ifs at high ⊢ <;> omega

theorem paid (md : d ∈ D) (low : LowerStep e D s (hit s (e.f d)).card)
    (nz : ¬ onSet s (e.f d))  :
    fee s.card (hit s (e.f d)).card ≤ readRank h (hit s (e.f d)) := by
  refine max_le ((Nat.log2_lt (grows.mpr nz).ne').mpr (patch_log f.act md low)) ?_
  split
  · rename_i ok
    rcases ok with start|y
    · rw [card_eq_zero.mp start]
      exact f.init e d md (fun z => nz (by rw [z,map_zero]; exact fun _ _ => rfl))
    exact (f.price _).1 y
  split
  · exact (f.price _).2 (by assumption)
  exact Nat.zero_le _

end State
end

-- FlagWalk33
/-! The flag exclusion combines the two orders of the large opening with the eleven-position lemma. -/
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)}
  {u v : V} {H G : Space}  {s p q t : Finset I}

variable {h : H →ₗ[F] (I → F)}

variable {D : Submodule F (I → F)} {i j : I}

variable {k r u p : ℕ}

namespace State
variable (f : State h a b D) {e : Change h} {d : I → F}
include f

theorem update (md : d ∈ D) (low : LowerStep e D s (hit s (e.f d)).card)
    (nz : ¬ onSet s (e.f d)) (pay : r ≤ e.spent b s) (prev : History e D b s u p)
    (rank : finrank F (e.inside D (s ∪ hit s (e.f d))) + k = finrank F D) :
    adjust k s.card r u p (hit s (e.f d)).card ≤ e.spent b (s ∪ hit s (e.f d)) := by
  unfold adjust
  split
  · rename_i h
    obtain ⟨rfl,a⟩ := h
    exact prev.six f.act f.ort md a
  split
  · rename_i y
    obtain ⟨big,eq,eight,hk⟩ := y
    subst u
    subst k
    exact large_opening e f.size f.rows f.form f.ort (fun W => (f.price W).2)
      md prev big eight rank
  exact (Nat.add_le_add pay (f.paid md low nz)).trans (patch f.ort e md s)

theorem walk (k : ℕ) (e : Change h) (s : Finset I) (r u p : ℕ)
    (count : finrank F (e.inside D s) + k = finrank F D) (pay : r ≤ e.spent b s)
    (prev : History e D b s u p)
    (m : LowerStep e D s ((u+1)/2))
    (ck : check k s.card r u p = true) : False := by
  induction k generalizing e s r u p with
  | zero =>
    have val := f.valid_at (count.trans f.dim) pay
    rw [check,val,Bool.not_true] at ck
    contradiction
  | succ k ih =>
    obtain ⟨g,hg,d,md,nz,low⟩ := pick (e:=e) (s:=s) (D:=D) (by omega)
    have cnt : finrank F (g.inside D s) + (k+1) = finrank F D := by rwa [hg.inside]
    have amount : r ≤ g.spent b s := by rwa [hg.cost]
    let T := hit s (g.f d)
    have next : finrank F (g.inside D (s ∪ T)) + k = finrank F D := by
      have eq := increase md nz low
      unfold T
      omega
    have charge := f.update md low nz amount (prev.move hg) next
    have eq : (s ∪ T).card = s.card + T.card := card_union_of_disjoint (hit_disjoint _ _)
    have high := card_le_univ (s ∪ T)
    rw [f.size,eq] at high
    have ok : breaks (k+1) s.card r T.card = false := by
      apply decide_eq_false
      rintro ⟨four,ts,hi,five⟩
      have := f.dim
      exact eleven_left g s f.size ts (hi.trans amount) f.dim (by omega)
        (low.down five) f.cnt f.act f.ort (fun W => (f.price W).2)
    refine ih g (s ∪ T) _ T.card r
      next charge (fun _ => ⟨s,d,md,low,rfl,rfl,amount⟩)
      (residual md low) ?_
    rw [eq]
    exact next_step ck (f.valid_at (count.trans f.dim) pay) T.card
      (max_le (grows.mpr nz) (m _ hg _ md nz)) high ok

theorem impossible : False := by
  apply f.walk 6 (Change.start h) ∅ 0 0 0 _ (Nat.zero_le _)
    (fun m => by omega) (fun _ _ _ _ _ => Nat.zero_le _)
    (by rw [card_empty]; exact closed)
  have bot : (Change.start h).inside D ∅ = ⊥ := by
    apply le_bot_iff.mp
    intro x m
    exact show x = 0 from funext fun i => (inside_iff.mp m).2 i (notMem_empty _)
  rw [bot,finrank_bot,zero_add,f.dim]

end State
end

-- FlagFirst33
/-! Projected words read five dimensions, even after arbitrary changes of basis within groups. -/
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)}
  {u v : V} {H G : Space}  {s p q t : Finset I}

variable {h : H →ₗ[F] (I → F)}

variable {D : Submodule F (I → F)} {i j : I}

variable {T : Finset I} {P : Submodule F V}
variable (f : Local a b c H s)
include f

theorem first_five (act : ∀ i, ∃ x, c x i ≠ 0)
    (hu : u ≠ 0) (g : FullCase a b c u P T) (st : s ⊆ T)
    (dim : finrank F H = 8) (e : Change (front a H s)) (d : s → F)
    (md : d ∈ echoes b H s) (nz : d ≠ 0) :
    5 ≤ readRank (front a H s) (hit ∅ (e.f d)) := by
  let W := Change.hit ∅ (e.f d)
  by_contra! bad
  have v : onSet (clusters a H s W) d := by
    intro i mi
    by_contra live
    obtain ⟨k,eq,u⟩ := e.left d i live
    exact mi (mem_biUnion.mpr ⟨k,Change.has.mpr ⟨notMem_empty _,u⟩,
      mem_filter.mpr ⟨mem_univ _,fun z => (eq z).symm⟩⟩)
  let U := s \ original a H s W
  have size : 22 ≤ U.card := by
    have lim := Change.tail_size (front a H s) W
    have inc : Change.tail (front a H s) W ≤ part a U := in_short (f.tail_fit W)
    have := Submodule.finrank_mono inc
    change readRank (front a H s) W < 5 at bad
    exact (show 22 ≤ 23 by decide).trans (four23 f.eq f.n act hu g (sdiff_subset.trans st) (by omega))
  have l : P ≤ orth H :=
    g.estimates.orthogonal.trans (orth_anti ((in_short f.fits).trans (part_le a st)))
  have dp : finrank F (orth H) ≤ finrank F P := by
    rw [g.plane]
    have := dims H
    have := f.width
    omega
  have eq := Submodule.eq_of_le_of_finrank_le l dp
  obtain ⟨x,rfl⟩ := md
  have y : pack H x ∈ intoP P ⊓ away b U := by
    refine ⟨by rw [eq]; exact ⟨x,rfl⟩,away_iff.mpr ?_⟩
    intro i m
    obtain ⟨t,z⟩ := mem_sdiff.mp m
    exact v ⟨i,t⟩ fun m => z (mem_image.mpr ⟨⟨i,t⟩,m,rfl⟩)
  rw [sees_six f.eq f.n act hu g (sdiff_subset.trans st) size,← zero_messages_of f.eq hu g.kept g.height_eq.ge,
    part,compl_compl] at y
  have null := LinearMap.mem_ker.mp (show pack H x ∈ away b s from off_le b st y.2)
  exact nz null
end

-- FlagPrice33
/-! Prices for arbitrary sets of positions, counting repeated labels. -/
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)}
  {u v : V} {H G : Space}  {s p q t : Finset I}

variable {h : H →ₗ[F] (I → F)}

variable {D : Submodule F (I → F)} {i j : I}

variable {P : Submodule F V}

theorem concentrations (f : Local a b c H s)
    (act : ∀ i, ∃ x, c x i ≠ 0) (hu : u ≠ 0) (g : FullCase a b c u P s)
    (dim : finrank F H = 8) (m : s.card = 33) (W : Finset s) :
    (11 ≤ W.card → 5 ≤ readRank (front a H s) W) ∧
    (7 ≤ W.card → 4 ≤ readRank (front a H s) W) := by
  let U := s \ original a H s W
  have size : U.card + W.card ≤ 33 := by
    have sub : original a H s W ⊆ s := by
      intro i mi
      obtain ⟨j,_,rfl⟩ := mem_image.mp mi
      exact j.property
    have h : W.image Subtype.val ⊆ original a H s W := by
      intro i mi
      obtain ⟨j,hj,rfl⟩ := mem_image.mp mi
      exact mem_image.mpr ⟨j,mem_biUnion.mpr ⟨j,hj,
        mem_filter.mpr ⟨mem_univ _,fun _ => rfl⟩⟩,rfl⟩
    have z := card_le_card h
    rw [card_image_of_injective _ Subtype.val_injective] at z
    have := card_le_card sub
    unfold U
    rw [card_sdiff_of_subset sub]
    omega
  have d := Change.tail_size (front a H s) W
  have inc : Change.tail (front a H s) W ≤ part a U := in_short (f.tail_fit W)
  have x := Submodule.finrank_mono inc
  have one := four23 f.eq f.n act hu g (show U ⊆ s from sdiff_subset)
  have two := five27 f.eq f.n act hu g (show U ⊆ s from sdiff_subset)
    (H:=Change.tail (front a H s) W)
  constructor
  · omega
  intro high
  by_contra! small
  have := two (by omega) (f.tail_fit W)
  omega
end

-- FlagNo33
/-! A full neighbour with actual support cannot use thirty-three positions. -/
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)}
  {u v : V} {H G : Space}  {s p q t : Finset I}

variable {h : H →ₗ[F] (I → F)}

variable {D : Submodule F (I → F)} {i j : I}

variable {P : Submodule F V}

theorem length34 (e : Exact a b c) (n : Fintype.card I ≤ 42) (act : ∀ i, ∃ x, c x i ≠ 0)
    (hu : u ≠ 0) (g : FullCase a b c u P s)
    (t : IsSupport (a.domRestrict (part a s)) s) : 34 ≤ s.card := by
  by_contra! small
  have lo := Puncture.length33 e n hu g
  have m : s.card = 33 := by omega
  let H := part a s
  have hi : Costing.width H ≤ 2 := by
    have := g.plane
    have := g.estimates.small_width
    unfold H part
    omega
  have d : finrank F H = 8 := g.full
  have w : Costing.width H = 2 := by
    have := (rectangle H).trans (Nat.mul_le_mul_left _ (Eighteen.area H).2)
    omega
  have ht : height H = 4 := by
    have := (rectangle H).trans (Nat.mul_le_mul_right _ hi)
    have := Eighteen.area H
    omega
  have p := cost_rev (Rect.block_cost26 (H:=rev H) (by rw [dim_rev,d])
    (by unfold height; rw [rev_rev]; exact hi))
  let f : Local a b c H s := ⟨e,n,w,t⟩
  have rb := two_off e n act hu g (Subset.refl _) (by omega) w.ge
  have x := (neighbour_caps e f.fits).2
  have rc : finrank F (away c s) = 0 := by
    have := (rectangle (away c s)).trans (Nat.mul_le_mul_left _ (Eighteen.area _).2)
    omega
  have run := f.run (t:=⟨33,6,16,1,fun _ _ => 0,fun _ _ => false⟩) p m
    (by rw [rb]; rfl) (by rw [rc]; decide) (by rw [ht,rc,m]; decide)
    (fun _ _ => Nat.zero_le _) (fun _ _ _ _ _ => Bool.false_ne_true)
  apply State.impossible (h:=front a H s) (a:=(readAt s).comp b)
    (b:=(readAt s).comp c) (D:=echoes b H s)
  exact ⟨f.form,f.width,d,run.len,run.rk,f.act,f.ort,run.bound,run.cnt,
    concentrations f act hu g d m,first_five f act hu g (Subset.refl _) d⟩
end

-- FlagEight
/-! On fewer than ten positions there is only one surviving numerical configuration. -/
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)}
  {u v : V} {H G : Space}  {s p q t : Finset I}

variable {h : H →ₗ[F] (I → F)}

variable {D : Submodule F (I → F)} {i j : I}

variable {P : Submodule F V}

theorem below_ten (e : Exact a b c) (n : Fintype.card I ≤ 42) (act : ∀ i, ∃ x, c x i ≠ 0)
    (hu : u ≠ 0) (dp : finrank F P = 2)
    (t : IsSupport ((b.comp (ruling u)).domRestrict P) s) (sm : s.card ≤ 9) :
    s.card = 8 ∧ Fintype.card I = 42 ∧ sᶜ.card = 34 ∧ finrank F (away a s) = 8 ∧
      finrank F (away c s) = 12 ∧ FullCase a b c u P sᶜ ∧
      IsSupport (a.domRestrict (part a sᶜ)) sᶜ := by
  obtain ⟨lo,_,small⟩ := Advance.small_plane e n hu dp t (by omega)
  obtain ⟨d,z,_⟩ := small sm
  let T := univ.filter fun i => ∃ x : away a s, a x.val i ≠ 0
  have j : IsSupport (a.domRestrict (away a s)) T := fun i => by simp [T]
  have f := full_case e n hu t dp (block_table e n).1 d j
  obtain ⟨sub,eq,_⟩ := (ruling_neighbours e hu (P:=P) (by omega) t).actual j
  have m : IsSupport (a.domRestrict (part a T)) T := by rwa [part,eq]
  have len := length34 e n act hu f m
  have le : T ⊆ sᶜ := fun _ ht => mem_compl.mpr fun h => mem_compl.mp (sub h) ht
  have size := card_le_card le
  have y := card_compl s
  have out := eq_of_subset_of_card_le le (by omega)
  rw [← out]
  exact ⟨by omega,by omega,by omega,d,by omega,f,m⟩

theorem no_nine (e : Exact a b c) (n : Fintype.card I ≤ 42)
    (least : Shortest (Fintype.card I))
    (hu : u ≠ 0) (dp : finrank F P = 2)
    (t : IsSupport ((b.comp (ruling u)).domRestrict P) s) : s.card ≠ 9 := by
  intro y
  have i := necessary_pairs (entire e.cycle) (shortest_cost least)
  have := (below_ten e n (fun i' => (i.live i').2) hu dp t y.le).1
  omega
end

end Audit43.Binary.Eight.Early.FullThirtyThree
end

noncomputable section
namespace Audit43.Binary.Eight.Early.PlaneRise
open Module Expansion Costing Twenty Nineteen Eighteen TwentyOne TwentyTwo TwentyThree Square Fixed
open scoped Classical
open Geo RowEnd Rect Finset WideGrowth ShortPlane Advance Weak Boundary ShortFour FullThirtyThree

-- RiseSplit
/-! Split relations at a hypothetical short four-space without any ruling assumptions. -/
section
variable {I : Type} [Fintype I] {H : Space} {a b c : M →ₗ[F] (I → F)}
    {u : V} {P : Submodule F V} {T S J : Finset I}

open TableProof Block

structure Ready (a b c : M →ₗ[F] (I → F)) : Prop where
  exact : Exact a b c
  n : Fintype.card I ≤ 42
  least : Shortest (Fintype.card I)

theorem Ready.cycle (r : Ready a b c) : Ready b c a :=
  ⟨r.exact.cycle,r.n,r.least⟩

theorem Ready.reverse (r : Ready a b c) :
    Ready (c.comp transpose4) (b.comp transpose4) (a.comp transpose4) :=
  ⟨r.exact.reverse,r.n,r.least⟩

theorem Ready.act (r : Ready a b c) (i : I) : ∃ x, c x i ≠ 0 :=
  ((necessary_pairs (entire r.exact.cycle) (shortest_cost r.least)).live i).2

theorem Ready.thin (r : Ready a b c) (fit : Fits b H S) (w : width H ≤ 1)
    (d : 4 ≤ finrank F H) : 24 ≤ S.card := by
  obtain ⟨L,le,ld⟩ := take_dim H d
  obtain ⟨v,nv,Q,dq,inc⟩ := row_rep L ((width_mono le).trans w) (by omega)
  exact (NextFull.full24 r.exact r.n v nv).1 Q (dq.trans ld) S (fun z => fit _ (le (inc z)))

theorem Ready.split (r : Ready a b c) (s : IsSupport (a.domRestrict H) S)
    (h : height H = 4) (w : width H = 2)
    (bd : S.card + 4 * width H + finrank F (away b S) ≤ 32) :
    relations c S ≤ pieces (project a H S) (relations c S) := by
  have f : FullFive.Local a b c H S := ⟨r.exact,r.n,w,s⟩
  have z := (neighbour_caps r.exact f.fits).2
  have cap := (rectangle (away c S)).trans (Nat.mul_le_mul_left _ (Eighteen.area _).2)
  have zero : finrank F (away c S) = 0 := by
    rw [show width (away c S) = 0 by omega,zero_mul] at cap
    omega
  have inc : echoes b H S ≤ Binary.allowed (project a H S) (relations c S) := by
    intro p hp x
    apply LinearMap.mem_ker.mpr
    exact LinearMap.ext (fun y => f.ort x ⟨p,hp⟩ y)
  have dim := Submodule.finrank_mono inc
  have cnt := f.dim
  have act : Active (project a H S) := f.act
  have := relations_high zero
  have m := exact_split act (J:=relations c S) (by
    obtain ⟨_,_,_,_,_,_,ub⟩ := systematic act (relations c S)
    omega)
  have p : pieces (project a H S) (relations c S) ≤ relations c S :=
    Submodule.span_le.mpr fun _ x => x.1
  exact (Submodule.eq_of_le_of_finrank_le (m.trans p) (by omega)).ge.trans m
end

-- RiseSides
/-! A ruling bucket in the short four-space can occupy only eight positions. -/
section
variable {I : Type} [Fintype I] {H : Space} {a b c : M →ₗ[F] (I → F)}
    {u : V} {P : Submodule F V} {T S J : Finset I}

variable {U : Finset I}

theorem Ready.bucket (r : Ready a b c) (s : IsSupport (a.domRestrict H) S)
    (h : height H = 4) (q : relations c S ≤ pieces (project a H S) (relations c S))
    (le : U ⊆ S) (hu : u ≠ 0) (p : finrank F P = 2)
    (fit : ∀ x : P, onSet U (a (ruling u x.val)))
    (sub : H ≤ P.map (ruling u) ⊔ (H ⊓ part a (S \ U))) : S.card ≤ 18 := by
  let L := P.map (ruling u)
  let R := H ⊓ part a (S \ U)
  have left : Fits a L U := by
    rintro _ ⟨x,hx,rfl⟩
    exact fit ⟨x,hx⟩
  have right : Fits a R (S \ U) := fun x hx => inside_fit _ _ _ hx.2
  have sub' : H ≤ H ⊓ L ⊔ R := by
    intro x hx
    obtain ⟨y,hy,z,hz,eq⟩ := Submodule.mem_sup.mp (sub hx)
    exact Submodule.mem_sup.mpr ⟨y,⟨by simpa [← eq] using H.sub_mem hx hz.1,hy⟩,z,hz,eq⟩
  have ll : Fits a (H ⊓ L) U := fun x hx => left x hx.2
  have l := ShortFour.separate q le (closed_part s sub' inf_le_left ll right)
  obtain ⟨m,hR⟩ := height_part hu h sub
  have x := (neighbour_caps r.exact left).2
  have y := (neighbour_caps r.exact right).2
  have a₁ := (rectangle (away c U)).trans (Nat.mul_le_mul_left _ (Eighteen.area _).2)
  have a₂ := (rectangle (away c (S \ U))).trans (Nat.mul_le_mul_left _ (Eighteen.area _).2)
  have c₂ := card_sdiff_of_subset le
  have c₁ := card_le_card le
  unfold L at x
  unfold R at y
  have pc := (block_table r.exact r.n).2.2
  have t := (pc _ _ (off_fit c U) (.inl (by omega))).eighth (by omega)
  have j := (pc _ _ (off_fit c (S \ U)) (.inl (by omega))).eighth (by omega)
  rw [card_compl] at t j
  have n := r.n
  have actual : IsSupport ((a.comp (ruling u)).domRestrict P) U := by
    intro i
    constructor
    · intro mi
      obtain ⟨x,hx⟩ := (s i).mp (le mi)
      obtain ⟨_,⟨v,hv,rfl⟩,z,hz,eq⟩ := Submodule.mem_sup.mp (sub x.property)
      refine ⟨⟨v,hv⟩,?_⟩
      change a (ruling u v) i ≠ 0
      change a x.val i ≠ 0 at hx
      rwa [← eq,map_add,Pi.add_apply,right z hz _ (fun h => (mem_sdiff.mp h).2 mi),add_zero] at hx
    rintro ⟨v,hv⟩
    exact of_not_not fun k => hv (fit v i k)
  have eq : finrank F (away c U) = 8 := by omega
  have ne : U.card ≠ 10 := fun t => by
    have := ((Advance.small_plane r.exact.cycle.cycle n hu p actual t.le).2.1 t).1
    omega
  have Nine := no_nine r.exact.cycle.cycle n r.least hu p actual
  omega
end

-- RiseBlock
/-! Bounds of 21 and 24 for small blocks in any shortest candidate. -/
section
variable {I : Type} [Fintype I] {H : Space} {a b c : M →ₗ[F] (I → F)}
    {u : V} {P : Submodule F V} {T S J : Finset I}

open Block

theorem Ready.not_full (r : Ready a b c) (s : IsSupport (a.domRestrict H) S)
    (h : height H = 4) (w : width H = 2) (d : finrank F H = 4)
    (bd : S.card + 4 * width H + finrank F (away b S) ≤ 32) :
    21 ≤ S.card := by
  obtain ⟨v,nv,P,p,T,t,f,k,sub⟩ :=
    Edge.row_bucket_of_weak r.exact (Edge.guarded r.exact r.act s h bd) s h w d
  let K := H ⊓ part a (S \ T)
  have fit : Fits a K (S \ T) := fun x hx => inside_fit _ _ _ hx.2
  have sm : width K ≤ 2 := (width_mono inf_le_left).trans w.le
  have m := (block_table r.exact r.n).1 K _ fit (.inl sm)
  have u := m.first
  have lo := ((block_table r.exact r.n).1 H S
    (fun _ m => on_actual s ⟨_,m⟩) (.inl w.le)).fourth d.ge
  rw [card_sdiff_of_subset t] at u
  have len (i z : ℕ) (b : Lower (a.comp (ruling v)) i z) (hi : i ≤ finrank F P) :
      z ≤ T.card := by
    obtain ⟨Q,o,q⟩ := take_dim P hi
    exact b Q q T (fun x => f ⟨x.val,o x.property⟩)
  have h3 := len _ _ (Advance.triples18 r.exact.cycle.cycle r.n v nv).1
  have h4 := len _ _ (NextFull.full24 r.exact.cycle.cycle r.n v nv).1
  have := card_le_card t
  change 4 ≤ finrank F P + finrank F K at k
  by_contra! bad
  have := r.bucket s h (r.split s h w bd) t nv (by omega) f sub
  omega

theorem Ready.four_side (r : Ready a b c) (s : IsSupport (a.domRestrict H) S)
    (w : width H ≤ 2) (d : 4 ≤ finrank F H) : 21 ≤ S.card := by
  have f : Fits a H S := fun x m => on_actual s ⟨x,m⟩
  obtain ⟨pa,pb,pc⟩ := block_table r.exact r.n
  have hi := pa H S f (.inl w)
  have lo := hi.fourth d
  by_contra! m
  have nd : finrank F H = 4 := by have := hi.fifth; omega
  have w2 : width H = 2 := by
    by_contra y
    have := r.cycle.cycle.thin f (by omega) d
    omega
  have h2 : 2 ≤ height H := by have := (rectangle H).trans (Nat.mul_le_mul_right _ w); omega
  have size := card_compl S
  have n := r.n
  obtain ⟨bw,cw⟩ := neighbour_caps r.exact f
  have b := pb _ _ (off_fit b S) (.inr (by omega))
  have b5 := b.fifth
  have b6 := b.sixth
  have c' := pc _ _ (off_fit c S) (.inl (by omega))
  have c5 := c'.fifth
  have c6 := c'.sixth
  obtain ⟨q,j,k⟩ := flipped_rate (H:=H) (by omega) w2 h2
  have y := actual_cost r.exact j s
  have c14 := k.2.2.2.2.2.1 d
  have c16 := k.2.2.2.2.2.2.1 d
  have h3 : 3 ≤ height H := by omega
  have hp := r.cycle.thin (off_fit c S) (by omega)
  have h4 : height H = 4 := by omega
  have := r.not_full s h4 w2 nd (by omega)
  omega

theorem Ready.four (r : Ready a b c) (f : Fits a H S) (sm : width H ≤ 2 ∨ height H ≤ 2)
    (d : 4 ≤ finrank F H) : 21 ≤ S.card := by
  rcases sm with w|h
  · obtain ⟨T,t,m⟩ := trim f
    exact (r.four_side t w d).trans (card_le_card m)
  obtain ⟨T,t,m⟩ := trim (fits_flip f)
  exact (r.reverse.cycle.cycle.four_side t h (by rwa [dim_rev])).trans (card_le_card m)

theorem Ready.five_side (r : Ready a b c) (s : IsSupport (a.domRestrict H) S)
    (w : width H ≤ 2) (d : 5 ≤ finrank F H) : 24 ≤ S.card := by
  have f : Fits a H S := fun x m => on_actual s ⟨x,m⟩
  have lo := ((block_table r.exact r.n).1 H _ f (.inl w)).fifth d
  have n := r.n
  have w2 : width H = 2 := by
    have := (rectangle H).trans (Nat.mul_le_mul_left _ (Eighteen.area H).2)
    omega
  have h3 : 3 ≤ height H := by have := (rectangle H).trans (Nat.mul_le_mul_right _ w); omega
  obtain ⟨bw,cw⟩ := neighbour_caps r.exact f
  have high := r.cycle.four (off_fit b S) (.inr (by omega))
  have low := r.cycle.thin (off_fit c S) (by omega)
  have size := card_compl S
  obtain ⟨q,j,k⟩ := flipped_rate (H:=H) (by omega) w2 (by omega)
  have y := actual_cost r.exact j s
  have c18 := k.2.2.2.2.2.2.2.1 d
  have c20 := k.2.2.2.2.2.2.2.2.1 d
  have := (rectangle (away c S)).trans (Nat.mul_le_mul_left _ (Eighteen.area _).2)
  omega

theorem Ready.five (r : Ready a b c) (f : Fits a H S) (sm : width H ≤ 2 ∨ height H ≤ 2)
    (d : 5 ≤ finrank F H) : 24 ≤ S.card := by
  rcases sm with w|h
  · obtain ⟨T,t,m⟩ := trim f
    exact (r.five_side t w d).trans (card_le_card m)
  obtain ⟨T,t,m⟩ := trim (fits_flip f)
  exact (r.reverse.cycle.cycle.five_side t h (by rwa [dim_rev])).trans (card_le_card m)
end

-- RiseEdge
/-! At the new bound four additional opposite dimensions are compulsory. -/
section
variable {I : Type} [Fintype I] {H : Space} {a b c : M →ₗ[F] (I → F)}
    {u : V} {P : Submodule F V} {T S J : Finset I}

open Block

theorem Ready.edge_full (r : Ready a b c) (s : IsSupport (a.domRestrict H) S)
    (h : height H = 4) (w : width H = 2) (d : finrank F H = 4)
    (bd : S.card + 4 * width H + finrank F (away b S) ≤ 32) :
    22 ≤ S.card := by
  obtain ⟨v,nv,P,p,T,t,f,k,sub⟩ :=
    Edge.row_bucket_of_weak r.exact (Edge.guarded r.exact r.act s h bd) s h w d
  let K := H ⊓ part a (S \ T)
  have fit : Fits a K (S \ T) := fun x hx => inside_fit _ _ _ hx.2
  have sm : width K ≤ 2 := (width_mono inf_le_left).trans w.le
  have m := (block_table r.exact r.n).1 K _ fit (.inl sm)
  have u := m.first
  have lo := ((block_table r.exact r.n).1 H S
    (fun _ m => on_actual s ⟨_,m⟩) (.inl w.le)).fourth d.ge
  rw [card_sdiff_of_subset t] at u
  have len (i z : ℕ) (b : Lower (a.comp (ruling v)) i z) (hi : i ≤ finrank F P) :
      z ≤ T.card := by
    obtain ⟨Q,o,q⟩ := take_dim P hi
    exact b Q q T (fun x => f ⟨x.val,o x.property⟩)
  have h3 := len _ _ (Advance.triples18 r.exact.cycle.cycle r.n v nv).1
  have h4 := len _ _ (NextFull.full24 r.exact.cycle.cycle r.n v nv).1
  have := card_le_card t
  change 4 ≤ finrank F P + finrank F K at k
  by_contra! bad
  have := r.bucket s h (r.split s h w bd) t nv (by omega) f sub
  omega

theorem Ready.edge (r : Ready a b c) (f : Fits a H S) (w : width H ≤ 2)
    (d : 4 ≤ finrank F H) (sz : S.card ≤ 21) : 4 ≤ finrank F (away b S) := by
  obtain ⟨T,t,m⟩ := trim f
  have lo := r.four_side t w d
  have : S = T := (eq_of_subset_of_card_le m (by omega)).symm
  subst T
  have n := r.n
  have five := r.five f (.inl w)
  have w2 : width H = 2 := by
    by_contra y
    have := r.cycle.cycle.thin f (by omega) d
    omega
  have h2 : 2 ≤ height H := by have := (rectangle H).trans (Nat.mul_le_mul_right _ w); omega
  obtain ⟨q,j,k⟩ := flipped_rate (H:=H) (by omega) w2 h2
  have pay := actual_cost r.exact j t
  have c14 := k.2.2.2.2.2.1 d
  have c16 := k.2.2.2.2.2.2.1 d
  have size := card_compl S
  have cw := (neighbour_caps r.exact f).2
  have cap := r.cycle.cycle.five (off_fit c S) (.inl (by omega))
  by_contra! small
  have h3 : 3 ≤ height H := by omega
  have hp := r.cycle.thin (off_fit c S) (by omega)
  have h4 : height H = 4 := by omega
  have := r.edge_full t h4 w2 (by omega) (by omega)
  omega

theorem Ready.edge_right (r : Ready a b c) (f : Fits c H S) (h : height H ≤ 2)
    (d : 4 ≤ finrank F H) (sz : S.card ≤ 21) : 4 ≤ finrank F (away b S) := by
  have k := r.reverse.edge (fits_flip f) h (by rwa [dim_rev]) sz
  have v : rev (away (b.comp transpose4) S) ≤ away b S := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := hx
    exact hy
  have l := Submodule.finrank_mono v
  rw [dim_rev] at l
  exact k.trans l
end

-- EightLists
/-! Two lists opposite a set of active positions in the full neighbour. -/
section
variable {I : Type} [Fintype I] {H : Space} {a b c : M →ₗ[F] (I → F)}
    {u : V} {P : Submodule F V} {T S J : Finset I}

variable {R : Finset I}

structure EightCase (a b c : M →ₗ[F] (I → F)) (u : V) (P : Submodule F V) (T : Finset I)
    : Prop extends Ready a b c where
  hu : u ≠ 0
  whole : FullCase a b c u P T
  size : T.card = 34

namespace EightCase
variable (z : EightCase a b c u P T)
include z

theorem narrow (st : S ⊆ T) : width (part a S) ≤ 2 := by
  have := z.whole.estimates.small_width
  have := z.whole.plane
  exact (width_mono (part_le a st)).trans (show width (away a Tᶜ) ≤ 2 by omega)

theorem confined (st : S ⊆ T) (w : 2 ≤ width (part a S)) : away b S ≤ intoP P :=
  into_original z.exact z.whole.plane z.whole.estimates (by rwa [compl_compl]) w

theorem pair' (st : S ⊆ T) (s : IsSupport (a.domRestrict H) S) :
    24 ≤ S.card + finrank F ↥(intoP P ⊓ away b S) + finrank F (away c S) := by
  have l : P ≤ orth H := by
    have i : H ≤ part a S := in_short (fun _ m => on_actual s ⟨_,m⟩)
    exact z.whole.estimates.orthogonal.trans (orth_anti (i.trans (part_le a st)))
  have act : Active (project a H S) := fun i => (s i).mp i.property
  let g := (readAt S).comp c
  have rep : Formula H (project a H S) ((readAt S).comp b) g := restricted_identity z.exact.cycle H S s
  have pay := rank_pair (project a H S) (project b (intoP P) S) g act (by
    intro x y v
    obtain ⟨p,hp⟩ := y.property
    let w (j : Fin 4) : orth H := ⟨(p j).val,l (p j).property⟩
    have eq : pack H w = y.val := hp
    exact (rep x y.val v).symm.trans (by rw [← eq]; exact Costing.vanish H x w v))
  rw [Fintype.card_coe] at pay
  have d := project_balance b (intoP P) S
  rw [intoP_dim,z.whole.plane] at d
  have dk : finrank F g.range + finrank F (away c S) = 16 :=
    g.finrank_range_add_finrank_ker.trans Weak.matrix_dim
  omega

theorem pair (st : S ⊆ T) (s : IsSupport (a.domRestrict H) S) :
    24 ≤ S.card + finrank F (away b S) + finrank F (away c S) := by
  have := z.pair' st s
  have le := Submodule.finrank_mono (inf_le_right (a:=intoP P) (b:=away b S))
  omega

theorem zero (inc : H ≤ intoP P) :
    finrank F (H ⊓ away b T : Space) ≤ 2 := by
  have ker := zero_messages_of z.exact z.hu z.whole.kept z.whole.height_eq.ge
  rw [part,compl_compl] at ker
  have small := Submodule.finrank_mono (inf_le_inf inc (le_refl (away b T)))
  rw [ker,LinearMap.finrank_range_of_inj (ruling_inj z.hu P),z.whole.plane] at small
  exact small

theorem distance (inc : H ≤ intoP P) :
    Lower (project b H T).range.subtype 1 13 := by
  have h := higher21 z.exact z.n z.toReady.act z.hu z.whole inc
  rw [z.size] at h
  exact h

end EightCase
end

-- EightShort
/-! Missing messages have distance thirteen, or fourteen when the surviving width is two. -/
section
variable {I : Type} [Fintype I] {H : Space} {a b c : M →ₗ[F] (I → F)}
    {u : V} {P : Submodule F V} {T S J : Finset I}

variable {R : Finset I}

namespace EightCase
variable (z : EightCase a b c u P T)
include z

theorem cost {d l : ℕ} (st : S ⊆ T) (inc : H ≤ intoP P) (sub : H ≤ away b S)
    (low : Lower (project b H T).range.subtype d l) (big : 2+d ≤ finrank F H) :
    S.card + l ≤ 34 := by
  have dim := project_balance b H T
  have zero := z.zero inc
  let L := (project b H T).range
  have dl : d ≤ finrank F L := by unfold L; omega
  obtain ⟨U,le,du⟩ := take_dim L dl
  let W := univ.filter fun i : ↥T => i.val ∉ S
  have cut := low (U.comap L.subtype) (by
    rw [← Submodule.finrank_map_subtype_eq L, Submodule.map_comap_subtype,
      inf_eq_right.mpr le,du]) W
  have q : l ≤ W.card := by
    apply cut
    intro x i hi
    obtain ⟨y,hy⟩ := x.val.property
    change x.val.val i = 0
    rw [← hy]
    exact away_iff.mp (sub y.property) i.val (of_not_not fun q => hi
      (mem_filter.mpr ⟨mem_univ _,q⟩))
  have m : W.image Subtype.val ⊆ T \ S := by
    intro i h0
    obtain ⟨x,m,rfl⟩ := mem_image.mp h0
    exact mem_sdiff.mpr ⟨x.property,(mem_filter.mp m).2⟩
  have bound := card_le_card m
  rw [card_image_of_injective _ Subtype.val_injective,card_sdiff_of_subset st,z.size] at bound
  have := (card_le_card st).trans z.size.le
  omega

theorem general (st : S ⊆ T) (inc : H ≤ intoP P) (sub : H ≤ away b S) :
    (5 ≤ finrank F H → S.card ≤ 10) ∧
    (6 ≤ finrank F H → S.card ≤ 8) ∧
    (7 ≤ finrank F H → S.card ≤ 7) := by
  let L := (project b H T).range
  have one := z.distance inc
  have two : Lower L.subtype 2 20 := next_lower one (by intro m a b; change m ≤ 3*(m-13) at b; omega)
  have three : Lower L.subtype 3 24 := next_lower two (by intro m a b; change m ≤ 7*(m-20) at b; omega)
  have four : Lower L.subtype 4 26 := next_lower three (by intro m a b; change m ≤ 15*(m-24) at b; omega)
  have five : Lower L.subtype 5 27 := next_lower four (by intro m a b; change m ≤ 31*(m-26) at b; omega)
  exact ⟨fun y => by have := z.cost st inc sub three y; omega,
    fun y => by have := z.cost st inc sub four y; omega,
    fun y => by have := z.cost st inc sub five y; omega⟩

theorem caps (st : S ⊆ T) (w : 2 ≤ width (part a S)) :
    (5 ≤ finrank F (away b S) → S.card ≤ 10) ∧
    (6 ≤ finrank F (away b S) → S.card ≤ 8) ∧
    (7 ≤ finrank F (away b S) → S.card ≤ 7) :=
  z.general st (z.confined st w) le_rfl

theorem only_one (st : S ⊆ T) (w : 2 ≤ width (part a S)) (hi : 15 ≤ S.card) :
    finrank F (away b S) ≤ 3 := by
  have inc := z.confined st w
  have one := z.distance inc
  have two : Lower (project b (away b S) T).range.subtype 2 20 :=
    next_lower one (by intro m a b; change m ≤ 3*(m-13) at b; omega)
  have := z.cost st inc le_rfl two
  omega

end EightCase
end

-- EightColumn
/-! The neighbour bound applies directly to every fixed image, by transposition. -/
section
variable {I : Type} [Fintype I] {H : Space} {a b c : M →ₗ[F] (I → F)}
    {u : V} {P : Submodule F V} {T S J : Finset I}

theorem transverse (e : Exact a b c) (s : IsSupport (a.domRestrict H) S) :
    32 ≤ S.card + 4 * width H + finrank F (away b S) + finrank F (away c S) := by
  let g := (readAt S).comp c
  let l := (readAt S).comp (b.comp (pack H))
  have act : Active (project a H S) := fun i => (s i).mp i.property
  have rep : Formula H (project a H S) ((readAt S).comp b) g := restricted_identity e.cycle H S s
  have pay := rank_pair (project a H S) l g act
    (fun x y v => (rep x (pack H y) v).symm.trans (Costing.vanish H x y v))
  rw [Fintype.card_coe] at pay
  have m := exact_charge e (show Fits a H S from fun _ m => on_actual s ⟨_,m⟩)
  change finrank F (away b S) + finrank F l.range + 4 * width H = 16 at m
  have dk : finrank F g.range + finrank F (away c S) = 16 :=
    g.finrank_range_add_finrank_ker.trans Weak.matrix_dim
  omega

theorem column_budget (e : Exact a b c) (s : IsSupport (a.domRestrict H) S)
    (h : height H ≤ 1) :
    28 ≤ S.card + finrank F (away b S) + finrank F (away c S) := by
  have ss : IsSupport ((a.comp transpose4).domRestrict (rev H)) S := by
    intro i
    constructor
    · intro hi
      obtain ⟨x,hx⟩ := (s i).mp hi
      refine ⟨⟨_,rev_mem x.property⟩,?_⟩
      change a (transpose4 (transpose4 x.val)) i ≠ 0
      exact hx
    rintro ⟨⟨_,x,hx,rfl⟩,hy⟩
    exact (s i).mpr ⟨⟨x,hx⟩,hy⟩
  have p := transverse e.reverse.cycle.cycle ss
  rw [flip_dim,flip_dim] at p
  unfold height at h
  omega
end

-- EightColumnCap
/-! Two surviving pivots control a short column and a missing message at eighteen or nineteen. -/
section
variable {I : Type} [Fintype I] {H : Space} {a b c : M →ₗ[F] (I → F)}
    {u : V} {P : Submodule F V} {T S J : Finset I}

variable {R : Finset I}

namespace EightCase
variable (z : EightCase a b c u P T)
include z

theorem two_spare (st : S ⊆ T) (h : width (away c S) ≤ 3)
    {p : ℕ} (co : Cost (away c S) p) : p + S.card ≤ 40 := by
  have pay := (containing_cost z.exact.cycle.cycle co (off_fit c S)).1
  have x := (neighbour_caps z.exact.cycle.cycle (off_fit c S)).1
  have l := (rectangle (part a S)).trans (Nat.mul_le_mul_right _ (z.narrow st))
  change finrank F (away a Sᶜ) ≤ 2 * height (away a Sᶜ) at l
  rw [card_compl] at pay
  have := card_le_univ S
  have := z.n
  omega

theorem column (st : S ⊆ T) (s : IsSupport (a.domRestrict H) S)
    (w : 2 ≤ width (part a S)) (d : 2 ≤ finrank F H) (h : height H ≤ 1) :
    18 ≤ S.card ∧ (S.card ≤ 19 → 3 ≤ finrank F (away b S)) := by
  have fit : Fits a H S := fun _ m => on_actual s ⟨_,m⟩
  have lo := ((block_table z.exact z.n).1 _ _ fit (.inr (by omega))).second d
  have hr : 1 ≤ height H := by
    have := (rectangle H).trans (Nat.mul_le_mul_right _ (Eighteen.area _).1)
    omega
  have y := column_budget z.exact s h
  obtain ⟨p,q,j⟩ := z.caps st w
  have top := z.only_one st w
  have ht : height (rev (away c S)) ≤ 3 := by
    have := (neighbour_caps z.exact fit).2
    rw [height,rev_rev]
    omega
  have fit' := fits_flip (off_fit c S)
  have l := card_compl S
  have n := z.n
  have u8 := fun (k : 8 ≤ finrank F (away c S)) =>
    SquarePrice.eight26 z.exact.reverse.cycle n (by rwa [dim_rev] : 8 ≤ finrank F (rev (away c S))) ht fit'
  have high (k : 9 ≤ finrank F (away c S)) : (10 ≤ finrank F (away c S) → 18 + finrank F (away c S) + S.card ≤ 40) ∧ 27 ≤ Sᶜ.card := by
    refine ⟨?_,supports27 z.exact.reverse.cycle n (by rwa [dim_rev] : 9 ≤ finrank F (rev (away c S))) ht fit'⟩
    intro nz
    have w4 : width (rev (away c S)) = 4 := by
      have y := (rectangle _).trans (Nat.mul_le_mul_left _ ht)
      rw [dim_rev] at y
      have := (Eighteen.area (rev (away c S))).1
      omega
    have cost := cost_rev (Weak.all_wide wide27 _ (by rwa [dim_rev]) w4 ht)
    rw [dim_rev] at cost
    exact z.two_spare st (by rw [height,rev_rev] at ht; exact ht) cost
  have seven (k : 7 ≤ finrank F (away c S)) : 22 + S.card ≤ 40 := by
    have cost := cost_rev (Weak.all_seven SquareGrowth.sq22 _ (by rwa [dim_rev]) ht)
    rw [dim_rev] at cost
    have := z.two_spare st (by rw [height,rev_rev] at ht; exact ht) cost
    omega
  have twelve (k : 12 ≤ finrank F (away c S)) : 32 + S.card ≤ 40 := by
    have cost := cost_rev (BroadGrowth.broad32 _ (by rwa [dim_rev]) ht)
    exact z.two_spare st (by rw [height,rev_rev] at ht; exact ht) cost
  have max := (rectangle (rev (away c S))).trans (Nat.mul_le_mul (Eighteen.area _).1 ht)
  rw [dim_rev] at max
  obtain ⟨ten,nine⟩ := show (10 ≤ finrank F (away c S) → 18 + finrank F (away c S) + S.card ≤ 40) ∧
      (9 ≤ finrank F (away c S) → 27 ≤ Sᶜ.card) from ⟨fun d => (high (by omega)).1 d,fun d => (high d).2⟩
  omega

end EightCase
end

-- EightPlane
/-! All planes in the full neighbour need at least thirteen positions. -/
section
variable {I : Type} [Fintype I] {H : Space} {a b c : M →ₗ[F] (I → F)}
    {u : V} {P : Submodule F V} {T S J : Finset I}

variable {R : Finset I}

namespace EightCase
variable (z : EightCase a b c u P T)
include z

theorem high_image (st : S ⊆ T) (s : IsSupport (a.domRestrict H) S)
    (h : 2 ≤ height H) : 13 ≤ S.card := by
  have fit : Fits a H S := fun _ m => on_actual s ⟨_,m⟩
  have min := Weak.basic_cost z.exact.cycle (cost_rev (flat (rev H))) fit
  change 4 * height H ≤ S.card at min
  have y := z.pair' st s
  obtain ⟨p,q,j⟩ := z.general st (H:=intoP P ⊓ away b S) inf_le_left inf_le_right
  have cw := (neighbour_caps z.exact fit).2
  have v := ((block_table z.exact z.n).2.2 _ _ (off_fit c S) (.inl (by omega)))
  have max := (rectangle (away c S)).trans
    (Nat.mul_le_mul (show width (away c S) ≤ 2 by omega) (Eighteen.area _).2)
  have m := v.eighth
  rw [card_compl] at m
  have := z.n
  omega

theorem any_plane (st : S ⊆ T) (f : Fits a H S) (d : 2 ≤ finrank F H) :
    13 ≤ S.card := by
  obtain ⟨R,s,sub⟩ := trim f
  apply le_trans _ (card_le_card sub)
  by_cases h : 2 ≤ height H
  · exact z.high_image (sub.trans st) s h
  have w : 2 ≤ width (part a R) := by
    have le : H ≤ part a R := in_short (fun _ m => on_actual s ⟨_,m⟩)
    have := width_mono le
    have := (rectangle H).trans (Nat.mul_le_mul_left _ (show height H ≤ 1 by omega))
    omega
  have := (z.column (sub.trans st) s w d (by omega)).1
  omega

end EightCase
end

-- EightGroups
/-! A three-dimensional shortening containing the all-ones word needs eighteen positions. -/
section
variable {I : Type} [Fintype I] {H : Space} {a b c : M →ₗ[F] (I → F)}
    {u : V} {P : Submodule F V} {T S J : Finset I}

variable {R : Finset I}

namespace EightCase
variable (z : EightCase a b c u P T)
include z

theorem at_most_two (st : S ⊆ T) (sm : S.card ≤ 17) (x : part a S)
    (pos : ∀ i ∈ S, a x.val i ≠ 0) : finrank F (part a S) ≤ 2 := by
  by_contra! big
  have bound := at_most_three z.exact z.n z.toReady.act z.hu z.whole st (by omega)
  let H := part a S
  have dim : finrank F H = 3 := by unfold H; omega
  have lo := z.any_plane (H:=H) st (inside_fit a S) (by omega)
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < S.card by omega)
  let L (j : I) : H →ₗ[F] F := (LinearMap.proj j).comp (a.domRestrict H)
  let b : (H →ₗ[F] F) →ₗ[F] F :=
    { toFun := fun r => r x
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have one (j) (m : j ∈ S) : b (L j) = 1 := (binary_scalar _).resolve_left (pos j m)
  have non : b.range ≠ ⊥ := by
    intro l
    have y : b (L i) ∈ b.range := ⟨_,rfl⟩
    rw [l,Submodule.mem_bot,one i hi] at y
    exact one_ne_zero y
  have h := b.finrank_range_add_finrank_ker
  rw [finrank_linearMap_self,dim] at h
  have := Submodule.one_le_finrank_iff.mpr non
  have small : finrank F b.ker ≤ 2 := by omega
  obtain ⟨inst,cnt⟩ := binary_size b.ker
  let U := (@univ b.ker inst).image (fun t => t.val + L i)
  have m : ∀ j ∈ S, L j ∈ U := by
    intro j hj
    refine mem_image.mpr ⟨⟨L j - L i, LinearMap.mem_ker.mpr ?_⟩,mem_univ _, sub_add_cancel _ _⟩
    rw [map_sub,one j hj,one i hi,sub_self]
  have lim (v : H →ₗ[F] F) (_ : v ∈ U) : (S.filter fun j => L j = v).card ≤ S.card - 13 := by
    let K := v.ker.map H.subtype
    let W := S.filter fun j => L j = v
    have f : Fits a K (S \ W) := by
      rintro _ ⟨y,hy,rfl⟩ j no
      by_cases a' : j ∈ S
      · have eq : L j = v := (mem_filter.mp (show j ∈ W from
          of_not_not fun p => no (mem_sdiff.mpr ⟨a',p⟩))).2
        change L j y = 0
        rw [eq]
        exact LinearMap.mem_ker.mp hy
      exact inside_fit a S _ y.property j a'
    have p : 2 ≤ finrank F K := by
      unfold K
      rw [Submodule.finrank_map_subtype_eq]
      have := v.finrank_range_add_finrank_ker
      have ub : finrank F v.range ≤ 1 := v.range.finrank_le.trans_eq (Module.finrank_self _)
      omega
    have c := z.any_plane (sdiff_subset.trans st) f p
    rw [card_sdiff_of_subset (show W ⊆ S from filter_subset _ _)] at c
    change W.card ≤ _
    omega
  have pay := card_le_mul_card_image_of_maps_to m (S.card-13) lim
  have ub : U.card ≤ 4 := (card_image_le.trans (by rw [card_univ,cnt]; exact Nat.pow_le_pow_right (by decide) small))
  have := Nat.mul_le_mul_left (S.card-13) ub
  omega

end EightCase
end

-- EightFourteen
/-! A message avoiding a width-two set leaves at most twenty positions. -/
section
variable {I : Type} [Fintype I] {H : Space} {a b c : M →ₗ[F] (I → F)}
    {u : V} {P : Submodule F V} {T S J : Finset I}

variable {R : Finset I}

namespace EightCase
variable (z : EightCase a b c u P T)
include z

theorem remains (j : Joint b P Tᶜ J) (ne : J.Nonempty)
    (w : 2 ≤ width (part a (Tᶜ ∪ J)ᶜ)) : (Tᶜ ∪ J)ᶜ.card ≤ 20 := by
  have bd := remaining21 z.exact z.n z.toReady.act z.hu z.whole j ne
  have st : (Tᶜ ∪ J)ᶜ ⊆ T := (compl_subset_compl.mpr subset_union_left).trans_eq (compl_compl T)
  by_contra! high
  have cap := z.only_one st w (by omega)
  have d := at_most_three z.exact z.n z.toReady.act z.hu z.whole st (by omega)
  rw [part,compl_compl] at d
  have a0 := z.whole.full
  have c0 := z.whole.large
  unfold part at a0 c0
  obtain ⟨_,hc,l,m⟩ := j.losses_of z.exact z.hu z.whole.kept z.whole.estimates.orthogonal z.whole.plane ne
  have eq : (Tᶜ ∪ J)ᶜ.card + J.card = 34 := by
    rw [card_compl,card_union_of_disjoint j.disjoint,card_compl]
    have upper := card_le_univ (Tᶜ ∪ J)
    rw [card_union_of_disjoint j.disjoint,card_compl] at upper
    have := card_le_univ T
    have := z.size
    omega
  have := z.size
  have := z.toReady.edge_right (off_fit c (Tᶜ ∪ J)) hc (by omega) bd
  omega

theorem high_distance (st : S ⊆ T) (w : 2 ≤ width (part a S)) :
    Lower (project b (away b S) T).range.subtype 1 14 := by
  have inc := z.confined st w
  intro U d W f
  obtain ⟨x,hx,nx⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (show U ≠ ⊥ from fun z => by rw [z,finrank_bot] at d; omega)
  obtain ⟨y,hy⟩ := x.property
  let J := univ.filter fun i => i ∈ T ∧ b y.val i ≠ 0
  have j : Joint b P Tᶜ J := Joint.single (inc y.property) (fun i => by simp [J])
  have ne : J.Nonempty := by
    by_contra empty
    apply nx
    apply Subtype.ext
    rw [← hy]
    ext i
    exact of_not_not fun q => empty ⟨i.val,mem_filter.mpr
      ⟨mem_univ _,i.property,q⟩⟩
  have sub : J ⊆ W.image Subtype.val := by
    intro i m
    obtain ⟨_,hi,nz⟩ := mem_filter.mp m
    let z : ↥(T) := ⟨i,hi⟩
    refine mem_image.mpr ⟨z,?_,rfl⟩
    have v : onSet W x.val := f ⟨x,hx⟩
    rw [← hy] at v
    exact of_not_not fun q => nz (v z q)
  have st' : S ⊆ (Tᶜ ∪ J)ᶜ := by
    intro i m
    apply mem_compl.mpr
    intro u
    rcases mem_union.mp u with t|t
    · exact mem_compl.mp t (st m)
    exact (mem_filter.mp t).2.2 (away_iff.mp y.property i m)
  have bound := z.remains j ne (w.trans (width_mono (part_le a st')))
  rw [card_compl,card_union_of_disjoint j.disjoint,card_compl] at bound
  have := card_le_univ T
  have := (card_le_card sub).trans card_image_le
  have := z.size
  omega

theorem wide_pair (st : S ⊆ T) (w : 2 ≤ width (part a S)) (hi : 14 ≤ S.card) :
    finrank F (away b S) ≤ 3 := by
  have two : Lower (project b (away b S) T).range.subtype 2 21 :=
    next_lower (z.high_distance st w) (by intro m a b; change m ≤ 3*(m-14) at b; omega)
  have := z.cost st (z.confined st w) le_rfl two
  omega

end EightCase
end

-- EightCost
/-! One cost calculation covers all complementary supports, including unused positions. -/
section
variable {I : Type} [Fintype I] {H : Space} {a b c : M →ₗ[F] (I → F)}
    {u : V} {P : Submodule F V} {T S J : Finset I}

theorem Ready.short_cost (r : Ready a b c) (cw : width (away c S) ≤ 2)
    (d : 5 ≤ finrank F (away c S)) (lo : 13 ≤ S.card)
    (sm : finrank F (part a S) ≤ 2) :
    finrank F (away c S) ≤ 6 ∧
    (6 ≤ finrank F (away c S) → S.card ≤ 12 + finrank F (part a S)) ∧
      S.card ≤ 14 + finrank F (part a S) := by
  have n := r.n
  have l := card_compl S
  have w : width (away c S) = 2 := by
    have := (rectangle (away c S)).trans (Nat.mul_le_mul_left _ (Eighteen.area _).2)
    omega
  have h : 3 ≤ height (away c S) := by
    have := (rectangle (away c S)).trans (Nat.mul_le_mul_right _ cw)
    omega
  obtain ⟨p,co,v⟩ := flipped_rate (H:=away c S) (by omega) w (by omega)
  have hi := (Eighteen.area (away c S)).2
  have pay := (containing_cost r.exact.cycle.cycle co (off_fit c S)).1
  have s7 := v.2.2.2.2.2.2.2.2.2.2.2.1
  change 2 ≥ finrank F (away a Sᶜ) at sm
  have six : finrank F (away c S) ≤ 6 := by omega
  obtain ⟨T,t,st⟩ := trim (off_fit c S)
  have f : Fits c (away c S) T := fun _ m => on_actual t ⟨_,m⟩
  have len := r.cycle.cycle.five f (.inl cw) d
  have off := grow_off a st
  have p2 := actual_cost r.exact.cycle.cycle co t
  have pb := (neighbour_caps r.exact.cycle.cycle f).2
  have bs := (rectangle (away b T)).trans (Nat.mul_le_mul_left _ (Eighteen.area _).2)
  have k : finrank F (away c Tᶜ) ≤ 6 := by
    have sub := part_le c st
    unfold part at sub
    rw [compl_compl] at sub
    exact (Submodule.finrank_mono sub).trans six
  have b3 := twenty_five r.exact n (off_fit b T) (by omega)
  rw [card_compl] at b3
  unfold Rate at v
  unfold part
  omega
end

-- EightThreshold
/-! Short rank-two words force a unique missing message and a splitting at weight sixteen. -/
section
variable {I : Type} [Fintype I] {H : Space} {a b c : M →ₗ[F] (I → F)}
    {u : V} {P : Submodule F V} {T S J : Finset I}

variable {R : Finset I}

namespace EightCase
variable (z : EightCase a b c u P T)
include z

theorem threshold (st : S ⊆ T) (s : IsSupport (a.domRestrict H) S)
    (w : 2 ≤ width (part a S)) (h : 2 ≤ height H)
    (x : part a S) (pos : ∀ i ∈ S, a x.val i ≠ 0) :
    16 ≤ S.card ∧
    (S.card ≤ 17 → finrank F (away b S) = 3 ∧
      (S.card = 16 → finrank F (part a S) = 2)) := by
  by_cases sm : S.card ≤ 17
  · have lo := z.high_image st s h
    have p := z.at_most_two st sm x pos
    have u := z.wide_pair st w
    have v := (z.caps st w).1
    have pair := z.pair st s
    have fit : Fits a H S := fun _ m => on_actual s ⟨_,m⟩
    have cw := (neighbour_caps z.exact fit).2
    have pay := fun (d : 5 ≤ finrank F (away c S)) =>
      z.toReady.short_cost (S:=S) (by omega) d lo p
    omega
  omega

end EightCase
end

-- EightRank
/-! Every rank-two test weighs at least sixteen. A sixteen is the sum of two disjoint rank-one tests. -/
section
variable {I : Type} [Fintype I] {H : Space} {a b c : M →ₗ[F] (I → F)}
    {u : V} {P : Submodule F V} {T S J : Finset I}

variable {x y : M}

theorem within (m : x ∈ part a S) : supp a x ⊆ S := by
  intro i mi
  exact of_not_not fun n => one_ne_zero ((mem_filter.mp mi).2.symm.trans (inside_fit a S x m i n))

omit [Fintype I] in
theorem positive (nx : x ≠ 0) : 1 ≤ rk x := by
  have := (rectangle (lineOf x)).trans (Nat.mul_le_mul_left _ (Eighteen.area _).2)
  rw [lineOf,finrank_span_singleton nx] at this
  unfold rk lineOf
  omega

namespace EightCase
variable (z : EightCase a b c u P T)
include z

theorem rank_test (m : x ∈ part a T) (h : 2 ≤ rk x) :
    16 ≤ weight a x ∧
    (weight a x ≤ 17 → finrank F (away b (supp a x)) = 3 ∧
      (weight a x = 16 → finrank F (part a (supp a x)) = 2)) := by
  have i := in_short (fits a x)
  exact z.threshold (within m) (support a x) (h.trans (width_mono i))
    ((height_line x).symm ▸ h) ⟨x,i (mem_line x)⟩
    (fun _ q => fun eq => one_ne_zero ((mem_filter.mp q).2.symm.trans eq))

theorem split (m : x ∈ part a T) (h : 2 ≤ rk x) (len : weight a x = 16) :
    ∃ y z : M, y ∈ part a T ∧ z ∈ part a T ∧ rk y = 1 ∧ rk z = 1 ∧
      y + z = x ∧ weight a y + weight a z = 16 := by
  have dim := ((z.rank_test m h).2 (by omega)).2 len
  have lt : lineOf x < part a (supp a x) := by
    refine lt_of_le_of_ne (in_short (fits a x)) ?_
    intro eq
    have nx : x ≠ 0 := by
      intro y
      rw [y] at len
      simp [weight,supp,ones] at len
    rw [← eq] at dim
    rw [lineOf,finrank_span_singleton nx] at dim
    omega
  obtain ⟨y,hy,out⟩ := exists_mem_notMem_of_lt lt
  have ny : y ≠ 0 := fun u => out (u.symm ▸ (lineOf x).zero_mem)
  have nd : x-y ≠ 0 := fun e => out ((sub_eq_zero.mp e) ▸ mem_line x)
  have sub := within hy
  have cover : supp a (x-y) = supp a x \ supp a y := by
    ext i
    have b : a y i = 1 → a x i = 1 := fun q =>
      (mem_filter.mp (sub (mem_filter.mpr ⟨mem_univ _,q⟩))).2
    simp only [supp,ones,mem_sdiff,mem_filter,mem_univ,true_and,map_sub,Pi.sub_apply]
    rcases binary_scalar (a x i) with e|e <;>
      rcases binary_scalar (a y i) with f|f <;> simp [e,f] at b ⊢
  have both : weight a y + weight a (x-y) = 16 := by
    unfold weight at len ⊢
    rw [cover,card_sdiff_of_subset sub]
    have := card_le_card sub
    omega
  have i : y ∈ part a T := part_le a (within m) hy
  have j := (part a T).sub_mem m i
  have u := (test_budget z.exact.cycle y).1
  have v := (test_budget z.exact.cycle (x-y)).1
  have l := z.rank_test i
  have r := z.rank_test j
  have := positive ny
  have := positive nd
  exact ⟨y,x-y,i,j,by omega,by omega,add_sub_cancel _ _,both⟩

end EightCase
end

end Audit43.Binary.Eight.Early.PlaneRise
end

noncomputable section
namespace Audit43.Binary.Eight.Early.ThirtyFour
open Module Expansion Costing Twenty Nineteen Eighteen TwentyOne TwentyTwo TwentyThree Square Fixed
open scoped Classical
open Finset

-- Rows
/-! Linear coordinates for a full four-by-two block on thirty-four positions. -/
section
variable {I : Type} [Fintype I]

abbrev Row (I : Type) := V →ₗ[F] (I → F)

def Split (u v : Row I) : Prop :=
  ∀ x y : V, x ≠ 0 → y ≠ 0 → x ≠ y → mass (u x + v y) = 16 →
    mass (u x) + mass (v y) = 16 ∨
    mass (u (x+y)) + mass ((u+v) y) = 16 ∨
    mass (v (x+y)) + mass ((u+v) x) = 16

def used (u : Row I) : Finset I := univ.filter (fun i => ∃ x, u x i ≠ 0)

structure RowBounds (u : Row I) : Prop where
  full : 24 ≤ (used u).card
  plane : ∀ x y : V, x ≠ 0 → y ≠ 0 → x ≠ y →
    26 ≤ mass (u x) + mass (u y) + mass (u (x+y))

structure Rows (T : Finset I) (u v : Row I) : Prop where
  size : T.card = 34
  cover : used u ∪ used v = T
  left : RowBounds u
  right : RowBounds v
  third : RowBounds (u+v)
  col : ∀ x : V, x ≠ 0 → 36 ≤ mass (u x) + mass (v x) + mass ((u+v) x)
  low : ∀ x y : V, x ≠ 0 → y ≠ 0 → x ≠ y → 16 ≤ mass (u x + v y)
  split : Split u v
end

-- RowMoments
/-! The first two moments for a list of nonzero linear forms in four variables. -/
section
abbrev bitN := TwentyThree.one

variable {I : Type} [Fintype I] {u v : Row I} {T J : Finset I} {x y z : V}

theorem sizeV : Fintype.card V = 16 := by rw [cardF,vdim]; decide

theorem sum_off (f : V → ℕ) : (∑ x ∈ pts V, f x) + f 0 = ∑ x, f x := by
  have e : pts V = univ.erase 0 := by ext; simp
  rw [e,sum_erase_add _ _ (mem_univ 0)]

theorem count15 : (pts V).card = 15 := by
  have h := pts_count (X := V)
  rw [vdim] at h
  omega

theorem balance (l : V →ₗ[F] F) (b : F) (nz : l ≠ 0) :
    (∑ x, bitN (l x + b)) = 8 := by
  have a := RowEnd.card_active univ (fun x => l x + b)
  simp only [sign_add,← sum_mul,lin_sum,ite_eq_right nz,zero_mul,card_univ,sizeV] at a
  simp only [RowEnd.active] at a
  simp only [bitN,TwentyThree.one,sum_boole,Nat.cast_id]
  omega

theorem balance_code (l : V →ₗ[F] F) :
    (∑ x, bitN (l x)) = if l = 0 then 0 else 8 := by
  by_cases h : l = 0
  · simp [h,bitN,TwentyThree.one]
  rw [ite_eq_right h]
  simpa using balance l 0 h

theorem both (l m : V →ₗ[F] F) (a : l ≠ 0) (b : m ≠ 0) :
    4 ≤ ∑ x, bitN (l x)*bitN (m x) := by
  have bit : ∀ x y : F, bitN (x+y) + 2*(bitN x*bitN y) = bitN x + bitN y := by decide
  have h := sum_congr (s₁:=univ) rfl fun x _ => bit (l x) (m x)
  rw [sum_add_distrib,← mul_sum,sum_add_distrib,balance_code l,balance_code m,
    ite_eq_right a,ite_eq_right b] at h
  have e := balance_code (l+m)
  simp only [LinearMap.add_apply] at e
  split at e <;> omega

def atPos (u : Row I) (i : I) : V →ₗ[F] F := (LinearMap.proj i).comp u

theorem use_iff (u : Row I) (i : I) : i ∈ used u ↔ atPos u i ≠ 0 := by
  rw [used,mem_filter]
  constructor
  · rintro ⟨_,x,m⟩ e
    exact m (LinearMap.congr_fun e x)
  intro m
  refine ⟨mem_univ _,?_⟩
  by_contra! n
  exact m (LinearMap.ext n)

def countOn (J : Finset I) (z : I → F) := ∑ i ∈ J, bitN (z i)

omit [Fintype I] in
theorem count_le (J : Finset I) (z : I → F) : countOn J z ≤ J.card := by
  simp only [countOn,bitN,TwentyThree.one,sum_boole,Nat.cast_id]
  exact card_filter_le _ _

theorem moment1 (h : J ⊆ used u) :
    (∑ x, countOn J (u x)) = 8 * J.card := by
  unfold countOn
  rw [sum_comm]
  have step (i : I) (m : i ∈ J) : (∑ x, bitN (u x i)) = 8 := by
    exact (balance_code (atPos u i)).trans (ite_eq_right ((use_iff _ _).mp (h m)))
  rw [sum_congr rfl step,sum_const,smul_eq_mul,mul_comm]

theorem moment2 (h : J ⊆ used u) :
    4*J.card*(J.card+1) ≤ ∑ x, countOn J (u x) * countOn J (u x) := by
  have bi (i j : I) (m : i ∈ J) (n : j ∈ J) :
      4 + (if i=j then 4 else 0) ≤ ∑ x, bitN (u x i)*bitN (u x j) := by
    have a := (use_iff _ _).mp (h m)
    have b := (use_iff _ _).mp (h n)
    by_cases e : i = j
    · subst j
      have d : ∀ t : F, bitN t * bitN t = bitN t := by decide
      simp only [d,ite_true]
      exact ((balance_code (atPos u i)).trans (ite_eq_right a)).ge
    rw [ite_eq_right e,add_zero]
    exact both (atPos u i) (atPos u j) a b
  have per (i : I) (m : i ∈ J) :
      4*J.card+4 ≤ ∑ x, bitN (u x i)*countOn J (u x) := by
    have est := sum_le_sum (s:=J) (fun j n => bi i j m n)
    rw [sum_add_distrib,sum_const,smul_eq_mul,sum_ite_eq_of_mem J i _ m,
      sum_comm,mul_comm] at est
    simpa only [countOn,mul_sum] using est
  have est := sum_le_sum per
  rw [sum_const,smul_eq_mul,sum_comm] at est
  simp only [← sum_mul] at est
  rw [show 4*J.card*(J.card+1) = J.card*(4*J.card+4) by ring]
  exact est
end

end Audit43.Binary.Eight.Early.ThirtyFour
end
