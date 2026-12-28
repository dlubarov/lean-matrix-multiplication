import BinaryMM.C42LastFlag

/-!
# 43. Paired messages and the last configurations
-/

set_option autoImplicit false

noncomputable section
namespace Audit43.Binary.Eight.Early.PlaneRise.Wing.Twin
open Module Expansion Costing Twenty Nineteen Eighteen TwentyOne TwentyTwo TwentyThree Square Fixed
open scoped Classical
open Geo RowEnd Finset WideGrowth
open TableProof TableProof.Board FullFive ShortPlane Advance
open ShortFour Weak Weak.Fifteen Boundary Edge

-- TwinSigns
/-! A full ruling restricts to a constant code on the four added
positions. A middle word supported away from the triple gives parity. -/
section
variable {I : Type} [Fintype I] {H K : Space} {a b c : M →ₗ[F] (I → F)}
    {u : V} {P : Submodule F V} {T S J L Ω : Finset I} {x y z : M}

theorem constant (r : Ready a b c) (w : width H ≤ 1) (d : finrank F H = 4)
    (o : Ω.card = 24) (fit : Fits a H Ω) (inc : K ≤ H) (dk : finrank F K = 3)
    (f : Fits a K S) (eq : L = Ω \ S) (sz : L.card = 4) :
    ∃ x ∈ H, (∀ i : L, a x i = 1) ∧
    ∀ y ∈ H, (∀ i : L, a y i = 0) ∨ (∀ i : L, a y i = 1) := by
  let U := project a H L
  have lim : finrank F U.range ≤ 1 := by
    have sub : K ≤ H ⊓ away a L :=
      le_inf inc (fun x m => away_iff.mpr fun i hi => f _ m _ (mem_sdiff.mp (eq ▸ hi)).2)
    have h := project_balance a H L
    have := Submodule.finrank_mono sub
    unfold U
    omega
  have active (i : L) : ∃ x : H, U x i ≠ 0 := by
    obtain ⟨x,mx,nx⟩ := full_active r w d o fit (mem_sdiff.mp (show i.val ∈ Ω \ S from eq ▸ i.property)).1
    exact ⟨⟨x,mx⟩,nx⟩
  have ones (x : H) (nx : U x ≠ 0) (i : L) : U x i = 1 := by
    obtain ⟨y,hy⟩ := active i
    have ne : U y ≠ 0 := fun h => hy (congrFun h i)
    have same : U x = U y := by
      by_contra bad
      have := Weak.two_members nx ne bad (LinearMap.mem_range_self U x) (LinearMap.mem_range_self U y)
      omega
    rw [same]
    exact (binary_scalar _).resolve_left hy
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < L.card by omega)
  obtain ⟨x,hx⟩ := active ⟨i,hi⟩
  refine ⟨x.val,x.property,ones x (fun e => hx (congrFun e _)),fun y m => ?_⟩
  by_cases z : U ⟨y,m⟩ = 0
  · exact .inl (fun i => congrFun z i)
  exact .inr (ones _ z)

theorem local_sum (e : Exact a b c) (eq : L = Ω \ S)
    (xs : onSet Ω (a x)) (quiet : ∀ i ∈ S, a x i * b y i * c z i = 0) :
    trABC x y z = ∑ i : L, a x i * b y i * c z i := by
  rw [e,←sum_subtype L (fun _ => Iff.rfl) (fun i => a x i * b y i * c z i)]
  symm
  apply sum_subset (subset_univ L)
  intro i _ ni
  by_cases h : i ∈ S
  · exact quiet _ h
  rw [xs _ (fun p => ni (eq.symm ▸ mem_sdiff.mpr ⟨p,h⟩)),zero_mul,zero_mul]

theorem even (r : Ready a b c) (w : width H ≤ 1)
    (fit : Fits a H Ω) (inc : K ≤ H) (dk : finrank F K = 3)
    (f : Fits a K S) (eq : L = Ω \ S) (m : x ∈ H) (ones : ∀ i : L, a x i = 1)
    (off : y ∈ away b S) (hit : ∀ i : L, b y i = 1) :
    ∀ z, ∑ i : L, c z i = 0 := by
  have positive := (rectangle K).trans (Nat.mul_le_mul_left _ (Eighteen.area _).2)
  have same : orth H = orth K := by
    apply Submodule.eq_of_le_of_finrank_le (orth_anti inc)
    have := Costing.dims K
    have := Costing.dims H
    omega
  obtain ⟨t,ht⟩ := packed_off r.exact f off
  let p (i : Fin 4) : orth H := ⟨(t i).val,by rw [same]; exact (t i).property⟩
  have q : pack H p = y := ht
  intro z
  have e : trABC x y z = 0 := by
    rw [trace_cycle,← q]
    exact Costing.vanish H ⟨x,m⟩ p z
  rw [local_sum r.exact eq (fit x m) (fun i hi => by rw [away_iff.mp off i hi,mul_zero,zero_mul])] at e
  simpa only [ones,hit,one_mul] using e
end

-- TwinMatch
/-! Every word on the remaining positions gives the same four entries
as a test from the opposite slot. This transfers the common kernel. -/
section
variable {I : Type} [Fintype I] {H K : Space} {a b c : M →ₗ[F] (I → F)}
    {u : V} {P : Submodule F V} {T S J L Ω : Finset I} {x y z : M}

theorem match_zero (e : Exact a b c) (eq : L = Ω \ S)
    (oa : onSet Ω (a x)) (live : ∀ i : L, a x i = 1)
    {x' z' : M} (ox : x' ∈ away a S) (oz : z' ∈ away c S)
    (same : ∀ i : L, c z' i = a x' i)
    (cz : onSet Ω (c z)) (flat : (∀ i : L, c z i = 0) ∨ (∀ i : L, c z i = 1))
    (zero : trABC x y z' = 0) : trABC x' y z = 0 := by
  rw [local_sum e eq oa (fun i hi => by rw [away_iff.mp oz i hi,mul_zero])] at zero
  rw [trace_reverse,local_sum e.reverse eq (x:=transpose4 z) (y:=transpose4 y)
    (z:=transpose4 x') cz (fun i hi => mul_eq_zero_of_right _ (away_iff.mp ox i hi))]
  change (∑ i : L, c z i * b y i * a x' i) = 0
  rcases flat with q|q
  · simp [q]
  simp_rw [live,same] at zero
  simpa only [q] using zero

theorem keep (e : Exact a b c) (eq : L = Ω \ S)
    (fit : Fits a H Ω) (full : width H ≤ 1) (dim : finrank F H = 4)
    (fc : Fits c K Ω) (wk : width K = 4)
    (live : ∃ x ∈ H, ∀ i : L, a x i = 1)
    (flat : ∀ z ∈ K, (∀ i : L, c z i = 0) ∨ (∀ i : L, c z i = 1))
    (matched : ∀ x ∈ away a S, ∃ z ∈ away c S, ∀ i : L, c z i = a x i) :
    away a S ≤ H := by
  obtain ⟨m,hm,ones⟩ := live
  have inc : orth H ≤ orth (away a S) := by
    intro v hv
    apply mem_orth.mpr
    intro x hx
    obtain ⟨q,hq,h⟩ := matched _ hx
    have included : mv x v ∈ orth K := by
      apply mem_orth.mpr
      intro z hz
      ext i
      have null : trABC m (ruling (unit i) v) q = 0 := by
        rw [trace_ruling,mem_orth.mp hv _ hm]
        simp
      have val := match_zero e eq (fit _ hm) ones hx hq h (fc _ hz) (flat z hz) null
      rw [trace_ruling] at val
      have rm (k) : rowAction (unit i) z k = z i k := by
        change ∑ j, unit i j * z j k = _
        simp [unit]
      simp_rw [rm] at val
      simpa only [mv,Pi.zero_apply,mul_comm] using val
    have dead : orth K = ⊥ := Submodule.finrank_eq_zero.mp (by have := dims K;omega)
    rw [dead] at included
    exact included
  have sup : orth H ≤ orth (H ⊔ away a S) := by
    intro v hv
    apply mem_orth.mpr
    intro x hx
    obtain ⟨p,hp,q,hq,rfl⟩ := Submodule.mem_sup.mp hx
    ext i
    change ∑ j, (p i j + q i j) * v j = 0
    simp_rw [add_mul,sum_add_distrib]
    exact (show mv p v i + mv q v i = 0 by
      rw [mem_orth.mp hv _ hp,mem_orth.mp (inc hv) _ hq]; simp)
  have ds := Submodule.finrank_mono sup
  have := dims H
  have := dims (H ⊔ away a S)
  have := (rectangle (H ⊔ away a S)).trans (Nat.mul_le_mul_left _ (Eighteen.area _).2)
  have same : H = H ⊔ away a S := Submodule.eq_of_le_of_finrank_le le_sup_left (by omega)
  exact sup_eq_left.mp same.symm
end

-- TwinStop
/-! A common support of twenty-four for opposite rulings cannot
admit the weight-nine middle word. -/
section
variable {I : Type} [Fintype I] {H K : Space} {a b c : M →ₗ[F] (I → F)}
    {u : V} {P : Submodule F V} {T S J L Ω : Finset I} {x y z : M}

theorem stop (r : Ready a b c) (o : Ω.card = 24) (eq : L = Ω \ S) (sz : L.card = 4)
    (fit : Fits a H Ω) (w : width H ≤ 1) (dim : finrank F H = 4)
    (fc : Fits c K Ω) (h : height K ≤ 1) (dk : finrank F K = 4)
    (sub : part a S ≤ H) (d : finrank F (part a S) = 3)
    (sub' : part c S ≤ K) (d' : finrank F (part c S) = 3)
    (dc : finrank F (away c S) = 3) (da : 1 ≤ finrank F (away a S))
    (off : y ∈ away b S) (hit : ∀ i : L, b y i = 1) : False := by
  obtain ⟨x,m,live,_⟩ := constant r w dim o fit sub d (inside_fit a S) eq sz
  have ce := even r w fit sub d (inside_fit a S) eq m live off hit
  have p : finrank F (rev K) = 4 := (dim_rev _).trans dk
  have t : finrank F (rev (part c S)) = 3 := (dim_rev _).trans d'
  obtain ⟨q,mq,lq,flat⟩ := constant r.reverse h p o (fits_flip fc) (rev_mono sub')
    t (fits_flip (inside_fit c S)) eq sz
  have my : transpose4 y ∈ away (b.comp transpose4) S := off
  have ae := even r.reverse h (fits_flip fc) (rev_mono sub') t (fits_flip (inside_fit c S))
    eq mq lq my hit
  have equal (A : M) : ∃ z ∈ away c S, ∀ i : L, c z i = a A i := by
    have high : height H = 4 := by
      have := (rectangle H).trans (Nat.mul_le_mul_right _ w)
      have := (Eighteen.area H).2
      omega
    exact covers r.exact eq fit high sz dc ce (v:=fun i => a A i) (ae (transpose4 A))
  have wide : width K = 4 := by
    have := (rectangle K).trans (Nat.mul_le_mul_left _ h)
    have := (Eighteen.area K).1
    omega
  have inc := keep r.exact eq fit w dim fc wide ⟨x,m,live⟩
    (fun z hz => flat (transpose4 z) (rev_mem hz)) (fun x _ => equal x)
  apply no_four r.exact sz ce da
  intro z mz i ni
  by_cases e : i ∈ S
  · exact away_iff.mp mz i e
  exact fit _ (inc mz) i (fun p => ni (eq.symm ▸ mem_sdiff.mpr ⟨p,e⟩))
end

end Audit43.Binary.Eight.Early.PlaneRise.Wing.Twin
end

-- WingMeet
/-! A second message charges the labels on the positions newly added to a union. -/
noncomputable section
namespace Audit43.Binary.Eight.Early.PlaneRise
open Module Expansion Costing Twenty Nineteen Eighteen TwentyOne TwentyTwo TwentyThree Square Fixed
open scoped Classical
open Geo RowEnd Rect Finset WideGrowth ShortPlane Advance Weak Weak.Fifteen Boundary ShortFour Edge TableProof

variable {I : Type} [Fintype I] {H : Space} {a b c : M →ₗ[F] (I → F)}
    {u : V} {P : Submodule F V} {T S J : Finset I}

variable {X : Type} [AddCommGroup X] [Module F X] {f : X →ₗ[F] (I → F)} {L : Submodule F (I → F)}

open FullFive TableProof.Board

open FullThirtyThree

open Change

namespace Wing
variable {K L : Space} {U R W Ω : Finset I} {k : I}

theorem add_loss (g : Wing a b c u P S T H) (w : Joint b P S W) (J : Finset I) :
    loss a S (W \ J) + loss c (S ∪ J) (W \ J) ≤ (W \ J).card := by
  let f := project b (localBlock b P S W) (W \ J)
  let l := project a (away a S) (W \ J)
  let p := project c (away c (S ∪ J)) (W \ J)
  have act : ∀ i, ∃ x, f x i ≠ 0 := by
    intro i
    obtain ⟨x,m,n⟩ := w.active i (mem_sdiff.mp i.property).1
    exact ⟨⟨_,m⟩,n⟩
  apply le_trans (rank_pair f l p act ?_) (Fintype.card_coe _).le
  intro x y z
  let t (i : I) := b x.val i * a y.val i * c z.val i
  have k := local_cancel g.eq g.env.along.orthogonal x y z.val
  calc
    _ = ∑ i ∈ W \ J, t i := (sum_subtype _ (fun _ => Iff.rfl) t).symm
    _ = ∑ i ∈ W, t i := by
      apply sum_subset sdiff_subset
      intro i m no
      have inc := of_not_not fun v => no (mem_sdiff.mpr ⟨m,v⟩)
      unfold t
      rw [away_iff.mp z.property i (mem_union_right _ inc),mul_zero]
    _ = 0 := (sum_subtype _ (fun _ => Iff.rfl) t).trans k

theorem c_meet (g : Wing a b c u P S T H) {J W : Finset I}
    (j : Joint b P S J) (w : Joint b P S W) (d : J.card = 9)
    (total : (J ∪ W).card = 14) :
    1 ≤ finrank F (part c (T \ (J ∪ W))) := by
  have a3 := (g.env.joint_cap j d).1
  rw [part,compl_compl] at a3
  have z := g.env.ten
  have a6 := g.env.six
  obtain ⟨_,_,l,m⟩ := j.losses_of g.eq g.env.nz (on_actual g.env.supp)
    g.env.along.orthogonal g.env.dim (card_pos.mp (by omega))
  have y := g.add_loss w J
  have u := loss_eq c (S ∪ J) (W \ J)
  have h := loss_eq a S (W \ J)
  have card : (W \ J).card = 5 := by
    have p : J ∪ (W \ J) = J ∪ W := by ext; simp
    have q := card_union_of_disjoint (show Disjoint J (W \ J) from disjoint_sdiff_self_right)
    rw [p] at q
    omega
  have st : (S ∪ (W \ J))ᶜ ⊆ Sᶜ := compl_subset_compl.mpr subset_union_left
  have high := g.env.need28 st
  rw [part,compl_compl] at high
  have len : (S ∪ (W \ J))ᶜ.card = 25 := by
    have l := g.env.thirty
    rw [card_compl] at l
    rw [card_compl,card_union_of_disjoint (w.disjoint.mono_right sdiff_subset)]
    omega
  rw [show T \ (J ∪ W) = (S ∪ J ∪ (W \ J))ᶜ by rw [g.same];ext;simp,
    part,compl_compl]
  omega

end Wing

end Audit43.Binary.Eight.Early.PlaneRise
end

noncomputable section
namespace Audit43.Binary.Eight.Early.PlaneRise.Wing.Twin
open Module Expansion Costing Twenty Nineteen Eighteen TwentyOne TwentyTwo TwentyThree Square Fixed
open scoped Classical
open Geo RowEnd Finset WideGrowth
open TableProof TableProof.Board FullFive ShortPlane Advance
open ShortFour Weak Weak.Fifteen Boundary Edge

-- TwinAcross
/-! Each nine yields a triple in either slot on the twenty positions
left after completing the repeated pair. -/
section
variable {I : Type} [Fintype I] {H K : Space} {a b c : M →ₗ[F] (I → F)}
    {u : V} {P : Submodule F V} {T S J L Ω : Finset I} {x y z : M}

theorem row18 (r : Ready a b c) (fit : Fits a H S)
    (w : width H ≤ 1) (d : finrank F H = 3) : 18 ≤ S.card := by
  obtain ⟨v,nv,Q,q,h⟩ := row_rep H w (by omega)
  exact (triples18 r.exact.cycle.cycle r.n v nv).1 Q (q.trans d) S
    (fun y => fit _ (h y))

theorem other (r : Ready a b c) (fit : Fits c H S) (ht : height H ≤ 1)
    (dim : finrank F H = 3) (len : S.card = 20) (lim : finrank F (away b S) = 5) :
    1 ≤ finrank F (away a S) := by
  obtain ⟨v,nv,Q,q,h⟩ := row_rep (rev H) ht (by rw [dim_rev,dim]; decide)
  have dq := q.trans ((dim_rev _).trans dim)
  let A := ((c.comp transpose4).comp (ruling v)).domRestrict Q
  let R := univ.filter fun i => ∃ y, A y i ≠ 0
  have act : IsSupport A R := fun i => by simp [R]
  have sub : R ⊆ S := by
    intro i m
    obtain ⟨y,hy⟩ := (act i).mp m
    exact of_not_not fun no => hy (fits_flip fit _ (h y) i no)
  have lo := (triples18 r.exact.reverse.cycle.cycle r.n v nv).1 Q dq R (on_actual act)
  have e := ruling_neighbours r.exact.reverse.cycle.cycle nv (P:=Q) (by omega) act
  have y := (e.shorten sub).1
  rw [flip_dim,flip_dim] at y
  have := grow_off b sub
  omega

variable {U : Finset I}
theorem two_triples (g : Wing a b c u P S T H) (j : Joint b P S J)
    (d : J.card = 9) (f : J ⊆ U) (t : U ⊆ T) (cf : U.card = 10)
    (eqF : part a (T \ U) = part a (T \ J)) :
    finrank F (part a (T \ U)) = 3 ∧ width (part a (T \ U)) ≤ 1 ∧
      finrank F (part c (T \ U)) = 3 ∧ height (part c (T \ U)) ≤ 1 := by
  have tr : T \ J = (S ∪ J)ᶜ := by rw [g.same]; ext; simp
  obtain ⟨da,wa⟩ : finrank F (part a (T \ U)) = 3 ∧ width (part a (T \ U)) ≤ 1 :=
    by rw [eqF,tr]; exact g.env.joint_cap j d
  have n : (T \ U).card = 20 := by rw [card_sdiff_of_subset t,g.full,cf]
  have h := twenty_five g.eq.cycle.cycle g.n (inside_fit a (T \ U)) wa da.ge
  have ht : height (part c (T \ U)) ≤ 1 := by
    by_contra! high
    have := b_four g.env.toReady _ high (inside_fit c _) n.ge
    omega
  have many : 4 ≤ finrank F (part c (T \ J)) := by
    have a3 := (g.env.joint_cap j d).1
    rw [part,compl_compl] at a3
    have z := g.env.ten
    have a6 := g.env.six
    obtain ⟨_,_,l,m⟩ := j.losses_of g.eq g.env.nz (on_actual g.env.supp)
      g.env.along.orthogonal g.env.dim (card_pos.mp (by omega))
    rw [tr,part,compl_compl]
    omega
  have drop := grow_in c (sdiff_subset_sdiff (Subset.refl T) f)
  have sz : (T \ J).card = 21 := by rw [card_sdiff_of_subset (f.trans t),g.full,d]
  have cap := g.env.toReady.reverse.cycle.cycle.thin (fits_flip (inside_fit c (T \ U))) ht
  rw [dim_rev] at cap
  change 4 ≤ finrank F (part c (T \ U)) → _ at cap
  exact ⟨da,wa,by omega,ht⟩
end

-- TwinJoin
/-! Two ruling triples meeting nontrivially, with at most sixteen
shared positions, span one full ruling. -/
section
variable {I : Type} [Fintype I] {H K : Space} {a b c : M →ₗ[F] (I → F)}
    {u : V} {P : Submodule F V} {T S J L Ω : Finset I} {x y z : M}

theorem join (r : Ready a b c)
    (d : finrank F H = 3) (w : width H ≤ 1) (e : finrank F K = 3) (v : width K ≤ 1)
    (f : Fits a H S) (g : Fits a K T) (short : (S ∩ T).card ≤ 16)
    (p : 1 ≤ finrank F (H ⊓ K : Space)) :
    finrank F (H ⊔ K : Space) = 4 ∧ width (H ⊔ K) ≤ 1 ∧ Fits a (H ⊔ K) (S ∪ T) := by
  have differ : H ≠ K := by
    intro eq
    have fit : Fits a H (S ∩ T) := by
      intro x m i no
      by_cases h : i ∈ S
      · exact g _ (eq ▸ m) _ (fun y => no (mem_inter.mpr ⟨h,y⟩))
      exact f _ m _ h
    have := row18 r fit w d
    omega
  have lt : H < H ⊔ K := lt_of_le_not_ge le_sup_left (fun h => differ
    (Submodule.eq_of_le_of_finrank_le (le_sup_right.trans h) (by omega)).symm)
  have k := Submodule.finrank_lt_finrank_of_lt lt
  have q := (rectangle (H ⊓ K)).trans (Nat.mul_le_mul_left _ (Eighteen.area _).2)
  have m := dims (H ⊓ K)
  have left : orth (H ⊓ K) ≤ orth H := (Submodule.eq_of_le_of_finrank_le
    (orth_anti inf_le_left) (by have := dims H;omega)).ge
  have right : orth (H ⊓ K) ≤ orth K := (Submodule.eq_of_le_of_finrank_le
    (orth_anti inf_le_right) (by have := dims K;omega)).ge
  have ss : orth (H ⊓ K) ≤ orth (H ⊔ K) := by
    intro u hu
    apply mem_orth.mpr
    intro x hx
    obtain ⟨z,mz,y,my,rfl⟩ := Submodule.mem_sup.mp hx
    ext i
    change ∑ j, (z i j + y i j) * u j = 0
    simp_rw [add_mul,sum_add_distrib]
    exact (show mv z u i + mv y u i = 0 by
      rw [mem_orth.mp (left hu) _ mz,mem_orth.mp (right hu) _ my];simp)
  have k1 := Submodule.finrank_mono ss
  have l := width_mono (inf_le_left : H ⊓ K ≤ H)
  have := dims (H ⊔ K)
  have := (rectangle (H ⊔ K)).trans (Nat.mul_le_mul_left _ (Eighteen.area _).2)
  refine ⟨by omega,by omega,?_⟩
  intro x hx i m
  obtain ⟨z,mz,y,my,rfl⟩ := Submodule.mem_sup.mp hx
  rw [map_add,Pi.add_apply,f _ mz _ (fun h => m (mem_union_left _ h)),
    g _ my _ (fun h => m (mem_union_right _ h)),add_zero]

theorem column_join (r : Ready a b c)
    (d : finrank F H = 3) (w : height H ≤ 1) (e : finrank F K = 3) (v : height K ≤ 1)
    (f : Fits c H S) (g : Fits c K T) (short : (S ∩ T).card ≤ 16)
    (p : 1 ≤ finrank F (H ⊓ K : Space)) :
    finrank F (H ⊔ K : Space) = 4 ∧ height (H ⊔ K) ≤ 1 ∧ Fits c (H ⊔ K) (S ∪ T) := by
  have low := Submodule.finrank_mono (le_inf (rev_mono (inf_le_left : H ⊓ K ≤ H))
    (rev_mono inf_le_right))
  rw [dim_rev] at low
  have eq : rev (H ⊔ K) = rev H ⊔ rev K := Submodule.map_sup _ _ _
  obtain ⟨size,width,fit⟩ := join r.reverse ((dim_rev H).trans d) w
    ((dim_rev K).trans e) v (fits_flip f) (fits_flip g) short (p.trans low)
  rw [← eq] at size width fit
  rw [dim_rev] at size
  exact ⟨size,width,fun x hx => fit _ (rev_mem hx)⟩
end

end Audit43.Binary.Eight.Early.PlaneRise.Wing.Twin
end

-- TwinEnd
/-! Exclusion of two weight-nine messages in the overlap case. -/
noncomputable section
namespace Audit43.Binary.Eight.Early.PlaneRise.Wing
open Module Expansion Costing Twenty Nineteen Eighteen TwentyOne TwentyTwo TwentyThree Square Fixed
open scoped Classical
open Geo RowEnd Finset WideGrowth
open TableProof TableProof.Board FullFive ShortPlane Advance
open ShortFour Weak Weak.Fifteen Boundary Edge

variable {I : Type} [Fintype I] {H K : Space} {a b c : M →ₗ[F] (I → F)}
    {u : V} {P : Submodule F V} {T S J L Ω : Finset I} {x y z : M}

variable {W U R : Finset I}

theorem overlap (g : Wing a b c u P S T H)
    (j : Joint b P S J) (w : Joint b P S W)
    (d : J.card = 9) (e : W.card = 9)
    (f : J ⊆ U) (g' : W ⊆ R) (t : U ⊆ T) (r : R ⊆ T)
    (cf : U.card = 10) (cg : R.card = 10) (o : (U ∩ R).card = 6)
    (x : U ∪ R = J ∪ W)
    (eqF : part a (T \ U) = part a (T \ J)) (eqG : part a (T \ R) = part a (T \ W))
    (q : (U \ R) ⊆ J)
    (jl : ∃ m ∈ intoP P, ∀ i, i ∈ J ↔ i ∉ S ∧ b m i ≠ 0) : False := by
  let A := T \ U
  let B := T \ R
  let O := A ∪ B
  have total : (J ∪ W).card = 14 := by
    rw [← x];have := card_union_add_card_inter U R;omega
  have both : A ∩ B = T \ (J ∪ W) := by rw [← x];ext;simp [A,B];tauto
  have short : (A ∩ B).card ≤ 16 := by
    rw [both,card_sdiff_of_subset (union_subset (f.trans t) (g'.trans r)),g.full,total]
  have eq : O = T \ (U ∩ R) := by ext;simp [O,A,B];tauto
  have size : O.card = 24 := by
    rw [eq,card_sdiff_of_subset (inter_subset_left.trans t),g.full,o]
  have st : O ⊆ T := eq.le.trans sdiff_subset
  have sz : A.card = 20 := by rw [show A = T \ U from rfl,card_sdiff_of_subset t,g.full,cf]
  have sub : O ∩ U ⊆ J := by
    intro i mi
    obtain ⟨h,k⟩ := mem_inter.mp mi
    exact q (mem_sdiff.mpr ⟨k,fun m => (mem_sdiff.mp (eq.le h)).2 (mem_inter.mpr ⟨k,m⟩)⟩)
  obtain ⟨ha,wa,hc,wc⟩ := Twin.two_triples g j d f t cf eqF
  obtain ⟨ha',wa',hc',wc'⟩ := Twin.two_triples g w e g' r cg eqG
  have hi : finrank F (part a O) ≤ 4 := by have := g.env.need28 (st.trans g.sub);omega
  have inc : part a A ⊔ part a B ≤ part a O :=
    sup_le (part_le a subset_union_left) (part_le a subset_union_right)
  have ma : 1 ≤ finrank F (part a A ⊓ part a B : Space) := by
    have := (Submodule.finrank_mono inc).trans hi
    have := Submodule.finrank_sup_add_finrank_inf_eq (part a A) (part a B)
    change finrank F (part a A) = 3 at ha
    change finrank F (part a B) = 3 at ha'
    omega
  obtain ⟨dim,width,_⟩ := Twin.join g.env.toReady ha wa ha' wa'
    (inside_fit a A) (inside_fit a B) short ma
  have same := Submodule.eq_of_le_of_finrank_le inc (hi.trans_eq dim.symm)
  rw [same] at width dim
  have z := g.c_meet j w d total
  rw [← both] at z
  have mc := z.trans (Submodule.finrank_mono (le_inf (part_le c inter_subset_left)
    (part_le c inter_subset_right)))
  obtain ⟨dk,ht,fit⟩ := Twin.column_join g.env.toReady hc wc hc' wc'
    (inside_fit c A) (inside_fit c B) short mc
  obtain ⟨_,db,dc⟩ := g.first_actual j d f t cf eqF (Ω:=O)
    subset_union_left st sub size width dim
  have da := Twin.other g.env.toReady (inside_fit c A) wc hc sz db
  obtain ⟨v,_,mv⟩ := jl
  have off : v ∈ away b A := by
    apply away_iff.mpr
    intro i m
    obtain ⟨p,k⟩ := mem_sdiff.mp m
    exact of_not_not (fun h => k (f ((mv i).mpr ⟨mem_compl.mp (g.sub p),h⟩)))
  have hit : ∀ i : ↥(O \ A), b v i = 1 := by
    intro i
    obtain ⟨p,k⟩ := mem_sdiff.mp i.property
    have iu : i.val ∈ U := of_not_not (fun h => k (mem_sdiff.mpr ⟨st p,h⟩))
    exact (binary_scalar _).resolve_left ((mv _).mp (sub (mem_inter.mpr ⟨p,iu⟩))).2
  have four : (O \ A).card = 4 := by rw [card_sdiff_of_subset (show A ⊆ O from subset_union_left),size,sz]
  exact Twin.stop g.env.toReady size rfl four (inside_fit a O) width dim fit ht dk
    (part_le a subset_union_left) ha le_sup_left hc dc da off hit

end Audit43.Binary.Eight.Early.PlaneRise.Wing
end

noncomputable section
namespace Audit43.Binary.Eight.Early.PlaneRise.Wing.Twin
open Module Expansion Costing Twenty Nineteen Eighteen TwentyOne TwentyTwo TwentyThree Square Fixed
open scoped Classical
open Geo RowEnd Finset WideGrowth
open TableProof TableProof.Board FullFive ShortPlane Advance
open ShortFour Weak Weak.Fifteen Boundary Edge Change

-- TwinFresh
/-! With eight distinct labels, the two classes of size three
would have to be disjoint projective lines in a rank-three set. -/
section
variable {I : Type} [Fintype I] {H K : Space} {a b c : M →ₗ[F] (I → F)}
    {u : V} {P : Submodule F V} {T S J L Ω : Finset I} {x y z : M}

variable {h : H →ₗ[F] (I → F)} {D : Submodule F (I → F)}
    {e : Change h} {s p q r : Finset I}

theorem disjoint (B : LastList.Types h e D s 5 p q r)
    (act : Active h) (ort : ∀ z (d : D) y, tri (h z) d.val (c y) = 0)
    (fresh : Fresh h s) (sizep : p.card = 2) (u : q.card = 3) (v : r.card = 3) :
    6 ≤ e.spent c s := by
  have pq := B.price ort
  have qr := B.rotate.price ort
  have rp := B.rotate.rotate.price ort
  have low {A X C : Finset I} (t : LastList.Types h e D s 5 A X C) :
      2 ≤ readRank h A ∧ 3 ≤ readRank h (A ∪ X) := by
    have f := fresh.sub (show A ∪ X ⊆ s by rw [← t.joined];exact subset_union_left)
    have m := f.count act
    have n := (f.sub subset_union_left).count act
    rw [card_union_of_disjoint t.ab] at m
    have := t.pq
    have a : 2 ≤ A.card := by
      have size {X Y Z : Finset I} (u : LastList.Types h e D s 5 X Y Z) :
          s.card = X.card + Y.card + Z.card := by
        rw [← u.joined,card_union_of_disjoint (disjoint_union_left.mpr ⟨u.ac,u.bc⟩),
          card_union_of_disjoint u.ab]
      have a := size t
      have b := size B
      have := t.rp
      have := t.qr
      omega
    exact ⟨(Nat.log2_lt (by decide : 2 ≠ 0)).mpr (by omega),
      (Nat.log2_lt (by decide : 5 ≠ 0)).mpr (by omega)⟩
  obtain ⟨lp,lpq⟩ := low B
  obtain ⟨lq,lqr⟩ := low B.rotate
  obtain ⟨lr,lrp⟩ := low B.rotate.rotate
  by_contra! bad
  have f := fresh.sub (show q ∪ r ⊆ s by rw [← B.rotate.joined];exact subset_union_left)
  have := f.separated act B.bc
    (by rw [u,show readRank h q = 2 by omega];decide)
    (by rw [v,show readRank h r = 2 by omega];decide)
  omega
end

-- TwinClose
/-! A nine among fourteen positions on seven labels can be enlarged
to ten without changing its kernel. -/
section
variable {I : Type} [Fintype I] {H K : Space} {a b c : M →ₗ[F] (I → F)}
    {u : V} {P : Submodule F V} {T S J L Ω : Finset I} {x y z : M}

variable {D X : Finset T} {W : Finset I}

theorem max_two (g : Wing a b c u P S T H) (U : Finset T) :
    (clusters a H T U).card ≤ 2 * U.card := by
  have h := (original_size U g.copies).2
  rw [g.full,original,card_image_of_injective _ Subtype.val_injective] at h
  omega

theorem extend_nine (g : Wing a b c u P S T H)
    (seven : D.card = 7) (dj : J.card = 9) (jw : J ⊆ W)
    (total : W.card = 14) (cover : W ⊆ original a H T D) :
    ∃ U : Finset I, J ⊆ U ∧ U ⊆ W ∧ U.card = 10 ∧
      part a (T \ U) = part a (T \ J) := by
  let E := D.filter fun i => ∃ k : T, k.val ∈ J ∧ Same (front a H T) i k
  have ed : E ⊆ D := filter_subset _ _
  have pass (i : I) (m : i ∈ W) : ∃ k : T, k.val = i ∧
      ∃ j ∈ D, Same (front a H T) j k := by
    obtain ⟨k,hk,rfl⟩ := mem_image.mp (cover m)
    obtain ⟨j,mj,s⟩ := mem_biUnion.mp hk
    exact ⟨k,rfl,j,mj,(mem_filter.mp s).2⟩
  have d : 5 ≤ E.card := by
    have sub : J ⊆ original a H T E := by
      intro i hi
      obtain ⟨k,rfl,j,mj,s⟩ := pass i (jw hi)
      exact mem_image.mpr ⟨k,mem_biUnion.mpr ⟨j,mem_filter.mpr ⟨mj,k,hi,s⟩,
        mem_filter.mpr ⟨mem_univ _,s⟩⟩,rfl⟩
    have l := (card_le_card sub).trans (original_size E g.copies).2
    rw [g.full] at l
    omega
  have hit : ∃ k : T, k.val ∈ W \ J ∧ ∃ i : T, i.val ∈ J ∧ Same (front a H T) k i := by
    by_contra! bad
    have sub : W \ J ⊆ original a H T (D \ E) := by
      intro i hi
      obtain ⟨k,rfl,j,mj,s⟩ := pass i (mem_sdiff.mp hi).1
      have out : j ∉ E := by
        intro e
        obtain ⟨l,m,t⟩ := (mem_filter.mp e).2
        exact bad k hi l m (fun z => (s z).symm.trans (t z))
      exact mem_image.mpr ⟨k,mem_biUnion.mpr ⟨j,mem_sdiff.mpr ⟨mj,out⟩,
        mem_filter.mpr ⟨mem_univ _,s⟩⟩,rfl⟩
    have l := (card_le_card sub).trans (original_size (D \ E) g.copies).2
    rw [g.full,card_sdiff_of_subset ed,card_sdiff_of_subset jw] at l
    omega
  obtain ⟨k,mk,i,mi,same⟩ := hit
  obtain ⟨win,nj⟩ := mem_sdiff.mp mk
  refine ⟨insert k.val J,subset_insert _ _,insert_subset win jw,by
    rw [card_insert_of_notMem nj,dj],le_antisymm
    (part_le a (sdiff_subset_sdiff (Subset.refl _) (subset_insert _ _))) ?_⟩
  apply in_short
  intro y my j nj'
  have sub : part a (T \ J) ≤ H := by rw [g.all];exact part_le a sdiff_subset
  by_cases eq : j = k.val
  · subst j
    exact (same ⟨y,sub my⟩).trans
      (inside_fit a (T \ J) y my i.val (fun m => (mem_sdiff.mp m).2 mi))
  apply inside_fit a (T \ J) y my j
  intro m
  exact nj' (mem_sdiff.mpr ⟨(mem_sdiff.mp m).1,
    fun e => (mem_insert.mp e).elim eq (mem_sdiff.mp m).2⟩)
end

-- TwinNines
/-! Two independent original words on at most seven labels yield a pair of nines. -/
section
variable {I : Type} [Fintype I] {H K : Space} {a b c : M →ₗ[F] (I → F)}
    {u : V} {P : Submodule F V} {T S J L Ω : Finset I} {x y z : M}

local instance (priority := high) (T : Finset I) : DecidableEq T := fun a b => Classical.propDecidable (a = b)

theorem nines (g : Wing a b c u P S T H)
    {D : Finset T} (seven : D.card = 7) {x y : T → F}
    (mx : x ∈ echoes b H T) (my : y ∈ echoes b H T)
    (nx : x ≠ 0) (ny : y ≠ 0) (nz : x + y ≠ 0)
    (sx : Wing.hits x ⊆ clusters a H T D) (sy : Wing.hits y ⊆ clusters a H T D) :
    ∃ x ∈ echoes b H T, ∃ y ∈ echoes b H T, (Wing.hits x).card = 9 ∧ (Wing.hits y).card = 9 ∧
      (Wing.hits x ∪ Wing.hits y).card = 14 ∧ Wing.hits x ∪ Wing.hits y ⊆ clusters a H T D := by
  have mz := (echoes b H T).add_mem mx my
  have sz : Wing.hits (x+y) ⊆ clusters a H T D := by
    intro i mi
    by_contra no
    have ix := mt (@sx i) no
    have iy := mt (@sy i) no
    simp only [mem_hits,ne_eq,not_not] at ix iy
    simp [ix,iy] at mi
  have x9 := g.distance9 mx nx
  have y9 := g.distance9 my ny
  have z9 := g.distance9 mz nz
  have z := hits_sum x y
  have t := (card_le_card (union_subset sx sy)).trans (max_two g D)
  by_cases q : (Wing.hits (x+y)).card = 9
  · by_cases v : (Wing.hits x).card = 9
    · refine ⟨_,mx,_,mz,v,q,?_,union_subset sx sz⟩
      have r := hits_sum x (x+y)
      rw [← add_assoc,twice,zero_add] at r
      omega
    refine ⟨_,my,_,mz,by omega,q,?_,union_subset sy sz⟩
    have r := hits_sum y (x+y)
    rw [add_comm x y,← add_assoc,twice,zero_add,add_comm y x] at r
    omega
  exact ⟨_,mx,_,my,by omega,by omega,by omega,union_subset sx sy⟩

theorem repeat_no (g : Wing a b c u P S T H)
    {D : Finset T} (seven : D.card = 7) {x y : T → F}
    (mx : x ∈ echoes b H T) (my : y ∈ echoes b H T)
    (dx : (Wing.hits x).card = 9) (dy : (Wing.hits y).card = 9)
    (dxy : (Wing.hits x ∪ Wing.hits y).card = 14) (sub : Wing.hits x ∪ Wing.hits y ⊆ clusters a H T D) : False := by
  let J := (Wing.hits x).image Subtype.val
  let W := (Wing.hits y).image Subtype.val
  have dj : J.card = 9 := (card_image_of_injective _ Subtype.val_injective).trans dx
  have dw : W.card = 9 := (card_image_of_injective _ Subtype.val_injective).trans dy
  have dm : (J ∪ W).card = 14 := by
    rw [← image_union,card_image_of_injective _ Subtype.val_injective,dxy]
  have cover : J ∪ W ⊆ original a H T D := by
    rw [← image_union]
    exact Finset.image_subset_image sub
  have mt : J ∪ W ⊆ T := by
    rw [← image_union]
    intro i hi
    obtain ⟨k,_,rfl⟩ := mem_image.mp hi
    exact k.property
  obtain ⟨U,f,t,cf,lf⟩ := extend_nine g seven dj subset_union_left dm cover
  obtain ⟨R,k,r,ck,lk⟩ := extend_nine g seven dw subset_union_right dm cover
  have total : U ∪ R = J ∪ W := Subset.antisymm (union_subset t r) (union_subset_union f k)
  have inter : (U ∩ R).card = 6 := by
    have m := card_union_add_card_inter U R
    rw [total] at m
    omega
  refine g.overlap (g.nine_support mx) (g.nine_support my) dj dw f k
    (t.trans mt) (r.trans mt) cf ck inter total lf lk ?_ ?_
  · intro i hi
    obtain ⟨h,n⟩ := mem_sdiff.mp hi
    exact (mem_union.mp (t h)).resolve_right (fun e => n (k e))
  obtain ⟨v,rfl⟩ := mx
  let w := pack H v
  have inc : w ∈ intoP P := by
    rw [← g.env.packed g.away_eq.le g.width]
    exact LinearMap.mem_range_self _ _
  refine ⟨w,inc,fun i => ?_⟩
  constructor
  · intro h
    obtain ⟨k,mk,rfl⟩ := mem_image.mp h
    exact ⟨mem_compl.mp (g.sub k.property),(mem_hits (i:=k)).mp mk⟩
  rintro ⟨mi,hi⟩
  exact mem_image.mpr ⟨⟨i,by rw [g.same];exact mem_compl.mpr mi⟩,mem_hits.mpr hi,rfl⟩
end

-- TwinRepeat
/-! In the repeated-label case the original words are covered by seven classes. -/
section
variable {I : Type} [Fintype I] {H K : Space} {a b c : M →ₗ[F] (I → F)}
    {u : V} {P : Submodule F V} {T S J L Ω : Finset I} {x y z : M}

omit [Fintype I] in
theorem cover (e : Change (front a H T)) {s : Finset T} (d : s.card = 8)
    (rep : ¬ Fresh (front a H T) s) :
    ∃ D : Finset T, D.card = 7 ∧
     ∀ x : T → F, hit ∅ (e.f x) ⊆ s → Wing.hits x ⊆ clusters a H T D := by
  unfold Fresh at rep
  push Not at rep
  obtain ⟨i,j,mi,mj,eq,ne⟩ := rep
  refine ⟨s.erase i,by rw [card_erase_of_mem mi,d],?_⟩
  intro x sx k mk
  obtain ⟨l,same,nz⟩ := e.left x k (mem_hits.mp mk)
  have ml : l ∈ s := sx (Change.has.mpr ⟨notMem_empty _,nz⟩)
  apply mem_biUnion.mpr
  by_cases li : l = i
  · subst l
    exact ⟨j,mem_erase.mpr ⟨Ne.symm ne,mj⟩,mem_filter.mpr ⟨mem_univ _,
      fun z => ((same z).trans (eq z)).symm⟩⟩
  exact ⟨l,mem_erase.mpr ⟨li,ml⟩,mem_filter.mpr ⟨mem_univ _,fun z => (same z).symm⟩⟩

local instance (priority := high) (T : Finset I) : DecidableEq T := fun a b => Classical.propDecidable (a = b)

theorem twins (g : Wing a b c u P S T H) {e : Change (front a H T)}
    {s p q r : Finset T}
    (B : LastList.Types (front a H T) e (echoes b H T) s 5 p q r)
    (size : p.card + q.card = 5) (three : r.card = 3)
    (rep : ¬ Fresh (front a H T) s) : False := by
  have d : s.card = 8 := by
    rw [← B.joined,card_union_of_disjoint (disjoint_union_left.mpr ⟨B.ac,B.bc⟩),
      card_union_of_disjoint B.ab,size,three]
  obtain ⟨D,seven,sub⟩ := cover e d rep
  obtain ⟨x,mx,lx⟩ := B.x
  obtain ⟨y,my,ly⟩ := B.y
  have sx := sub x (by rw [lx,← B.joined];exact subset_union_left)
  have sy := sub y (by rw [ly,← B.joined,union_assoc];exact subset_union_right)
  have := B.rp
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < p.card by omega)
  obtain ⟨j,hj⟩ := card_pos.mp (show 0 < r.card by omega)
  have atx := (Change.has.mp (show i ∈ hit ∅ (e.f x) by rw [lx];exact mem_union_left _ hi)).2
  have aty := (Change.has.mp (show j ∈ hit ∅ (e.f y) by rw [ly];exact mem_union_right _ hj)).2
  have nx : x ≠ 0 := by intro h;rw [h,map_zero] at atx;exact atx rfl
  have ny : y ≠ 0 := by intro h;rw [h,map_zero] at aty;exact aty rfl
  have nz : x+y ≠ 0 := by
    intro h
    have eq := (Square.add_zero_iff x y).mp h
    rw [eq] at lx
    have h := mem_union_left q hi
    rw [← lx,ly] at h
    exact disjoint_left.mp (disjoint_union_right.mpr ⟨B.ab,B.ac⟩) hi h
  obtain ⟨_,m,_,l,u,v,f,w⟩ := nines g seven mx my nx ny nz sx sy
  exact repeat_no g seven m l u v f w
end

end Audit43.Binary.Eight.Early.PlaneRise.Wing.Twin
end

-- TwinCharge
/-! The first two gains five and three always spend at least six. -/
noncomputable section
namespace Audit43.Binary.Eight.Early.PlaneRise.Wing
open Module Expansion Costing Twenty Nineteen Eighteen TwentyOne TwentyTwo TwentyThree Square Fixed
open scoped Classical
open Geo RowEnd Finset WideGrowth
open TableProof TableProof.Board FullFive ShortPlane Advance
open ShortFour Weak Weak.Fifteen Boundary Edge Change

variable {I : Type} [Fintype I] {H K : Space} {a b c : M →ₗ[F] (I → F)}
    {u : V} {P : Submodule F V} {T S J L Ω : Finset I} {x y z : M}

theorem five_three (g : Wing a b c u P S T H) (e : Change (front a H T)) {s p q r : Finset T}
    (B : LastList.Types (front a H T) e (echoes b H T) s 5 p q r)
    (size : p.card + q.card = 5) (three : r.card = 3)
    (_low : LowerStep e (echoes b H T) ∅ 5)
    (_fp : Fresh (front a H T) (p ∪ q)) (_fr : Fresh (front a H T) r) :
    6 ≤ e.spent ((readAt T).comp c) s := by
  by_cases fresh : Fresh (front a H T) s
  · have lo := B.qr
    have hi := B.rp
    by_cases d : p.card = 2
    · exact Twin.disjoint B g.act g.ort fresh d (by omega) three
    exact Twin.disjoint B.rotate g.act g.ort fresh (by omega) three (by omega)
  exact (Twin.twins g B size three fresh).elim

end Audit43.Binary.Eight.Early.PlaneRise.Wing
end

noncomputable section
namespace Audit43.Binary.Eight.Early.PlaneRise
open Module Expansion Costing Twenty Nineteen Eighteen TwentyOne TwentyTwo TwentyThree Square Fixed
open scoped Classical
open Geo RowEnd Rect Finset WideGrowth ShortPlane Advance Weak Weak.Fifteen Boundary ShortFour Edge TableProof

-- WingInitial
/-! Length constraints on the initial six-dimensional code. -/
section
variable {I : Type} [Fintype I] {H : Space} {a b c : M →ₗ[F] (I → F)}
    {u : V} {P : Submodule F V} {T S J : Finset I}

variable {X : Type} [AddCommGroup X] [Module F X] {f : X →ₗ[F] (I → F)} {L : Submodule F (I → F)}

open FullFive TableProof.Board

open FullThirtyThree

open Change

namespace Wing
theorem puncture {X : Type} [AddCommGroup X] [Module F X] [FiniteDimensional F X]
    {R : X →ₗ[F] (I → F)} (k : 6 ≤ finrank F X) (n : Fintype.card I ≤ 14)
    (d : ∀ x, x ≠ 0 → 6 ≤ mass (R x)) : False := by
  by_cases lo : Fintype.card I ≤ 13
  · exact Forbidden.impossible Forbidden.thirteen k lo (R:=R) (fun x m => le_trans (by decide) (d x m))
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card I by omega)
  let T := univ.erase i
  apply Forbidden.impossible Forbidden.thirteen (R:=(readAt T).comp R) k (by
    rw [Fintype.card_coe,show T = univ.erase i from rfl,card_erase_of_mem (mem_univ i),card_univ]
    omega)
  intro x nx
  have y := sum_erase_add _ (fun j => TwentyThree.one (R x j)) (mem_univ i)
  have l : TwentyThree.one (R x i) ≤ 1 := by unfold TwentyThree.one; split <;> decide
  have z := d x nx
  unfold mass at z ⊢
  change 5 ≤ ∑ i : T, TwentyThree.one (R x i)
  rw [← sum_subtype T (fun _ => Iff.rfl) (fun j => TwentyThree.one (R x j))]
  unfold T
  omega
variable {h : H →ₗ[F] (I → F)} {D : Submodule F (I → F)} {m : ℕ}
theorem enough {e : Change h} (init : LowerStep e D ∅ m) (a : 5 ≤ m)
    (d : finrank F D = 6) : Need e D ∅ (length m) := by
  unfold length
  split
  · rename_i high
    intro g fix T sub all
    have low : LowerStep g D ∅ m := fun e k => init e (fix.trans k)
    have bot : g.inside D ∅ = ⊥ := by
      apply le_bot_iff.mp
      intro x m
      apply g.f.injective
      rw [map_zero]
      exact funext fun i => (inside_iff.mp m).2 i (notMem_empty _)
    obtain ⟨K,dim,dist⟩ := segment g low sub
    rw [bot,finrank_bot] at dim
    by_contra! small
    exact puncture (R:=K.subtype) (by omega)
      (by rw [Fintype.card_coe,card_sdiff_of_subset sub,card_empty];omega)
      (fun x n => high.trans (dist x n))
  exact Double.enough (fun f fix x mx nx => a.trans (init f fix x mx nx)) d
end Wing
end

-- WingPlay
/-! Two chosen messages, followed by the four remaining shortest steps. -/
section
variable {I : Type} [Fintype I] {H : Space} {a b c : M →ₗ[F] (I → F)}
    {u : V} {P : Submodule F V} {T S J : Finset I}

variable {X : Type} [AddCommGroup X] [Module F X] {f : X →ₗ[F] (I → F)} {L : Submodule F (I → F)}

open FullFive TableProof.Board

open FullThirtyThree

open Change

namespace Wing
variable {h : H →ₗ[F] (I → F)} {D : Submodule F (I → F)}

def Earned (h : H →ₗ[F] (I → F)) (c : M →ₗ[F] (I → F)) (D : Submodule F (I → F)) : Prop :=
  ∀ (e : Change h) (A V : Finset I) (x y : I → F), x ∈ D → y ∈ D →
    A = ∅ ∪ hit ∅ (e.f x) → V = hit A (e.f y) →
    LowerStep e D ∅ A.card → LowerStep e D A V.card →
    5 ≤ A.card → 0 < V.card →
    A.card.log2+1 ≤ e.spent c A ∧ pay A.card V.card ≤ e.spent c (A ∪ V)

theorem play_from {t : Test} {guard : ℕ → Test.Guard} (ff : Run t h c D)
    (len : t.positions = 30) (rk : t.relations = 6)
    (block : ∀ m (j : Change h), LowerStep j D ∅ m → Run.Blocked t h c D (guard m))
    (ck : ∀ d v : Fin 31, 5 ≤ d.val → d.val ≤ 2*v.val → d.val+v.val ≤ 30 →
      finish t (guard d.val) d.val v.val = true)
    (paid : Earned h c D) (start : LowerStep (Change.start h) D ∅ 5) : False := by
  have bot : (Change.start h).inside D ∅ = ⊥ := by
    apply le_bot_iff.mp
    intro x m
    exact show x = 0 from funext fun i => (inside_iff.mp m).2 i (notMem_empty _)
  have num : finrank F D = 6 := ff.rk.trans rk
  obtain ⟨e,l,x,mx,nx,first⟩ := pick (e:=Change.start h) (s:=∅) (D:=D)
    (by rw [bot,finrank_bot,num];decide)
  let A := ∅ ∪ hit ∅ (e.f x)
  have sz : (hit ∅ (e.f x)).card = A.card := by simp [A]
  have big := (start _ l _ mx nx).trans_eq sz
  have a : finrank F (e.inside D A) = 1 := by
    unfold A
    rw [increase mx nx first,l.inside,bot,finrank_bot]
  obtain ⟨j,fj,y,my,ny,second⟩ := pick (e:=e) (s:=A) (D:=D) (by omega)
  let V := hit A (j.f y)
  have eq : A = ∅ ∪ hit ∅ (j.f x) := by rw [fj.all (covered _ _)]
  have lo : LowerStep j D ∅ A.card := by
    rw [← sz]
    exact fun g fix => first g ((fj.smaller (empty_subset _)).trans fix)
  have pos : 0 < V.card := grows.mpr ny
  obtain ⟨p,r⟩ := paid j A V x y mx my eq rfl lo second big pos
  have sum : (A ∪ V).card = A.card + V.card := card_union_of_disjoint (hit_disjoint _ _)
  have cnt : finrank F (j.inside D A) = 1 := by rwa [fj.inside]
  have total : finrank F (j.inside D (A ∪ V)) + 4 = finrank F D := by
    unfold V
    rw [increase my ny second,cnt,num]
  have u := (Change.residual mx first) _ fj _ my ny
  rw [sz] at u
  change (A.card + 1)/2 ≤ V.card at u
  have empty : finrank F (j.inside D ∅) + (5+1) = finrank F D := by
    rw [(fj.smaller (empty_subset _)).inside,l.inside,bot,finrank_bot,num]
  have need : Need j D A (length A.card) :=
    (enough lo big num).next (Fix.refl _ _) lo empty (empty_subset _)
  have ready : Reached (Change.start h) D ∅ := fun i m => (notMem_empty _ m).elim
  have re := (ready.next l mx first).next fj my second
  have hi := card_le_univ (A ∪ V)
  rw [ff.len,len,sum] at hi
  have ok := ck ⟨A.card,by omega⟩ ⟨V.card,by omega⟩ big (by dsimp;omega) hi
  exact ff.late_walk (block _ _ lo) 4 j (A ∪ V) (pay A.card V.card) V.card (A.card.log2+1)
    ((V.card+1)/2) (required 4 A.card V.card (length A.card)) total r
    (fun _ => ⟨A,y,my,second,rfl,rfl,p⟩)
    (need.next (Fix.refl _ _) second (k:=4) (by omega) subset_union_left)
    (Change.residual my second) re (by rw [sum];exact ok)

end Wing
end

-- WingAccount
/-! An invertible change cannot introduce a new group into a word. -/
section
variable {I : Type} [Fintype I] {H : Space} {a b c : M →ₗ[F] (I → F)}
    {u : V} {P : Submodule F V} {T S J : Finset I}

variable {X : Type} [AddCommGroup X] [Module F X] {f : X →ₗ[F] (I → F)} {L : Submodule F (I → F)}

open FullFive TableProof.Board

open FullThirtyThree

open Change

namespace Wing
variable {K L : Space} {U R W Ω : Finset I} {k : I}

variable {h : H →ₗ[F] (I → F)} {i j : I} {d : I → F}

theorem old_label (e : Change h) (nz : e.f d i ≠ 0) :
    ∃ j, Same h i j ∧ d j ≠ 0 := by
  let X := {x : I → F // ∀ j, Same h i j → x j = 0}
  let f : X → X := fun x => ⟨e.f.symm x.val,by
    intro j sj
    by_contra ne
    obtain ⟨k,t,n⟩ := e.left _ j ne
    rw [LinearEquiv.apply_symm_apply] at n
    exact n (x.property k (fun z => (sj z).trans (t z)))⟩
  have inj : Function.Injective f :=
    fun _ _ eq => Subtype.ext (e.f.symm.injective (congrArg Subtype.val eq))
  by_contra! no
  obtain ⟨x,eq⟩ := Finite.surjective_of_injective inj ⟨d,no⟩
  have eq' : e.f.symm x.val = d := congrArg Subtype.val eq
  rw [← eq',LinearEquiv.apply_symm_apply] at nz
  exact nz (x.property i (fun _ => rfl))

def outside (T U : Finset I) := univ.filter fun i : T => i.val ∉ U

omit [Fintype I] in
theorem outside_size (sub : U ⊆ T) : (outside T U).card + U.card = T.card := by
  have eq : (outside T U).image Subtype.val = T \ U := by
    ext i
    constructor
    · intro m
      obtain ⟨x,h,rfl⟩ := mem_image.mp m
      exact mem_sdiff.mpr ⟨x.property,(mem_filter.mp h).2⟩
    intro m
    obtain ⟨x,h⟩ := mem_sdiff.mp m
    exact mem_image.mpr ⟨⟨i,x⟩,mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩
  have z := congrArg Finset.card eq
  rw [card_image_of_injective _ Subtype.val_injective,card_sdiff_of_subset sub] at z
  have := card_le_card sub
  omega

theorem account (g : Wing a b c u P S T H) (e : Change (front a H T))
    (act : IsSupport (a.domRestrict K) U) (le : K ≤ H) :
    (project b (intoP P ⊓ away b U) T).range ≤ e.inside (echoes b H T) (outside T U) := by
  rintro _ ⟨x,rfl⟩
  apply inside_iff.mpr
  constructor
  · have m := (g.env.packed g.away_eq.le g.width).ge x.property.1
    obtain ⟨p,hp⟩ := m
    exact ⟨p,by change readAt T (b (pack H p)) = readAt T (b x.val);rw [hp]⟩
  intro i mi
  by_contra ne
  obtain ⟨j,s,n⟩ := old_label e ne
  have u : i.val ∈ U := of_not_not fun q => mi (mem_filter.mpr ⟨mem_univ _,q⟩)
  obtain ⟨y,hy⟩ := (act i).mp u
  have v : j.val ∈ U := (act j).mpr ⟨y,fun p => hy ((s ⟨_,le y.property⟩).trans p)⟩
  exact n (away_iff.mp x.property.2 j v)

end Wing
end

-- WingBank
/-! Count surviving messages on the complement of a support, before and after any changes within groups. -/
section
variable {I : Type} [Fintype I] {H : Space} {a b c : M →ₗ[F] (I → F)}
    {u : V} {P : Submodule F V} {T S J : Finset I}

variable {X : Type} [AddCommGroup X] [Module F X] {f : X →ₗ[F] (I → F)} {L : Submodule F (I → F)}

open FullFive TableProof.Board

open FullThirtyThree

open Change

namespace Wing
variable {K L : Space} {U R W Ω : Finset I} {k : I}

theorem bank (g : Wing a b c u P S T H) (e : Change (front a H T))
    (act : IsSupport (a.domRestrict K) U) (le : K ≤ H) :
    22 ≤ U.card + finrank F (away c U) + finrank F (e.inside (echoes b H T) (outside T U)) := by
  have l := g.env.along.orthogonal.trans (orth_anti (le.trans g.away_eq.le))
  have live : Active (project a K U) := fun i => (act i).mp i.property
  let z := (readAt U).comp c
  have rep : Formula K (project a K U) ((readAt U).comp b) z :=
    restricted_identity g.eq.cycle K U act
  have price := rank_pair (project a K U) (project b (intoP P) U) z live (by
    intro x y v
    obtain ⟨p,hp⟩ := y.property
    let w (j : Fin 4) : orth K := ⟨(p j).val,l (p j).property⟩
    have eq : pack K w = y.val := hp
    exact (rep x y.val v).symm.trans (by rw [← eq]; exact Costing.vanish K x w v))
  rw [Fintype.card_coe] at price
  have d := project_balance b (intoP P) U
  rw [intoP_dim,g.env.dim] at d
  have dc : finrank F z.range + finrank F (away c U) = 16 :=
    z.finrank_range_add_finrank_ker.trans Weak.matrix_dim
  have x := Submodule.finrank_mono (g.account e act le)
  have y := project_balance b (intoP P ⊓ away b U) T
  have low := Submodule.finrank_mono (inf_le_right (a:=intoP P ⊓ away b U) (b:=away b T))
  rw [g.cb] at low
  omega

theorem little_rank (g : Wing a b c u P S T H) (e : Change (front a H T))
    (act : IsSupport (a.domRestrict K) U) (le : K ≤ H) (d : 1 ≤ finrank F K)
    (sm : U.card ≤ 11) :
    4 ≤ U.card ∧
      10 ≤ U.card + finrank F (e.inside (echoes b H T) (outside T U)) ∧
      (8 ≤ U.card → 11 ≤ U.card + finrank F (e.inside (echoes b H T) (outside T U))) := by
  have fit : Fits a K U := fun _ m => on_actual act ⟨_,m⟩
  have h := (rectangle K).trans (Nat.mul_le_mul_right _ (Eighteen.area _).1)
  have w := (neighbour_caps g.eq fit).2
  have c' := (rectangle (away c U)).trans (Nat.mul_le_mul_left _ (Eighteen.area _).2)
  have k := Weak.basic_cost g.eq.cycle (cost_rev (flat (rev K))) fit
  change 4 * height K ≤ U.card at k
  have amt := g.bank e act le
  refine ⟨by omega,by omega,?_⟩
  intro hi
  by_contra! bad
  have ht : height (rev (away c U)) ≤ 3 := by rw [height,rev_rev];omega
  have co := cost_rev (BroadGrowth.broad32 _ (by rw [dim_rev];omega) ht)
  have pay := (containing_cost g.eq.cycle.cycle co (off_fit c U)).1
  have full := (neighbour_caps g.eq.cycle.cycle (off_fit c U)).1
  have := g.n
  rw [card_compl] at pay
  have row : height (away a Uᶜ) ≤ 1 := by omega
  obtain ⟨L,inc,ld⟩ := take_dim (away a Uᶜ) (show 2 ≤ finrank F (away a Uᶜ) by omega)
  obtain ⟨v,nv,Q,q,i⟩ := row_rep (rev L) ((height_mono inc).trans row)
    (by rw [dim_rev,ld];decide)
  rw [dim_rev,ld] at q
  have lo := (g.env.toBase.reverse.cycle.twelveB v nv).1 Q q U
    (fun x => fits_flip (inside_fit a U) _ (rev_mono inc (i x)))
  omega

theorem two_rank (g : Wing a b c u P S T H) (e : Change (front a H T))
    (act : IsSupport (a.domRestrict K) U) (le : K ≤ H) (d : 2 ≤ finrank F K)
    (sm : U.card ≤ 17) :
    2 ≤ height K ∧ 8 ≤ U.card ∧
      14 ≤ U.card + finrank F (e.inside (echoes b H T) (outside T U)) ∧
      (11 ≤ U.card → 15 ≤ U.card + finrank F (e.inside (echoes b H T) (outside T U))) := by
  have fit : Fits a K U := fun _ m => on_actual act ⟨_,m⟩
  have s : U ⊆ Sᶜ := by
    intro i m
    obtain ⟨x,h⟩ := (act i).mp m
    exact g.sub (of_not_not fun v => h (g.fits _ (le x.property) i v))
  have hi : 2 ≤ height K := by
    by_contra! small
    have t := (rectangle K).trans (Nat.mul_le_mul_left _ (show height K ≤ 1 by omega))
    have w : width K ≤ width (part a U) := width_mono (in_short fit)
    have := (g.env.column s act (by omega) d (by omega)).1
    omega
  have w := (neighbour_caps g.eq fit).2
  have cc := (rectangle (away c U)).trans
    (Nat.mul_le_mul (show width (away c U) ≤ 2 by omega) (Eighteen.area _).2)
  have k := Weak.basic_cost g.eq.cycle (cost_rev (flat (rev K))) fit
  change 4 * height K ≤ U.card at k
  have amt := g.bank e act le
  have t := ((block_table g.eq g.n).2.2 _ _ (off_fit c U) (.inl (by omega))).eighth
  rw [card_compl] at t
  have := g.n
  refine ⟨hi,by omega,by omega,fun m => ?_⟩
  omega

end Wing
end

-- WingLengths
/-! Length constraints on subcodes in the changed coordinates. -/
section
variable {I : Type} [Fintype I] {H : Space} {a b c : M →ₗ[F] (I → F)}
    {u : V} {P : Submodule F V} {T S J : Finset I}

variable {X : Type} [AddCommGroup X] [Module F X] {f : X →ₗ[F] (I → F)} {L : Submodule F (I → F)}

open FullFive TableProof.Board

open FullThirtyThree

open Change

namespace Wing
variable {K L : Space} {U R W Ω : Finset I} {k : I}

variable {h : H →ₗ[F] (I → F)} {D : Submodule F (I → F)} {e : Change h}
  {m n l : ℕ}

theorem one_from_words [FiniteDimensional F X] (f : X →ₗ[F] (I → F))
    (l : ∀ x, x ≠ 0 → m ≤ (hit ∅ (f x)).card) : Lower f 1 m := by
  intro P d s on
  have inst : Nontrivial P := finrank_pos_iff.mp (by omega : 0 < finrank F P)
  obtain ⟨x,nx⟩ := exists_ne (0 : P)
  refine le_trans (l x.val (fun h => nx (Subtype.ext h))) (card_le_card ?_)
  intro i mi
  exact of_not_not fun v => (has.mp mi).2 (on x i v)

theorem on_one (low : LowerStep e D ∅ m) :
    Lower (e.f.toLinearMap.comp D.subtype) 1 m := by
  apply one_from_words
  intro x nx
  apply low e (Fix.refl _ _) x.val x.property
  intro z
  have v : e.f x.val = 0 := funext fun i => z _ (notMem_empty i)
  have w : x.val = 0 := e.f.injective (v.trans (map_zero e.f).symm)
  exact nx (Subtype.ext w)

theorem on_inside (lo : Lower (e.f.toLinearMap.comp D.subtype) l n)
    (hi : l ≤ finrank F (e.inside D R)) : n ≤ R.card := by
  obtain ⟨U,sub,u⟩ := take_dim _ hi
  have p : U ≤ D := sub.trans inf_le_left
  apply lo (U.comap D.subtype) (by
    rw [← Submodule.finrank_map_subtype_eq D,Submodule.map_comap_subtype,
      inf_eq_right.mpr p,u])
  intro x
  exact (inside_iff.mp (show x.val.val ∈ e.inside D R from sub x.property)).2

theorem lengths (lo : LowerStep e D ∅ m) (R : Finset I) :
    let d := finrank F (e.inside D R)
    let l₂ := m+(m+1)/2
    let l₃ := l₂+(l₂+5)/6
    let l₄ := l₃+(l₃+13)/14
    let l₅ := l₄+(l₄+29)/30
    let l₆ := l₅+(l₅+61)/62
    (1 ≤ d → m ≤ R.card) ∧ (2 ≤ d → l₂ ≤ R.card) ∧ (3 ≤ d → l₃ ≤ R.card) ∧
    (4 ≤ d → l₄ ≤ R.card) ∧ (5 ≤ d → l₅ ≤ R.card) ∧ (6 ≤ d → l₆ ≤ R.card) := by
  intro d l₂ l₃ l₄ l₅ l₆
  let f := e.f.toLinearMap.comp D.subtype
  have x := on_one lo
  have y : Lower f 2 l₂ := next_lower x (by intro t _ b; change t ≤ 3*(t-m) at b; omega)
  have z : Lower f 3 l₃ := next_lower y (by intro t _ b; change t ≤ 7*(t-l₂) at b; omega)
  have u : Lower f 4 l₄ := next_lower z (by intro t _ b; change t ≤ 15*(t-l₃) at b; omega)
  have v : Lower f 5 l₅ := next_lower u (by intro t _ b; change t ≤ 31*(t-l₄) at b; omega)
  have w : Lower f 6 l₆ := next_lower v (by intro t _ b; change t ≤ 63*(t-l₅) at b; omega)
  exact ⟨on_inside x,on_inside y,on_inside z,on_inside u,on_inside v,on_inside w⟩

end Wing
end

-- WingReads
/-! A long initial gain forbids a small kernel for the first two increments. -/
section
variable {I : Type} [Fintype I] {H : Space} {a b c : M →ₗ[F] (I → F)}
    {u : V} {P : Submodule F V} {T S J : Finset I}

variable {X : Type} [AddCommGroup X] [Module F X] {f : X →ₗ[F] (I → F)} {L : Submodule F (I → F)}

open FullFive TableProof.Board

open FullThirtyThree

open Change

namespace Wing
variable {K L : Space} {U R W Ω : Finset I} {k : I}

variable {e : Change (front a H T)}

theorem high_read (g : Wing a b c u P S T H) (A : Finset T)
    (lo : LowerStep e (echoes b H T) ∅ 12) (l : 19 ≤ A.card) :
    5 ≤ readRank (front a H T) A := by
  by_contra! bad
  obtain ⟨U,act,sub⟩ := trim (g.tail_fit A)
  have n := card_le_card sub
  rw [card_sdiff_of_subset (orig_sub _),g.full] at n
  have := (original_size A g.copies).1
  have y := Change.tail_size (front a H T) A
  have d := g.d
  have t := g.two_rank e act (tail_le _ _) (by omega) (by omega)
  have len := outside_size (sub.trans sdiff_subset)
  rw [g.full] at len
  obtain ⟨_,_,z,w,_,_⟩ := lengths lo (outside T U)
  omega

theorem full_read (g : Wing a b c u P S T H) (A : Finset T)
    (lo : LowerStep e (echoes b H T) ∅ 14) (l : 22 ≤ A.card) :
    6 ≤ readRank (front a H T) A := by
  by_contra! bad
  obtain ⟨U,act,sub⟩ := trim (g.tail_fit A)
  have n := card_le_card sub
  rw [card_sdiff_of_subset (orig_sub _),g.full] at n
  have := (original_size A g.copies).1
  have y := Change.tail_size (front a H T) A
  have d := g.d
  have t := g.little_rank e act (tail_le _ _) (by omega) (by omega)
  have len := outside_size (sub.trans sdiff_subset)
  rw [g.full] at len
  obtain ⟨_,_,z,w,_,_⟩ := lengths lo (outside T U)
  omega

end Wing
end

-- WingPairLarge
/-! A single pair of label-rank estimates gives both large-step improvements. -/
section
variable {I : Type} [Fintype I] {H : Space} {a b c : M →ₗ[F] (I → F)}
    {u : V} {P : Submodule F V} {T S J : Finset I}

variable {X : Type} [AddCommGroup X] [Module F X] {f : X →ₗ[F] (I → F)} {L : Submodule F (I → F)}

open FullFive TableProof.Board

open FullThirtyThree

open Change

namespace Wing
variable {K L : Space} {U R W Ω : Finset I} {k : I}

variable {h : H →ₗ[F] (I → F)} {D : Submodule F (I → F)} {e : Change h}
    {m : ℕ} {s p q r : Finset I}

theorem pair_large (B : LastList.Types h e D s m p q r) (act : Active h)
    (ort : ∀ z (d : D) y, tri (h z) d.val (c y) = 0)
    (fp : Fresh h (p ∪ q)) (fr : Fresh h r) (big : 12 ≤ m)
    (lim : r.card + 5 ≤ m) {j : ℕ} (hi : 2^j ≤ r.card)
    (d : j+3 ≤ readRank h s) :
    j+6 ≤ e.spent c s := by
  have u := B.price ort
  have v := B.rotate.price ort
  have w := B.rotate.rotate.price ort
  have := B.rp
  have := B.qr
  have a := (fp.sub (show p ⊆ p ∪ q from subset_union_left)).count act
  have b := (fp.sub (show q ⊆ p ∪ q from subset_union_right)).count act
  have i : 3 ≤ readRank h p := (Nat.log2_lt (by decide : 5 ≠ 0)).mpr (by omega)
  have k : 3 ≤ readRank h q := (Nat.log2_lt (by decide : 5 ≠ 0)).mpr (by omega)
  have rank : j+1 ≤ readRank h r := by
    by_contra! bad
    have := Nat.pow_le_pow_right (by decide : 0 < 2) (show readRank h r ≤ j by omega)
    have := fr.count act
    omega
  have u1 := rank_union h p q r
  have u2 := rank_union h q p r
  rw [B.joined,union_comm p r] at u1
  rw [union_comm q p,B.joined] at u2
  by_contra! bad
  have bound := LastList.small_union fp act (by omega) (by omega) (by omega)
  rw [card_union_of_disjoint B.ab] at bound
  have := B.pq
  omega

theorem pay_six {x y : I → F} (act : Active h)
    (ort : ∀ z (d : D) t, tri (h z) d.val (c t) = 0)
    (mx : x ∈ D) (my : y ∈ D) (first : s = ∅ ∪ hit ∅ (e.f x))
    (lo : LowerStep e D ∅ s.card) (sz : s.card = 6) (ln : (hit s (e.f y)).card = 3) :
    6 ≤ e.spent c (s ∪ hit s (e.f y)) := by
  have hist : History e D c s 6 0 := by
    have v : (hit ∅ (e.f x)).card = 6 := by simpa [first] using sz
    exact fun _ => ⟨∅,x,mx,by rwa [← sz],v,first.symm,Nat.zero_le _⟩
  exact hist.six act ort my ln

end Wing
end

-- WingCredit
/-! The ordinary price has exactly one extra small case, the two-word overlap. -/
section
variable {I : Type} [Fintype I] {H : Space} {a b c : M →ₗ[F] (I → F)}
    {u : V} {P : Submodule F V} {T S J : Finset I}

variable {X : Type} [AddCommGroup X] [Module F X] {f : X →ₗ[F] (I → F)} {L : Submodule F (I → F)}

open FullFive TableProof.Board

open FullThirtyThree

open Change

namespace Wing
variable {K L : Space} {U R W Ω : Finset I} {k : I}

def SmallPair (h : H →ₗ[F] (I → F)) (c : M →ₗ[F] (I → F)) (D : Submodule F (I → F)) : Prop :=
  ∀ (e : Change h) {s p q r : Finset I}, LastList.Types h e D s 5 p q r →
    p.card + q.card = 5 → r.card = 3 → LowerStep e D ∅ 5 →
      Fresh h (p ∪ q) → Fresh h r → 6 ≤ e.spent c s

theorem credit {h : H →ₗ[F] (I → F)} {D : Submodule F (I → F)}
    (act : Active h) (ort : ∀ z (d : D) y, tri (h z) d.val (c y) = 0)
    (small : SmallPair h c D)
    (high : ∀ {e : Change h}, ∀ W : Finset I, LowerStep e D ∅ 12 → 19 ≤ W.card → 5 ≤ readRank h W)
    (full : ∀ {e : Change h}, ∀ W : Finset I, LowerStep e D ∅ 14 → 22 ≤ W.card → 6 ≤ readRank h W) :
    Earned h c D := by
  intro e A V x y mx my first snd lo second big pos
  have fx : hit ∅ (e.f x) = A := by simpa using first.symm
  have f : Fresh h A := by
    rw [← fx] at lo ⊢
    exact fun _ _ => distinct mx lo
  have w : Fresh h V := by
    rw [snd] at second ⊢
    exact fun _ _ => distinct my second
  have a := (Nat.log2_lt (show A.card ≠ 0 by omega)).mpr (f.count act)
  have b' := (Nat.log2_lt pos.ne').mpr (w.count act)
  have u := patch ort e mx ∅
  have v := patch ort e my A
  simp only [fx,empty_union] at u
  rw [← snd] at v
  refine ⟨by omega,?_⟩
  have q' : 0 < (hit (∅ ∪ hit ∅ (e.f x)) (e.f y)).card := by rwa [← first,← snd]
  obtain ⟨p,q,r,B,n,hr⟩ := LastList.types mx my lo (by rw [fx]) q'
  rw [← first,← snd] at B hr
  subst r
  have eq : (A ∪ V).card = A.card + V.card := card_union_of_disjoint
    (by rw [snd]; exact hit_disjoint _ _)

  have fp : Fresh h (p ∪ q) := by
    have e' : p ∪ q ⊆ A := by
      intro i hi
      by_contra no
      have h : i ∈ A ∪ V := by rw [← B.joined];exact mem_union_left _ hi
      have m := (mem_union.mp h).resolve_left no
      exact (mem_union.mp hi).elim (fun a => disjoint_left.mp B.ac a m)
        (fun a => disjoint_left.mp B.bc a m)
    exact f.sub e'
  unfold pay
  dsimp only
  split
  · rename_i k
    refine max_le (by omega) ?_
    rw [k.1] at B n
    exact small e B n k.2 (lo.down (by omega)) fp w
  split
  · rename_i k
    refine max_le (by omega) ?_
    exact pair_large B act ort fp w k.1 (by omega) (j:=2)
      (by rw [k.2.2]; decide) (high _ (lo.down k.1) (by omega))
  split
  · rename_i k
    refine max_le (by omega) ?_
    exact pair_large B act ort fp w (by omega) (by omega) (j:=3)
      (by rw [k.2];decide) (full _ (lo.down k.1.ge) (by omega))
  split
  · rename_i k
    refine max_le (by omega) ?_
    rw [snd]
    exact pay_six act ort mx my first lo k.1 (by rw [← snd];exact k.2)
  omega

theorem price_all (g : Wing a b c u P S T H)
    (small : SmallPair (front a H T) ((readAt T).comp c) (echoes b H T)) :
    Earned (front a H T) ((readAt T).comp c) (echoes b H T) :=
  credit g.toLocal.act g.toLocal.ort small (fun x => g.high_read x) (fun x => g.full_read x)

end Wing
end

-- WingDoubleCount
/-! A fresh final increment consumes positions that the preceding five dimensions cannot use. -/
section
variable {I : Type} [Fintype I] {H : Space} {a b c : M →ₗ[F] (I → F)}
    {u : V} {P : Submodule F V} {T S J : Finset I}

variable {X : Type} [AddCommGroup X] [Module F X] {f : X →ₗ[F] (I → F)} {L : Submodule F (I → F)}

open FullFive TableProof.Board

open FullThirtyThree

open Change

namespace Wing
variable {K L : Space} {U R W Ω : Finset I} {k : I}

variable {V W : Finset T} {e : Change (front a H T)}

omit [Fintype I] in
theorem split_count (fr : Fresh (front a H T) V) (d : Disjoint W V) :
    (clusters a H T W).card + 2*V.card ≤ T.card + (original a H T V).card := by
  let X := clusters a H T W
  let Y := clusters a H T V
  have le : V ⊆ Y := fun i h => mem_biUnion.mpr
    ⟨i,h,mem_filter.mpr ⟨mem_univ _,fun _ => rfl⟩⟩
  have t (i : ↥(X ∩ V)) : ∃ j ∈ Y \ V, Same (front a H T) i j := by
    obtain ⟨m,n⟩ := mem_inter.mp i.property
    obtain ⟨j,h,s⟩ := mem_biUnion.mp m
    have q := (mem_filter.mp s).2
    have u : j ∈ Y := mem_biUnion.mpr ⟨_,n,mem_filter.mpr ⟨mem_univ _,fun z => (q z).symm⟩⟩
    exact ⟨j,mem_sdiff.mpr ⟨u,disjoint_left.mp d h⟩,fun z => (q z).symm⟩
  choose f hf sf using t
  have inj : Function.Injective f := by
    intro i j h
    apply Subtype.ext
    exact fr (mem_inter.mp i.property).2 (mem_inter.mp j.property).2 (fun z =>
      (sf i z).trans (by rw [h];exact (sf j z).symm))
  have l : univ.image f ⊆ Y \ V := by
    intro i hi
    obtain ⟨j,_,rfl⟩ := mem_image.mp hi
    exact hf _
  have k := card_le_card l
  rw [card_image_of_injective _ inj,card_univ,Fintype.card_coe,card_sdiff_of_subset le] at k
  have cnt := card_union_add_card_inter X V
  have cap := card_le_univ (X ∪ V)
  rw [Fintype.card_coe] at cap
  have := card_le_card le
  unfold original
  rw [card_image_of_injective _ Subtype.val_injective]
  change X.card + 2 * V.card ≤ T.card + Y.card
  omega

end Wing
end

-- WingFoot
/-! Five dimensions use twenty original coordinates, and in height three they use twenty-one. -/
section
variable {I : Type} [Fintype I] {H : Space} {a b c : M →ₗ[F] (I → F)}
    {u : V} {P : Submodule F V} {T S J : Finset I}

variable {X : Type} [AddCommGroup X] [Module F X] {f : X →ₗ[F] (I → F)} {L : Submodule F (I → F)}

open FullFive TableProof.Board

open FullThirtyThree

open Change

namespace Wing
variable {K L : Space} {U R W Ω : Finset I} {k : I}

theorem five_support (g : Wing a b c u P S T H) {W : Finset T}
    {L : Submodule F (T → F)} (inc : L ≤ echoes b H T)
    (d : finrank F L = 5) (fit : ∀ x ∈ L, onSet W x) :
    20 ≤ W.card ∧ (height H = 3 → 21 ≤ W.card) := by
  have one : Lower L.subtype 1 9 := by
    apply one_from_words
    intro x nx
    have v := g.distance9 (inc x.property) (fun e => nx (Subtype.ext e))
    apply v.trans
    apply card_le_card
    exact fun _ m => has.mpr ⟨notMem_empty _,mem_hits.mp m⟩
  have two : Lower L.subtype 2 14 := next_lower one (by intro t _ h;change t ≤ 3*(t-9) at h;omega)
  have three : Lower L.subtype 3 17 := next_lower two (by intro t _ h;change t ≤ 7*(t-14) at h;omega)
  have four : Lower L.subtype 4 19 := next_lower three (by intro t _ h;change t ≤ 15*(t-17) at h;omega)
  have five : Lower L.subtype 5 20 := next_lower four (by intro t _ h;change t ≤ 31*(t-19) at h;omega)
  refine ⟨five ⊤ (by rw [finrank_top,d]) W (fun x => fit _ x.val.property),fun h => ?_⟩
  exact Nat.lt_of_not_ge (fun eq => g.no_twenty h L inc d W eq fit)

theorem footprint (g : Wing a b c u P S T H) {V W : Finset T} {e : Change (front a H T)}
    (fr : Fresh (front a H T) V) (dis : Disjoint W V)
    (count : finrank F (e.inside (echoes b H T) W) = 5) :
    2*V.card ≤ (original a H T V).card + 10 ∧
    (height H = 3 → 2*V.card ≤ (original a H T V).card + 9) := by
  have fit : ∀ x ∈ e.inside (echoes b H T) W, onSet (clusters a H T W) x := by
    intro x m i mi
    by_contra ne
    obtain ⟨j,s,n⟩ := e.left x i ne
    have k : j ∈ W := of_not_not fun h => n ((inside_iff.mp m).2 _ h)
    exact mi (mem_biUnion.mpr ⟨j,k,mem_filter.mpr ⟨mem_univ _,fun z => (s z).symm⟩⟩)
  have := g.five_support inf_le_left count fit
  have y := split_count fr dis
  rw [g.full] at y
  omega

end Wing
end

-- WingOff
/-! Any excess spent on a prefix forces a shortening on the complement of the last kernel. -/
section
variable {I : Type} [Fintype I] {H : Space} {a b c : M →ₗ[F] (I → F)}
    {u : V} {P : Submodule F V} {T S J : Finset I}

variable {X : Type} [AddCommGroup X] [Module F X] {f : X →ₗ[F] (I → F)} {L : Submodule F (I → F)}

open FullFive TableProof.Board

open FullThirtyThree

open Change

namespace Wing
variable {K L : Space} {U R W Ω : Finset I} {k : I}

variable {V W : Finset T} {e : Change (front a H T)}

theorem room_off (g : Wing a b c u P S T H)
    (dis : Disjoint W V) (sub : U ⊆ T \ original a H T V) :
    V.card + e.spent ((readAt T).comp c) W ≤ finrank F (away c U) + 14 := by
  let z := (readAt T).comp c
  let Z := e.back z
  have inc : away Z Vᶜ ≤ away c U := by
    intro x m
    apply away_iff.mpr
    intro i mi
    obtain ⟨y,l⟩ := mem_sdiff.mp (sub mi)
    by_contra ne
    obtain ⟨j,h,n⟩ := e.right (z x) ⟨i,y⟩ ne
    have v : j ∈ V := of_not_not fun k => n (away_iff.mp m _ (mem_compl.mpr k))
    exact l (mem_image.mpr ⟨⟨i,y⟩,mem_biUnion.mpr
      ⟨_,v,mem_filter.mpr ⟨mem_univ _,fun t => (h t).symm⟩⟩,rfl⟩)
  have step := grow_off Z (show W ⊆ Vᶜ from fun i m =>
    mem_compl.mpr (disjoint_left.mp dis m))
  rw [card_compl,Fintype.card_coe,g.full] at step
  have hi := card_le_univ V
  rw [Fintype.card_coe,g.full] at hi
  have := Submodule.finrank_mono inc
  have eq : readRank Z W + finrank F (away Z W) = 16 :=
    ((readAt W).comp Z).finrank_range_add_finrank_ker.trans Weak.matrix_dim
  have b := e.budget z W
  change e.spent z W + readRank Z W = W.card at b
  change V.card + e.spent z W ≤ _
  omega

theorem within {D : Submodule F (T → F)}
    (n : finrank F D = 6) (cnt : finrank F (e.inside D W) = 5)
    (R : Finset T) :
    finrank F (e.inside D R) ≤ finrank F (e.inside D (W ∩ R)) + 1 := by
  have sub : e.inside D W ⊔ e.inside D R ≤ D := sup_le inf_le_left inf_le_left
  have y : e.inside D W ⊓ e.inside D R ≤ e.inside D (W ∩ R) := by
    intro x hx
    obtain ⟨mx,w⟩ := inside_iff.mp hx.1
    have r := (inside_iff.mp hx.2).2
    exact inside_iff.mpr ⟨mx,fun i ni => of_not_not fun z => ni (mem_inter.mpr
      ⟨of_not_not fun p => z (w _ p),of_not_not fun p => z (r _ p)⟩)⟩
  have := Submodule.finrank_mono sub
  have := Submodule.finrank_mono y
  have := Submodule.finrank_sup_add_finrank_inf_eq (e.inside D W) (e.inside D R)
  omega

end Wing
end

-- WingFinalRule
/-! A common stopping rule for all three parameter sets. -/
section
variable {I : Type} [Fintype I] {H : Space} {a b c : M →ₗ[F] (I → F)}
    {u : V} {P : Submodule F V} {T S J : Finset I}

variable {X : Type} [AddCommGroup X] [Module F X] {f : X →ₗ[F] (I → F)} {L : Submodule F (I → F)}

open FullFive TableProof.Board

open FullThirtyThree

open Change

namespace Wing
variable {K L : Space} {U R W Ω : Finset I} {k : I}

def finalStep (m : ℕ) : Test.Guard := fun k q _ v p =>
  decide (k = 0 ∧ 12 ≤ v ∧ 10 ≤ p ∧ (p = 10 → q ≤ v + 15) ∧
      (p = 10 → v = 15 → q = 30 → 7 ≤ m))

def confirmed (t : Test) : Prop :=
  ∀ d v : Fin 31, 5 ≤ d.val → d.val ≤ 2*v.val → d.val+v.val ≤ 30 →
    finish t (finalStep d.val) d.val v.val = true

set_option maxHeartbeats 3000000 in
theorem final_checks : confirmed high ∧ confirmed mid ∧ confirmed low := by
  unfold confirmed
  decide +kernel

end Wing
end

-- WingLastFour
/-! Only one dimension is lost when passing to the prefix of five messages. -/
section
variable {I : Type} [Fintype I] {H : Space} {a b c : M →ₗ[F] (I → F)}
    {u : V} {P : Submodule F V} {T S J : Finset I}

variable {X : Type} [AddCommGroup X] [Module F X] {f : X →ₗ[F] (I → F)} {L : Submodule F (I → F)}

open FullFive TableProof.Board

open FullThirtyThree

open Change

namespace Wing
variable {K L : Space} {U R W Ω : Finset I} {k : I}

variable {V W : Finset T} {e : Change (front a H T)}

theorem complement_length (g : Wing a b c u P S T H) {V W : Finset T}
    (dis : Disjoint W V) (sub : U ⊆ T \ original a H T V) :
    (W ∩ outside T U).card + V.card + U.card ≤ 30 := by
  have inc : V ⊆ outside T U := by
    intro i m
    refine mem_filter.mpr ⟨mem_univ _,fun z => ?_⟩
    exact (mem_sdiff.mp (sub z)).2 (mem_image.mpr ⟨i,mem_biUnion.mpr
      ⟨_,m,mem_filter.mpr ⟨mem_univ _,fun _ => rfl⟩⟩,rfl⟩)
  have h := card_le_card (union_subset (show W ∩ outside T U ⊆ outside T U from inter_subset_right) inc)
  rw [card_union_of_disjoint (dis.mono_left inter_subset_left)] at h
  have x := outside_size (sub.trans sdiff_subset)
  rw [g.full] at x
  omega

theorem last_four (g : Wing a b c u P S T H)
    (cnt : finrank F (e.inside (echoes b H T) W) = 5)
    (lo : LowerStep e (echoes b H T) ∅ 5) (fr : Fresh (front a H T) V)
    (dis : Disjoint W V) (big : 12 ≤ V.card)
    (pay : 10 ≤ e.spent ((readAt T).comp c) W) :
    5 ≤ readRank (front a H T) V := by
  by_contra! bad
  obtain ⟨U,act,sub⟩ := trim (g.tail_fit V)
  have n := card_le_card sub
  rw [card_sdiff_of_subset (orig_sub _),g.full] at n
  have := (g.footprint fr dis cnt).1
  have y := Change.tail_size (front a H T) V
  have d := g.d
  obtain ⟨high,min,six,sev⟩ := g.two_rank e act (tail_le _ _) (by omega) (by omega)
  have fit : Fits a (Change.tail (front a H T) V) U := fun _ m => on_actual act ⟨_,m⟩
  have k := (neighbour_caps g.eq fit).2
  have room := g.room_off (e:=e) dis sub
  have cap := ((block_table g.eq g.n).2.2 _ _ (off_fit c U) (.inl (by omega))).eighth (by omega)
  rw [card_compl] at cap
  have := g.n
  have y := g.toLocal.dim
  rw [g.cb] at y
  have x := within (by omega : finrank F (echoes b H T) = 6) cnt (outside T U)
  have l := g.complement_length dis sub
  obtain ⟨_,_,t,u,v,_⟩ := lengths lo (W ∩ outside T U)
  omega

end Wing
end

-- WingLastFive
/-! At rank five only fifteen gain positions require the stronger initial minimum. -/
section
variable {I : Type} [Fintype I] {H : Space} {a b c : M →ₗ[F] (I → F)}
    {u : V} {P : Submodule F V} {T S J : Finset I}

variable {X : Type} [AddCommGroup X] [Module F X] {f : X →ₗ[F] (I → F)} {L : Submodule F (I → F)}

open FullFive TableProof.Board

open FullThirtyThree

open Change

namespace Wing
variable {K L : Space} {U R W Ω : Finset I} {k : I}

variable {V W : Finset T} {e : Change (front a H T)}

theorem last_five (g : Wing a b c u P S T H) (ht : height H = 3)
    (cnt : finrank F (e.inside (echoes b H T) W) = 5)
    (lo : LowerStep e (echoes b H T) ∅ 5)
    (sharp : V.card = 15 → LowerStep e (echoes b H T) ∅ 7)
    (fr : Fresh (front a H T) V) (dis : Disjoint W V) (big : 15 ≤ V.card) :
    6 ≤ readRank (front a H T) V := by
  by_contra! bad
  obtain ⟨U,act,sub⟩ := trim (g.tail_fit V)
  have n := card_le_card sub
  rw [card_sdiff_of_subset (orig_sub _),g.full] at n
  have := (g.footprint fr dis cnt).2 ht
  have y := Change.tail_size (front a H T) V
  have d := g.d
  obtain ⟨min,six,sev⟩ := g.little_rank e act (tail_le _ _) (by omega) (by omega)
  have z := g.toLocal.dim
  rw [g.cb] at z
  have x := within (by omega : finrank F (echoes b H T) = 6) cnt (outside T U)
  have l := g.complement_length dis sub
  by_cases m : V.card = 15
  · obtain ⟨a,b,c,d,_,_⟩ := lengths (sharp m) (W ∩ outside T U)
    omega
  obtain ⟨_,b,c,d,t,_⟩ := lengths lo (W ∩ outside T U)
  omega

theorem shift_min {h : H →ₗ[F] (I → F)} {e f : Change h} {D : Submodule F (I → F)}
    {m : ℕ} (lo : LowerStep e D ∅ m) : LowerStep f D ∅ m := by
  intro g _ x
  apply lo
  refine ⟨fun _ i u => (notMem_empty _ u).elim,fun _ i u => (notMem_empty _ u).elim,?_⟩
  intro d
  have eq (p : Change h) : onSet ∅ (p.f d) ↔ d = 0 := by
    constructor
    · intro z
      apply p.f.injective
      rw [map_zero]
      exact funext fun i => z _ (notMem_empty i)
    intro w
    simp only [w,map_zero]
    exact fun _ _ => rfl
  exact (eq _).trans (eq _).symm

end Wing
end

-- WingBlocked
/-! The last rank is at least five, which forces height three, length thirty and then rank six. -/
section
variable {I : Type} [Fintype I] {H : Space} {a b c : M →ₗ[F] (I → F)}
    {u : V} {P : Submodule F V} {T S J : Finset I}

variable {X : Type} [AddCommGroup X] [Module F X] {f : X →ₗ[F] (I → F)} {L : Submodule F (I → F)}

open FullFive TableProof.Board

open FullThirtyThree

open Change

namespace Wing
variable {K L : Space} {U R W Ω : Finset I} {k : I}

theorem blocked (g : Wing a b c u P S T H) {t : Test}
    (run : Run t (front a H T) ((readAt T).comp c) (echoes b H T))
    (len : t.positions = 30) (rk : t.relations = 6)
    (cases : 16 ≤ t.forms ∨ t = low ∧ height H = 3)
    (m : ℕ) (j : Change (front a H T))
    (init : LowerStep j (echoes b H T) ∅ m) :
    Run.Blocked t (front a H T) ((readAt T).comp c) (echoes b H T) (finalStep m) := by
  let _inst : DecidableEq T := fun _ _ => Classical.propDecidable _
  intro e R k r v p count _ hist _ ok
  obtain ⟨zero,big,fee,pos,special⟩ := of_decide_eq_true ok
  have endR : finrank F (e.inside (echoes b H T) R) = t.relations := by omega
  obtain ⟨W,x,mx,step,sz,join,cost⟩ := hist (by omega)
  subst R
  let V := hit W (e.f x)
  rw [← sz] at step
  have nz : ¬ onSet W (e.f x) := grows.mp (by omega)
  have prev := increase mx nz step
  have cnt : finrank F (e.inside (echoes b H T) W) = 5 := by omega
  have fr : Fresh (front a H T) V := fun _ _ => distinct mx step
  have dis : Disjoint W V := hit_disjoint _ _
  have st : LowerStep e (echoes b H T) ∅ 5 := shift_min (g.begin30 g.full)
  have b := g.last_four cnt st fr dis (by unfold V;omega) (by omega)
  have rise := patch run.ort e mx W
  change e.spent ((readAt T).comp c) W + readRank (front a H T) V ≤
    e.spent ((readAt T).comp c) (W ∪ V) at rise
  have room := e.spent_room ((readAt T).comp c) (W ∪ V)
  rw [run.len,len] at room
  have y := run.cnt
  have a : t = low ∧ height H = 3 := cases.resolve_left (by omega)
  obtain ⟨rfl,ht⟩ := a
  have c15 : 15 ≤ finrank F ((readAt T).comp c).range := y
  have all : (W ∪ V).card = 30 := by
    have l := card_le_univ (W ∪ V)
    rw [run.len,len] at l
    by_contra ne
    apply run.done e (W ∪ V) 15 (by omega) endR
    exact decide_eq_true (.inl ⟨by omega,le_rfl⟩)
  have p10 : p = 10 := by omega
  have q := pos p10
  change (W ∪ V).card ≤ _ at q
  change V.card = v at sz
  have large := g.last_five ht cnt st
    (fun eq => shift_min (init.down (special p10 (by omega) all))) fr dis (by omega)
  omega

end Wing
end

end Audit43.Binary.Eight.Early.PlaneRise
end
