import BinaryMM.C04Rulings

/-!
# 5. Width and equality on twenty positions
-/

set_option autoImplicit false

-- KeepWidth
/-! Any formula has a label that can be killed without losing width
if the test dimension exceeds the width. Iterate this to keep the
excess dimension in the cost bound. -/
noncomputable section
namespace Audit43.Binary.Nineteen
open Module Expansion Costing Twenty
open Square (twice add_zero_iff)
open scoped Classical

variable {I : Type} {a b c : M →ₗ[F] (I → F)} {u : V}
    {Z K H : Space} {p s : Finset I}

variable [Fintype I] {h : H →ₗ[F] (I → F)}

theorem can_kill (rep : Formula H h a b) (big : width H < finrank F H) :
    ∃ i, width ((((LinearMap.proj i).comp h).ker).map H.subtype) = width H := by
  by_contra! no
  let l := fun i => (LinearMap.proj i).comp h
  let E := (evaluate H).range
  have pick (i) : ∃ e ∈ E, ∀ x : H, e x = 0 ↔ l i x = 0 := by
    let K := (l i).ker.map H.subtype
    have diff : ¬ orth K ≤ orth H := by
      intro le
      have eq := le_antisymm le (orth_anti (H.map_subtype_le (l i).ker))
      have x := dims K
      rw [eq] at x
      exact no i (show width K = width H by have := dims H; omega)
    obtain ⟨v,hv,nv⟩ := Set.not_subset.mp diff
    have ne : evaluate H v ≠ 0 := fun e => nv e
    have z (x : H) (hx : l i x = 0) : evaluate H v x = 0 :=
      mem_orth.mp hv _ ⟨x,hx,rfl⟩
    refine ⟨_,⟨v,rfl⟩,fun x => ⟨fun hx => ?_,z x⟩⟩
    by_contra bad
    apply ne
    apply LinearMap.ext
    intro t
    have ht := z (t - (l i t) • x) (by
      rw [map_sub,map_smul,(binary_scalar _).resolve_left bad,smul_eq_mul,mul_one,sub_self])
    rwa [map_sub,map_smul,hx,smul_zero,sub_zero] at ht
  choose e mem he using pick
  obtain ⟨J,f,inj,sp,li⟩ := exists_linearIndependent' F e
  let : Fintype J := Fintype.ofInjective f inj
  have sub : Submodule.span F (Set.range (e ∘ f)) ≤ E := by
    rw [sp]
    exact Submodule.span_le.mpr (by rintro _ ⟨i,rfl⟩; exact mem i)
  have low := Submodule.finrank_mono sub
  rw [finrank_span_eq_card li] at low
  let r : H →ₗ[F] (J → F) := LinearMap.pi (l ∘ f)
  have rr : Function.Injective r := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro x hx
    let ev : (H →ₗ[F] V) →ₗ[F] V := LinearMap.applyₗ x
    have vanish : Submodule.span F (Set.range e) ≤ ev.ker := by
      rw [← sp]
      apply Submodule.span_le.mpr
      rintro _ ⟨j,rfl⟩
      exact (he _ _).mpr (congrFun hx j)
    have zero (i) : h x i = 0 :=
      (he i x).mp (vanish (Submodule.subset_span ⟨i,rfl⟩))
    apply Subtype.ext
    ext k j
    have z := rep x (imageRuling (unit j) (unit 0)) (ruling (unit k) (unit 0))
    rw [probe] at z
    have eq : (fun i => imageRuling (unit j) (unit 0) i 0) = unit j := by
      ext; simp [imageRuling,unit]
    rw [eq,entry] at z
    change x.val k j = 0
    simpa only [tri,zero,zero_mul,Finset.sum_const_zero] using z
  have top := LinearMap.finrank_le_finrank_of_injective rr
  rw [finrank_pi] at top
  exact big.not_ge (top.trans low)

theorem retain_cost (Z : Space) (big : width Z < finrank F Z) :
    Cost Z (3 * width Z + finrank F Z + 3) := by
  classical
  intro J inst r f g rep
  suffices aux : ∀ n, ∀ (H : Space) (J : Type) (_ : Fintype J) (r : H →ₗ[F] (J → F))
      (f g : M →ₗ[F] (J → F)), Formula H r f g → width H < finrank F H → Fintype.card J = n →
      3 * width H + finrank F H + 3 ≤ n from aux _ Z J inst r f g rep big rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro H J inst r f g rep lt le
    by_cases sm : finrank F H ≤ width H + 1
    · have := surplus H lt J _ _ _ rep
      omega
    obtain ⟨i,wi⟩ := can_kill (show Formula H r f g from rep) lt
    let l := (LinearMap.proj i).comp r
    let K := l.ker.map H.subtype
    have lk : K ≤ H := H.map_subtype_le l.ker
    change width K = width H at wi
    have dk : finrank F H ≤ finrank F K + 1 := by
      unfold K
      rw [Submodule.finrank_map_subtype_eq]
      exact scalar_cut l
    let t := Finset.univ.filter fun j => ∃ z : K, r (Submodule.inclusion lk z) j ≠ 0
    have sup : IsSupport (r.comp (Submodule.inclusion lk)) t := fun j => by simp [t]
    have miss : i ∉ t := by
      intro bad
      obtain ⟨⟨_,x,hx,rfl⟩,ne⟩ := (sup i).mp bad
      exact ne (LinearMap.mem_ker.mp hx)
    have lose := Finset.card_lt_univ_of_notMem miss
    have sq : Formula K (r.comp (Submodule.inclusion lk)) f g := fun z => rep (Submodule.inclusion lk z)
    have fee := ih t.card (by omega) K t inferInstance _ _ _ (short_identity sq sup)
      (by omega) (Fintype.card_coe _)
    omega

end Audit43.Binary.Nineteen
end

-- Fourteen
/-! A short proof of the fourteen-term bound for a full two by two
test block with four input columns, using only a binary counting argument. -/
noncomputable section
namespace Audit43.Binary.Nineteen
open Module Expansion Costing Twenty
open Square (twice add_zero_iff)
open scoped Classical
open Square

variable {I : Type} {a b c : M →ₗ[F] (I → F)} {u : V}
    {Z K H : Space} {p s : Finset I}

theorem half_points {X : Type} [AddCommGroup X] [Module F X] [FiniteDimensional F X]
    [Fintype X] (l : X →ₗ[F] F) (nz : l ≠ 0) (d : finrank F X = 4) :
    (Finset.univ.filter fun x => l x ≠ 0).card = 8 := by
  have q := Dual.finrank_ker_add_one_of_ne_zero nz
  have dim : finrank F l.ker = 3 := by omega
  have z : (Finset.univ.filter fun x => l x = 0).card = 8 := by
    obtain ⟨t,e⟩ := binary_size l.ker
    rw [dim,Fintype.card_subtype] at e
    have eq : (Finset.univ.filter fun x => l x = 0) = (Finset.univ.filter fun x => x ∈ l.ker) :=
      by ext; simp
    rw [eq,e]; decide
  have b := Finset.card_filter_add_card_filter_not (s:=Finset.univ) (fun x => l x = 0)
  rw [z,Finset.card_univ,cardF X,d] at b
  exact Nat.add_left_cancel (show 8 + _ = 8 + 8 from b)

theorem half_small [Fintype H] (l : H →ₗ[F] F) (P : Submodule F H) (d : finrank F P ≤ 2) :
    ((Finset.univ.filter fun x => l x ≠ 0).filter fun x => x ∈ P).card ≤ 2 := by
  let A := (Finset.univ.filter fun x => l x ≠ 0).filter fun x => x ∈ P
  by_cases h : A.Nonempty
  · obtain ⟨x,m⟩ := h
    have hx := Finset.mem_filter.mp m
    have lx := (binary_scalar (l x)).resolve_left (Finset.mem_filter.mp hx.1).2
    let B := A.image (x + ·)
    have eq : B.card = A.card := Finset.card_image_of_injective _ (add_right_injective x)
    have sub : A ∪ B ⊆ Finset.univ.filter fun z => z ∈ P := by
      intro z mz
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _,?_⟩
      rcases Finset.mem_union.mp mz with a|b
      · exact (Finset.mem_filter.mp a).2
      obtain ⟨y,my,rfl⟩ := Finset.mem_image.mp b
      exact P.add_mem hx.2 (Finset.mem_filter.mp my).2
    have dis : Disjoint A B := by
      apply Finset.disjoint_left.mpr
      intro z mz b
      obtain ⟨y,my,rfl⟩ := Finset.mem_image.mp b
      have ly := (binary_scalar (l y)).resolve_left
        (Finset.mem_filter.mp (Finset.mem_filter.mp my).1).2
      apply (Finset.mem_filter.mp (Finset.mem_filter.mp mz).1).2
      rw [map_add,lx,ly,twice]
    have r := Finset.card_le_card sub
    obtain ⟨t,e⟩ := binary_size P
    rw [Fintype.card_subtype] at e
    rw [Finset.card_union_of_disjoint dis,eq,e] at r
    have := Nat.pow_le_pow_right (by decide : 0 < 2) d
    change A.card ≤ 2
    omega
  exact le_of_eq_of_le (Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp h)) (by decide)

theorem sees_two (d : finrank F H = 4) (w : width H = 2) (ht : height H = 2)
    (l : H →ₗ[F] F) (nz : l ≠ 0) : ∃ x, l x ≠ 0 ∧ 2 ≤ xr x := by
  obtain ⟨ix,_⟩ := binary_size H
  let E := (evaluate H).range
  obtain ⟨ie,_⟩ := binary_size E
  have n : (pts E).card = 3 := by
    have r := pts_count (X:=E)
    rw [show finrank F E = 2 from w] at r
    omega
  let A := Finset.univ.filter fun x => l x ≠ 0
  let B := fun e : E => A.filter fun x => x ∈ e.val.ker
  have sm (e : E) (m : e ∈ pts E) : (B e).card ≤ 2 := by
    have ne : e ≠ 0 := (mem_pts (x:=e)).mp m
    apply half_small
    obtain ⟨v,hv⟩ := e.property
    have nv : v ∉ orth H := by
      intro h
      apply ne
      apply Subtype.ext
      change e.val = 0
      rw [← hv]
      exact h
    have s := slice_width (H:=H) nv
    have r := (rectangle (slice H v)).trans (Nat.mul_le_mul (show width (slice H v) ≤ 1 by omega)
      ((height_mono (slice_le H v)).trans ht.le))
    unfold slice at r
    rw [Submodule.finrank_map_subtype_eq,hv] at r
    exact r
  by_contra! no
  have sub : A ⊆ (pts E).biUnion B := by
    intro x hx
    have small := no x (Finset.mem_filter.mp hx).2
    by_contra miss
    have inj : Function.Injective (ev E x) := by
      intro p q he
      by_contra ne
      have z : (p-q).val x = 0 := sub_eq_zero.mpr he
      exact miss (Finset.mem_biUnion.mpr ⟨p-q,(mem_pts (x:=p-q)).mpr (sub_ne_zero.mpr ne),
        Finset.mem_filter.mpr ⟨hx,z⟩⟩)
    have eq := LinearMap.finrank_range_of_inj (f:=ev E x) inj
    exact small.not_ge (w.ge.trans eq.ge)
  have high : A.card ≤ ∑ _ ∈ pts E, 2 :=
    (Finset.card_le_card sub).trans (Finset.card_biUnion_le.trans (Finset.sum_le_sum sm))
  rw [Finset.sum_const,n,smul_eq_mul,show A.card = 8 from half_points l nz d] at high
  omega

theorem fourteen (d : finrank F H = 4) (w : width H = 2) (ht : height H = 2) :
    Cost H 14 := by
  classical
  intro J inst h f g rep
  have form : Formula H h f g := rep
  by_contra! small
  let l := fun j => (LinearMap.proj j).comp h
  have inj : Function.Injective l := by
    intro i j e
    by_contra ne
    let K := (l i).ker.map H.subtype
    have le : K ≤ H := H.map_subtype_le (l i).ker
    have dk : 3 ≤ finrank F K := by
      unfold K
      rw [Submodule.finrank_map_subtype_eq]
      exact Nat.le_of_succ_le_succ (d.ge.trans (scalar_cut (l i)))
    have wk := width_mono le
    have b := (rectangle K).trans (Nat.mul_le_mul_left _ ((height_mono le).trans ht.le))
    let t := Finset.univ.filter fun j => ∃ z : K, h (Submodule.inclusion le z) j ≠ 0
    have sup : IsSupport (h.comp (Submodule.inclusion le)) t := fun j => by simp [t]
    have omitBoth (r : J) (eq : l r = l i) : r ∉ t := by
      intro bad
      obtain ⟨⟨_,x,hx,rfl⟩,live⟩ := (sup r).mp bad
      exact live ((DFunLike.congr_fun eq x).trans (LinearMap.mem_ker.mp hx))
    have sub : t ⊆ (Finset.univ.erase i).erase j :=
      fun r m => Finset.mem_erase.mpr ⟨fun z => omitBoth j e.symm (z ▸ m),
        Finset.mem_erase.mpr ⟨fun z => omitBoth i rfl (z ▸ m),Finset.mem_univ _⟩⟩
    have sz := Finset.card_le_card sub
    rw [Finset.card_erase_of_mem (by simp [Ne.symm ne]),Finset.card_erase_of_mem
      (Finset.mem_univ _),Finset.card_univ] at sz
    have k : Formula K (h.comp (Submodule.inclusion le)) f g := fun z => rep (Submodule.inclusion le z)
    have q := surplus K (by omega) t _ _ _ (short_identity k sup)
    rw [Fintype.card_coe] at q
    omega
  obtain ⟨il,ct⟩ := binary_size (H →ₗ[F] F)
  have dd : finrank F (H →ₗ[F] F) = 4 := by rw [finrank_linearMap_self,d]
  rw [dd] at ct
  obtain ⟨u,nu,miss⟩ : ∃ u : H →ₗ[F] F, u ≠ 0 ∧ ∀ i, l i ≠ u := by
    by_contra! no
    have sub : pts (H →ₗ[F] F) ⊆ Finset.univ.image l := by
      intro x m
      obtain ⟨i,e⟩ := no x (mem_pts.mp m)
      exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,e⟩
    have sz := (Finset.card_le_card sub).trans Finset.card_image_le
    have high := pts_count (X:=H →ₗ[F] F)
    rw [dd] at high
    rw [Finset.card_univ] at sz
    omega
  obtain ⟨x,live,r⟩ := sees_two d w ht u nu
  let E : (H →ₗ[F] F) →ₗ[F] F := LinearMap.applyₗ x
  have nz : E ≠ 0 := fun z => live (DFunLike.congr_fun z u)
  let t := ones h Finset.univ x
  let q := Finset.univ.filter fun v => E v ≠ 0
  have sq : q.card = 8 := half_points E nz dd
  have lt : t.image l ⊂ q := by
    apply lt_of_le_not_ge
    · intro v m
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp m
      have b := (Finset.mem_filter.mp hi).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(show h x i ≠ 0 by rw [b]; exact one_ne_zero)⟩
    · intro sub
      have m := sub (show u ∈ q from Finset.mem_filter.mpr ⟨Finset.mem_univ _,live⟩)
      obtain ⟨i,_,e⟩ := Finset.mem_image.mp m
      exact miss i e
  have sz := Finset.card_lt_card lt
  rw [Finset.card_image_of_injective _ inj,sq] at sz
  have hi : 4 * xr x ≤ t.card := word_cost form x
  omega

end Audit43.Binary.Nineteen
end

-- BlockGap
/-! Numerical information from a lower bound on plane blocks. The
matrix spaces on the complementary supports are retained explicitly. -/
noncomputable section
namespace Audit43.Binary.Nineteen
open Module Expansion Costing Twenty
open Square (twice add_zero_iff)
open scoped Classical

variable {I : Type} {a b c : M →ₗ[F] (I → F)} {u : V}
    {Z K H : Space} {p s : Finset I}

variable {m : ℕ}

def Floor (m : ℕ) (a : M →ₗ[F] (I → F)) :=
  ∀ L : Space, ∀ q : Finset I, Fits a L q → 4 ≤ finrank F L →
    (height L ≤ 2 ∨ width L ≤ 2) → m ≤ q.card

theorem Floor.flip (pa : Floor m a) : Floor m (a.comp transpose4) := by
  intro L q fit dim sm
  apply pa (rev L) q _ (by rw [dim_rev]; exact dim)
  · unfold height at *
    rw [rev_rev]
    exact sm.symm
  rintro _ ⟨x,hx,rfl⟩
  exact fit _ hx

theorem Floor.growth (pa : Floor m a) (pos : 1 ≤ m) (fit : Fits a H s)
    (ht : height H ≤ 2) (big : 4 ≤ finrank F H) :
    m + finrank F H ≤ s.card + 4 := by
  suffices aux : ∀ n, ∀ L : Space, ∀ q, Fits a L q → height L ≤ 2 →
      n + 4 ≤ finrank F L → m + n ≤ q.card by
    have := aux (finrank F H - 4) H s fit ht (by omega)
    omega
  intro n
  induction n with
  | zero => exact fun L q f h d => pa L q f d (.inl h)
  | succ n ih =>
    intro L q f h d
    have cp := pa L q f (by omega) (.inl h)
    obtain ⟨K,le,dim,t,fk,eq⟩ := drop_label (n:=n+4) f (by omega) (by omega)
    have := ih K t fk ((height_mono le).trans h) dim
    omega

def charge (a : M →ₗ[F] (I → F)) (H : Space) (p : Finset I) :=
  finrank F ((readAt p).comp (a.comp (pack H))).range

theorem other_block (cover : ∀ i, i ∉ p → i ∈ s) (H : Space) (a : M →ₗ[F] (I → F)) :
    ∃ L : Space, Fits a L s ∧ height L + width H ≤ 4 ∧
        finrank F L + charge a H p + 4 * width H = 16 := by
  let r := (readAt p).comp (a.comp (pack H))
  let L := r.ker.map (pack H)
  have inj : Function.Injective (pack H) := by
    intro x y e
    exact funext fun j => Subtype.ext (funext fun i => congrFun (congrFun e i) j)
  have dim : finrank F L = finrank F r.ker := by
    unfold L
    rw [← LinearMap.range_domRestrict]
    exact LinearMap.finrank_range_of_inj (fun _ _ e => Subtype.ext (inj e))
  have fit : Fits a L s := by
    rintro _ ⟨x,hx,rfl⟩ i hi
    have m : i ∈ p := of_not_not fun n => hi (cover i n)
    exact congrFun (LinearMap.mem_ker.mp hx) ⟨i,m⟩
  have ht : height L ≤ finrank F (orth H) := by
    apply height_le
    rintro _ ⟨x,hx,rfl⟩ y
    have mem := Submodule.sum_mem (orth H) (t:=Finset.univ)
      (f:=fun j => y j • (x j).val) (fun j _ => (orth H).smul_mem _ (x j).property)
    have e : mv (pack H x) y = ∑ j, y j • (x j).val := by
      ext i
      simp [mv,pack,Finset.sum_apply,mul_comm]
    rwa [e]
  have eq := r.finrank_range_add_finrank_ker
  simp only [finrank_pi_fintype,Fintype.card_fin,Finset.sum_const,Finset.card_univ,
    smul_eq_mul] at eq
  have total := dims H
  exact ⟨L,fit,by omega,by change finrank F L + finrank F r.range + 4 * width H = _; omega⟩

variable [Fintype I]

theorem pay_pair (e : Exact a b c) (hq : IsSupport (c.domRestrict H) p)
    {k : ℕ} (price : Cost H k) :
    k + charge a H p + charge (b.comp transpose4) (rev H) p ≤ p.card := by
  apply pays e price hq (pack H) (transpose4.comp (pack (rev H))) (vanish H)
  intro z x y
  rw [LinearMap.comp_apply,trace_reverse,trace_cycle]
  exact vanish (rev H) ((turn H).symm z) y (transpose4 x)

theorem pay_three (pa : Start18 a) (n : Fintype.card I ≤ 42) (w : width H = 3) :
    (18 ≤ p.card → 1 ≤ charge a H p) ∧ (20 ≤ p.card → 2 ≤ charge a H p) := by
  obtain ⟨L,fit,ht,d⟩ := other_block (p:=p) (s:=pᶜ) (fun i hi => Finset.mem_compl.mpr hi) H a
  have lim := row_limits pa.flip (fits_flip fit) (show width (rev L) ≤ 1 from
    show height L ≤ 1 by omega)
  rw [dim_rev] at lim
  have sz := Finset.card_compl p
  omega

theorem lines_kept (pc : Start18 c) (hp : IsSupport (c.domRestrict H) p)
    (cp : p.card ≤ 23) (t : Finset p) : LinesHold (surviving c H p t) := by
  intro L le ht dim s hs
  obtain ⟨q,fq,sz⟩ := lost_positions hp le s hs
  have low : 18 ≤ q.card := by
    obtain ⟨K,lk,dk⟩ := take_dim L dim
    have fk : Fits c K q := fun x hx => fq x (lk hx)
    exact (row_limits pc.flip (fits_flip fk) ((height_mono lk).trans ht)).1 ((dim_rev K).trans dk)
  rw [Fintype.card_coe]
  refine ⟨by omega,fun big => ?_⟩
  obtain ⟨K,lk,dk⟩ := take_dim L big
  have fk : Fits c K q := fun x hx => fq x (lk hx)
  have := (row_limits pc.flip (fits_flip fk) ((height_mono lk).trans ht)).2.1 ((dim_rev K).trans dk)
  omega

theorem eighteen_left (e : Exact a b c) (pc : Start18 c)
    (cp : p.card ≤ 22) (hq : IsSupport (c.domRestrict H) p)
    (d : finrank F H = 4) (ht : height H = 2) (w : width H = 4) :
    18 + charge (b.comp transpose4) (rev H) p ≤ p.card := by
  let h := (readAt p).comp (c.domRestrict H)
  let f := (readAt p).comp a
  let g := (readAt p).comp b
  let l := (readAt p).comp (a.comp (pack H))
  let r := (readAt p).comp (gap H b)
  have rep (z : H) (x y : M) : tri (h z) (f x) (g y) = trABC x y z.val :=
    (restricted_identity e H p hq z x y).symm
  have zero (z : H) (x : Fin 4 → orth H) (y : M) : tri (h z) (l x) (g y) = 0 :=
    (rep z _ _).trans (vanish H z x y)
  have other (z : H) (x : M) (y : Fin 4 → orth (rev H)) : tri (h z) (f x) (r y) = 0 := by
    change tri (h z) (f x) (g (transpose4 (pack (rev H) y))) = 0
    rw [rep,trace_reverse,trace_cycle]
    exact vanish (rev H) ((turn H).symm z) y (transpose4 x)
  obtain ⟨t,f',g',size,del⟩ := two_sided_elimination h f g l r
    (fun i => (hq i).mp i.property) zero other
    (fun z x y => zero z x (transpose4 (pack (rev H) y)))
  have form : Formula H (surviving c H p t) ((readAt t).comp f') ((readAt t).comp g') := by
    intro z x y
    rw [← rep,del]
    exact Finset.sum_subtype t (fun _ => Iff.rfl) (fun i => h z i * f' x i * g' y i)
  have live : 18 ≤ t.card := by
    by_contra! bad
    exact no_seventeen form (by rw [Fintype.card_coe]; omega) d w ht
      (lines_kept pc hq (by omega) t)
  rw [Fintype.card_coe] at size
  change 18 + finrank F r.range ≤ p.card
  omega

/-- In a complementary plane block of dimension d at least five,
m+d is at most 24, and at most 23 for d at least seven. -/
theorem complementary (e : Exact a b c) (n : Fintype.card I ≤ 42)
    (pa : Start18 a) (fb : Floor m b) (fc : Floor m c) (pos : 1 ≤ m)
    (fit : Fits c H p) (ht : height H ≤ 2) (lim : p.card + m ≤ 42) :
    (4 ≤ finrank F H → m ≤ 21) ∧
    (5 ≤ finrank F H → m + finrank F H ≤ 24) ∧
    (7 ≤ finrank F H → m + finrank F H ≤ 23) := by
  classical
  obtain ⟨q,hq,qp⟩ := trim fit
  have fq : Fits c H q := fun x hx => on_actual hq ⟨x,hx⟩
  have low (d : 4 ≤ finrank F H) := fc.growth pos fq ht d
  have sub := Finset.card_le_card qp
  refine ⟨fun d => by have := low d; omega,?_⟩
  by_cases d : 5 ≤ finrank F H
  · have rect := (rectangle H).trans (Nat.mul_le_mul_left _ ht)
    have wh : width H ≤ 4 := by have := dims H; omega
    have live := low (by omega)
    have high : 3 ≤ width H := by omega
    have hh : height H = 2 := by
      by_contra ne
      have := (rectangle H).trans (Nat.mul_le_mul wh (show height H ≤ 1 by omega))
      omega
    obtain ⟨L,fL,hL,rL⟩ := other_block (p:=q) (s:=qᶜ)
      (fun i hi => Finset.mem_compl.mpr hi) (rev H) (b.comp transpose4)
    change height L + height H ≤ 4 at hL
    change finrank F L + _ + 4 * height H = 16 at rL
    have cp := Finset.card_compl q
    have spent : q.card + m ≤ charge (b.comp transpose4) (rev H) q + 38 := by
      by_cases c : 4 ≤ finrank F L
      · have := fb.flip.growth pos fL (by omega) c
        omega
      omega
    have price := retain_cost H (by omega)
    have pay := pay_pair e hq price
    by_cases t : width H = 3
    · have := (pay_three (p:=q) pa n t).2
      omega
    omega
  omega

end Audit43.Binary.Nineteen
end

-- TwoByTwo
/-! Counting rank-one and rank-two tests in a full two by two block. -/
noncomputable section
namespace Audit43.Binary.Nineteen
open Module Expansion Costing Twenty
open Square (twice add_zero_iff)
open scoped Classical
open Square

variable {I X : Type} [AddCommGroup X] [Module F X] [FiniteDimensional F X]
    [Fintype I] [Fintype X] {H : Space} {a b c : M →ₗ[F] (I → F)} {s : Finset I}

theorem sum_on (h : X →ₗ[F] (I → F)) (P : Submodule F X)
    (act : Active (h.domRestrict P)) :
    (∑ x ∈ (pts X).filter (fun x => x ∈ P), (ones h Finset.univ x).card) =
    Fintype.card I * 2 ^ (finrank F P - 1) := by
  let T := (pts X).filter (fun x => x ∈ P)
  have count (i : I) :
      (∑ x ∈ T, if h x i = 1 then 1 else 0 : ℕ) = 2 ^ (finrank F P - 1) := by
    let f := (LinearMap.proj i).comp (h.domRestrict P)
    obtain ⟨x,n⟩ := act i
    have nz : f ≠ 0 := fun e => n (DFunLike.congr_fun e x)
    let K := f.ker.map P.subtype
    have dk : finrank F K + 1 = finrank F P := by
      unfold K
      rw [Submodule.finrank_map_subtype_eq]
      exact Dual.finrank_ker_add_one_of_ne_zero nz
    have eq : (T.filter (fun x => ¬ h x i = 1)) = (pts X).filter (fun x => x ∈ K) := by
      ext y
      simp only [T,Finset.mem_filter]
      constructor
      · rintro ⟨⟨m,hy⟩,no⟩
        exact ⟨m,⟨y,hy⟩,LinearMap.mem_ker.mpr ((binary_scalar _).resolve_right no),rfl⟩
      rintro ⟨m,u,hu,rfl⟩
      have z : h u.val i = 0 := LinearMap.mem_ker.mp hu
      exact ⟨⟨m,u.property⟩,by change ¬h u.val i = 1; rw [z]; exact zero_ne_one⟩
    have all := Finset.card_filter_add_card_filter_not (s:=T) (fun x => h x i = 1)
    rw [eq] at all
    have p : T.card + 1 = 2 ^ finrank F P := card_in P
    rw [← dk,pow_succ] at p
    rw [Finset.sum_boole,Nat.cast_id,← dk,Nat.add_sub_cancel]
    have := card_in K
    omega
  change (∑ x ∈ T, (Finset.univ.filter fun i => h x i = 1).card) = _
  have cnt (x : X) : (Finset.univ.filter fun i => h x i = 1).card =
      ∑ i, if h x i = 1 then 1 else 0 := by rw [Finset.sum_boole,Nat.cast_id]
  simp_rw [cnt]
  rw [Finset.sum_comm,Finset.sum_congr rfl (fun i _ => count i),Finset.sum_const,
    Finset.card_univ,smul_eq_mul]

theorem weight_aux {Y : Type} [AddCommGroup Y] [Module F Y] [FiniteDimensional F Y]
    {E : Submodule F (X →ₗ[F] Y)} [Fintype E] (dim : finrank F E = 2)
    (sep : Separates E) (x : X) (m : x ∈ pts X) (v : ℕ)
    (high : 4 * finrank F (ev E x).range ≤ v) :
    8 + (∑ r ∈ pts E, if x ∈ r.val.ker then v else 0) ≤
    v + (∑ r ∈ pts E, if x ∈ r.val.ker then 8 else 0 : ℕ) := by
  have de := (ev E x).finrank_range_add_finrank_ker
  have pos : 0 < finrank F (ev E x).range := by
    by_contra! no
    have z := LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp (by omega :
      finrank F (ev E x).range = 0))
    exact (mem_pts (x:=x)).mp m (sep x fun r hr => DFunLike.congr_fun z ⟨r,hr⟩)
  have eq : (holes E x).card + 1 = 2 ^ finrank F (ev E x).ker := holes_count x
  rw [← Finset.sum_filter,← Finset.sum_filter,Finset.sum_const,Finset.sum_const,
    smul_eq_mul,smul_eq_mul]
  have h : ((pts E).filter (fun r => x ∈ r.val.ker)) = holes E x := by
    ext r
    simp only [holes,Finset.mem_filter,LinearMap.mem_ker]
  rw [h]
  rcases (show finrank F (ev E x).ker = 0 ∨ finrank F (ev E x).ker = 1 by omega) with t|t
  · rw [t] at eq
    rw [show (holes E x).card = 0 by omega,zero_mul]; omega
  rw [t] at eq
  rw [show (holes E x).card = 1 by omega,one_mul]; omega

set_option maxHeartbeats 500000 in
theorem block_large (e : Exact a b c) (pc : Start18 c) (hp : IsSupport (c.domRestrict H) s)
    (d : finrank F H = 4) (w : width H = 2) (ht : height H = 2) :
    19 ≤ s.card := by
  by_contra! sm
  obtain ⟨ix,_⟩ := binary_size H
  let E := (evaluate H).range
  obtain ⟨ie,_⟩ := binary_size E
  let h := (readAt s).comp (c.domRestrict H)
  let f := (readAt s).comp a
  let g := (readAt s).comp b
  have rep : Formula H h f g := restricted_identity e H s hp
  have live : Active h := fun i => (hp i).mp i.property
  let W := fun x => (ones h Finset.univ x).card
  have top : (∑ x ∈ pts H, W x) = s.card * 8 := by
    have ac : ∀ i, ∃ x : (⊤ : Submodule F H), h x.val i ≠ 0 := by
      intro i
      obtain ⟨x,n⟩ := live i
      exact ⟨⟨x,Submodule.mem_top⟩,n⟩
    have z := sum_on h ⊤ ac
    simpa [W,finrank_top,d] using z
  have count (r : E) (m : r ∈ pts E) :
      (∑ x ∈ pts H, if x ∈ r.val.ker then W x else 0) = 36 ∧
      (∑ x ∈ pts H, if x ∈ r.val.ker then 8 else 0 : ℕ) = 24 := by
    obtain ⟨v,hv⟩ := r.property
    have nv : v ∉ orth H := by
      intro t
      have ne : r ≠ 0 := (mem_pts (x:=r)).mp m
      apply ne
      apply Subtype.ext
      change r.val = 0
      rw [← hv]
      exact t
    have narrow := slice_width (H:=H) nv
    have lo := slice_dim H v
    have hi := (rectangle (slice H v)).trans
      (Nat.mul_le_mul (show width (slice H v) ≤ 1 by omega) ((height_mono (slice_le H v)).trans ht.le))
    have dk : finrank F (slice H v) = 2 := by omega
    have dr : finrank F r.val.ker = 2 := by
      unfold slice at dk
      rwa [Submodule.finrank_map_subtype_eq,hv] at dk
    have fit : Fits c (slice H v) s :=
      fun x hx => on_actual hp ⟨x,slice_le H v hx⟩
    have low := (row_limits pc fit (by omega)).1 dk
    have ar : ∀ i, ∃ x : r.val.ker, h x.val i ≠ 0 := by
      intro i
      by_contra! no
      have ft : Fits c (slice H v) (s.erase i.val) := by
        rintro _ ⟨x,hx,rfl⟩ j nj
        by_cases je : j = i.val
        · subst j
          exact no ⟨x,by rwa [← hv]⟩
        exact on_actual hp x j (fun t => nj (Finset.mem_erase.mpr ⟨je,t⟩))
      have := (row_limits pc ft (by omega)).1 dk
      rw [Finset.card_erase_of_mem i.property] at this
      omega
    have a1 := sum_on h r.val.ker ar
    have a2 := card_in r.val.ker
    rw [dr,Fintype.card_coe,show s.card = 18 by omega] at a1
    rw [dr] at a2
    rw [← Finset.sum_filter,← Finset.sum_filter,Finset.sum_const,smul_eq_mul]
    have z : ((pts H).filter fun x => x ∈ r.val.ker).card = 3 :=
      Nat.add_right_cancel (show _ + 1 = 3 + 1 from a2)
    exact ⟨a1,by rw [z]⟩
  have each (x : H) (m : x ∈ pts H) :
      8 + (∑ r ∈ pts E, if x ∈ r.val.ker then W x else 0) ≤
      W x + (∑ r ∈ pts E, if x ∈ r.val.ker then 8 else 0 : ℕ) := by
    exact weight_aux (E:=(evaluate H).range) w (separate_eval H) x m _ (word_cost rep x)
  have bound := Finset.sum_le_sum each
  have ce : (pts E).card = 3 := by
    have p := pts_count (X:=E)
    rw [show finrank F E = 2 from w] at p
    omega
  have ch := pts_count (X:=H)
  rw [d] at ch
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_comm (s:=pts H) (t:=pts E),
    Finset.sum_comm (s:=pts H) (t:=pts E),
    Finset.sum_congr rfl (fun r m => (count r m).1),
    Finset.sum_congr rfl (fun r m => (count r m).2),
    Finset.sum_const,Finset.sum_const,Finset.sum_const,top,ce] at bound
  simp only [smul_eq_mul] at bound
  omega

end Audit43.Binary.Nineteen
end

-- AutomaticFour
/-! Derive the four-space bound with the plane and triple minima separated. -/
noncomputable section
namespace Audit43.Binary.Nineteen
open Module Expansion Costing Twenty
open Square (twice add_zero_iff)
open scoped Classical

variable {I : Type} {a b c : M →ₗ[F] (I → F)} {u : V}
    {Z K H : Space} {p s : Finset I}

variable [Fintype I] {m : ℕ}

/-- The minimum possible evaluation rank of an opposite plane block
on m positions. -/
def needed (m : ℕ) := if m ≤ 17 then m-15 else if m ≤ 20 then m-16 else m-17

theorem minimum_rank (e : Exact a b c) (n : Fintype.card I ≤ 42)
    (pa : Start18 a) (fb : Floor m b) (fc : Floor m c) (pos : 1 ≤ m)
    (sz : p.card = m) (w : width H = 2) (lim : m ≤ 22) :
    needed m ≤ charge c H p := by
  classical
  obtain ⟨L,fL,hL,rL⟩ := other_block (p:=p) (s:=pᶜ)
    (fun i hi => Finset.mem_compl.mpr hi) H c
  have low := complementary e n pa fb fc pos fL (by omega)
    (by rw [Finset.card_compl]; omega)
  unfold needed
  split_ifs <;> omega

theorem advance_image (e : Exact a b c) (n : Fintype.card I ≤ 42)
    (pa : Start18 a) (pb : Start18 b) (pc : Start18 c)
    (fa : Floor m a) (fb : Floor m b) (fc : Floor m c)
    (pos : 1 ≤ m) (lim : m ≤ 22) (fit : Fits c H s) (sz : s.card ≤ m)
    (big : 4 ≤ finrank F H) (small : height H ≤ 2) : False := by
  obtain ⟨L,le,d⟩ := take_dim H big
  have fl : Fits c L s := fun x hx => fit x (le hx)
  have heightL := (height_mono le).trans small
  obtain ⟨p,hp,ps⟩ := trim fl
  have fp : Fits c L p := fun x hx => on_actual hp ⟨x,hx⟩
  have cp := le_antisymm ((Finset.card_le_card ps).trans sz) (fc L p fp d.ge (.inl heightL))
  have ht : height L = 2 := by
    by_contra ne
    have := (row_limits pc.flip (fits_flip fp) (show width (rev L) ≤ 1 from
      show height L ≤ 1 by omega)).2.2 ((dim_rev L).trans d)
    omega
  have hi : width L ≤ 4 := by have := dims L; omega
  have rect := rectangle L
  rw [ht,d] at rect
  have rr := minimum_rank e.reverse.cycle.cycle n pa.flip fc.flip fb.flip pos cp
    (show width (rev L) = 2 from ht) lim
  by_cases two : width L = 2
  · have ll := minimum_rank e.cycle n pb fc fa pos cp two lim
    have lo := pay_pair e hp (fourteen d two ht)
    have larger := (block_large e pc hp d two ht).trans cp.le
    unfold needed at *
    split_ifs at * <;> omega
  by_cases three : width L = 3
  · have f := pay_three (p:=p) pa n three
    have := pay_pair e hp (width_three d.ge three.ge)
    unfold needed at rr
    split_ifs at rr <;> omega
  have := eighteen_left e pc (by omega) hp d ht (by omega)
  unfold needed at rr
  split_ifs at rr <;> omega

theorem advance (e : Exact a b c) (n : Fintype.card I ≤ 42)
    (pa : Start18 a) (pb : Start18 b) (pc : Start18 c)
    (fa : Floor m a) (fb : Floor m b) (fc : Floor m c)
    (pos : 1 ≤ m) (lim : m ≤ 22) : Floor (m+1) c := by
  intro L s fit dim sm
  by_contra! low
  rcases sm with ht|w
  · exact advance_image e n pa pb pc fa fb fc pos lim fit (by omega) dim ht
  exact advance_image e.reverse.cycle n pb.flip pa.flip pc.flip fb.flip fa.flip fc.flip
    pos lim (fits_flip fit) (by omega) (dim.trans (dim_rev L).ge)
    (by unfold height; rw [rev_rev]; exact w)

theorem first_floor (e : Exact a b c) : Floor 1 c := by
  intro H p fit d _
  obtain ⟨q,hq,qp⟩ := trim fit
  have low := pay_pair e hq (flat H)
  have w : 1 ≤ width H := by
    by_contra! small
    have r := rectangle H
    rw [show width H = 0 by omega,zero_mul] at r
    omega
  have := Finset.card_le_card qp
  omega

theorem derive_four (e : Exact a b c) (n : Fintype.card I ≤ 42)
    (pa : Start18 a) (pb : Start18 b) (pc : Start18 c) :
    BlockFour a ∧ BlockFour b ∧ BlockFour c := by
  have all (k : ℕ) (lim : k ≤ 22) : Floor (k+1) a ∧ Floor (k+1) b ∧ Floor (k+1) c := by
    induction k with
    | zero => exact ⟨first_floor e.cycle,first_floor e.cycle.cycle,first_floor e⟩
    | succ k ih =>
      obtain ⟨fa,fb,fc⟩ := ih (by omega)
      exact ⟨advance e.cycle n pb pc pa fb fc fa (by omega) lim,
        advance e.cycle.cycle n pc pa pb fc fa fb (by omega) lim,
        advance e n pa pb pc fa fb fc (by omega) lim⟩
  have final (r : M →ₗ[F] (I → F)) (f : Floor 23 r) : BlockFour r := by
    intro L p fit sz d
    have h := f L p fit d
    by_contra! no
    have := h (by omega)
    omega
  obtain ⟨fa,fb,fc⟩ := all 22 le_rfl
  exact ⟨final a fa,final b fb,final c fc⟩

theorem automatic_four (e : Exact a b c) (n : Fintype.card I ≤ 42)
    (pa : Plane19 a) (pb : Plane19 b) (pc : Plane19 c) :
    BlockFour a ∧ BlockFour b ∧ BlockFour c :=
  derive_four e n pa.start pb.start pc.start

end Audit43.Binary.Nineteen
end

noncomputable section
namespace Audit43.Binary.Boundary
open Module Costing Expansion Twenty Nineteen
open Square (twice add_zero_iff)
open scoped Classical

-- QuotientLine
/-! Project away a line of outputs. At most one dimension of a space without a ruling plane can be lost. -/
section
variable {Z K : Space} {I : Type} {a b c : M →ₗ[F] (I → F)}
    {h : Z →ₗ[F] (I → F)} {s : Finset I}

def left (p : V →ₗ[F] V) : M →ₗ[F] M where
  toFun x i j := p (fun k => x k j) i
  map_add' := by
    intro x y; ext i j
    exact congrFun (map_add p (fun k => x k j) (fun k => y k j)) i
  map_smul' := by
    intro c x; ext i j
    exact congrFun (map_smul p c (fun k => x k j)) i

def right (p : V →ₗ[F] V) : M →ₗ[F] M where
  toFun x i j := ∑ k, x i k * p (unit j) k
  map_add' := by intros; ext; simp [add_mul,Finset.sum_add_distrib]
  map_smul' := by intros; ext; simp [mul_assoc,Finset.mul_sum]

theorem column_sum (p : V →ₗ[F] V) (x : V) (i : Fin 4) :
    (∑ j, x j * p (unit j) i) = p x i := by
  have h : (∑ j, x j • unit j) = x := by ext; simp [unit,Finset.sum_apply]
  have e := congrFun (congrArg p h) i
  simpa only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using e

theorem change_output (p : V →ₗ[F] V) (x y z : M) :
    trABC x (right p y) z = trABC x y (left p z) := by
  unfold trABC
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  congr 1
  change (∑ k, (∑ l, y j l * p (unit k) l) * z k i) =
    ∑ l, y j l * p (fun k => z k i) l
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro l _
  rw [← column_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl; intro k _
  rw [mul_assoc,mul_comm (p (unit k) l)]

theorem right_sum (p : V →ₗ[F] V) (y : M) :
    right p y = ∑ j, ∑ k, y j k • ruling (fun l => p (unit l) k) (unit j) := by
  ext i l
  simp [right,Finset.sum_apply,ruling,unit,ite_mul,mul_ite]

theorem by_units (v y : V) :
    ruling v y = ∑ k, v k • ruling (unit k) y := by
  ext i j
  simp [Finset.sum_apply,ruling,unit,mul_ite,mul_comm]

theorem erase_line {v : V} {p : V →ₗ[F] V} (hp : p.ker = Submodule.span F {v})
    (i : I) (off : ∀ j, Square.out b i j ∈ Submodule.span F {v}) (y : M) :
    b (right p y) i = 0 := by
  rw [right_sum,map_sum,Finset.sum_apply]
  apply Finset.sum_eq_zero
  intro j _
  rw [map_sum,Finset.sum_apply]
  apply Finset.sum_eq_zero
  intro k _
  rw [map_smul,Pi.smul_apply,by_units,map_sum,Finset.sum_apply]
  have z := congrFun (LinearMap.mem_ker.mp (show Square.out b i j ∈ p.ker by
    rw [hp]; exact off j)) k
  rw [← column_sum] at z
  simp only [map_smul]
  rw [show (∑ l, ((p (unit l) k) • b (ruling (unit l) (unit j))) i) = 0 from by
    simp only [Pi.smul_apply,smul_eq_mul,mul_comm (p _ k)]
    exact z,smul_zero]

theorem cost_13 (Z : Space) (big : 4 ≤ finrank F Z) : Cost Z 13 := by
  by_cases w : 3 ≤ width Z
  · exact weak (width_three big w) (by decide)
  by_cases t : 2 ≤ width Z
  · exact weak (retain_cost Z (by omega)) (by omega)
  have r := (rectangle Z).trans (Nat.mul_le_mul_right _ (show width Z ≤ 1 by omega))
  exact weak (height_three big (by omega)) (by decide)

theorem many_images [Fintype I] (rep : Formula Z h a b)
    (big : 5 ≤ finrank F Z) (free : NoRuling Z) (cs : s.card ≤ 12)
    {v : V} (nv : v ≠ 0) (off : ∀ i ∉ s, ∀ j, Square.out b i j ∈ Submodule.span F {v}) :
    False := by
  let L := Submodule.span F {v}
  obtain ⟨Q,co⟩ := L.exists_isCompl
  let p := Q.projection L co.symm
  have hp : p.ker = L := Submodule.ker_projection co.symm
  let f := (left p).domRestrict Z
  let K := f.ker.map Z.subtype
  have ht : height K ≤ 1 := by
    refine (height_le (P:=L) ?_).trans_eq (finrank_span_singleton nv)
    rintro _ ⟨x,hx,rfl⟩ t
    have sub : ∀ j, (fun k => x.val k j) ∈ L := by
      intro j
      rw [← hp]
      exact LinearMap.mem_ker.mpr (funext fun i =>
        congrFun (congrFun (LinearMap.mem_ker.mp hx) i) j)
    have e : mv x.val t = ∑ j, t j • (fun k => x.val k j) := by
      ext k; simp [mv,Finset.sum_apply,mul_comm]
    change mv x.val t ∈ L
    rw [e]
    exact Submodule.sum_mem L (fun j _ => L.smul_mem _ (sub j))
  have k : finrank F f.ker ≤ 1 := by
    by_contra! hi
    have d := dim_rev K
    unfold K at d; rw [Submodule.finrank_map_subtype_eq] at d
    have m : NoRuling (rev K) := (free.sub (Z.map_subtype_le f.ker)).reverse
    change width (rev K) ≤ 1 at ht
    have := m.wide (by unfold K at *; omega)
    omega
  have d := f.finrank_range_add_finrank_ker
  obtain ⟨r,hr⟩ := LinearMap.exists_rightInverse_of_surjective f.rangeRestrict
    (LinearMap.range_eq_top.mpr (by rintro ⟨_,x,rfl⟩; exact ⟨x,rfl⟩))
  have low := cost_13 f.range (by omega)
  have bnd := low s ((readAt s).comp (h.comp r)) ((readAt s).comp a)
    ((readAt s).comp (b.comp (right p))) (by
      intro z x y
      have eq : left p (r z).val = z.val := congrArg Subtype.val (DFunLike.congr_fun hr z)
      rw [← eq,← change_output,rep]
      let w := fun i => h (r z) i * a x i * b (right p y) i
      change ∑ i, w i = ∑ i : s, w i.val
      rw [← Finset.sum_subtype s (fun _ => Iff.rfl) w]
      symm
      exact Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => by
        unfold w; rw [erase_line hp i (off i hi),mul_zero]))
  rw [Fintype.card_coe] at bnd
  omega
end

-- Eight
/-! At a small triple the eight remaining positions are coordinates on the unused inputs. -/
section
variable {Z K : Space} {I : Type} {a b c : M →ₗ[F] (I → F)}
    {h : Z →ₗ[F] (I → F)} {s : Finset I}

variable [Fintype I]

theorem hits_vanish (rep : Formula Z h a b) (le : K ≤ Z)
    (sup : IsSupport (h.comp (Submodule.inclusion le)) s)
    (cost : Cost K s.card) (t : Fin 4 → orth K) (i : I) (m : i ∈ s) :
    a (pack K t) i = 0 := by
  let k := h.comp (Submodule.inclusion le)
  let r := (readAt s).comp (a.comp (pack K))
  let g := (readAt s).comp k
  let f := (readAt s).comp a
  let l := (readAt s).comp b
  have rk : Formula K k a b := fun z => rep (Submodule.inclusion le z)
  have act : ∀ i : s, ∃ z, g z i ≠ 0 := fun j => (sup j).mp j.property
  have sh := short_identity rk sup
  obtain ⟨p,f',l',size,del⟩ := two_sided_elimination g f l r (0 : M →ₗ[F] (s → F))
    act (fun z x y => (sh z _ y).symm.trans (vanish K z x y))
    (by intros; simp [tri]) (by intros; simp [tri])
  have lo := cost p ((readAt p).comp g) ((readAt p).comp f') ((readAt p).comp l') (by
    intro z x y
    rw [show trABC _ _ _ = tri (g z) (f x) (l y) from sh z x y,del]
    exact Finset.sum_subtype p (fun _ => Iff.rfl) (fun i => g z i * f' x i * l' y i))
  rw [Fintype.card_coe] at size lo
  have zr : r = 0 := LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp (by omega))
  exact congrFun (DFunLike.congr_fun zr t) ⟨i,m⟩

def Coords (K : Space) (a : M →ₗ[F] (I → F)) (s : Finset I) : Prop :=
  ∀ w : I → F, onSet sᶜ w → ∃ t : Fin 4 → orth K, a (pack K t) = w

theorem coordinates (rep : Formula Z h a b) (base : Base Z)
    (n : Fintype.card I = 20) (w : width Z = 4)
    (le : K ≤ Z) (d : finrank F K = 3) (wk : width K ≤ 2) (ht : height K ≤ 2)
    (sup : IsSupport (h.comp (Submodule.inclusion le)) s) :
    s.card = 12 ∧ width K = 2 ∧ Coords K a s ∧
    (∀ t : Fin 4 → orth K, ∀ i ∈ s, a (pack K t) i = 0) := by
  have bd := (rectangle K).trans (Nat.mul_le_mul wk ht)
  have two : width K = 2 := by
    by_contra ne
    have := (rectangle K).trans (Nat.mul_le_mul (show width K ≤ 1 by omega) ht)
    omega
  have price := surplus K (by omega)
  have high := eight_miss rep base ht s
    (fun i m _ hu v => gap_ruling rep le (by omega) (by omega) ((sup i).mp m) hu v)
  have sh : Formula K (h.comp (Submodule.inclusion le)) a b := fun z => rep (Submodule.inclusion le z)
  have low := price s _ _ _ (short_identity sh sup)
  rw [Fintype.card_coe] at low
  have dead := hits_vanish rep le sup (weak price (by omega))
  refine ⟨by omega,two,?_,dead⟩
  let r := a.comp (pack K)
  let q := (readAt sᶜ).comp r
  have eq : q.ker = r.ker := by
    ext x
    constructor
    · intro m
      apply LinearMap.mem_ker.mpr
      ext i
      by_cases hi : i ∈ s
      · exact dead x _ hi
      exact congrFun (LinearMap.mem_ker.mp m) ⟨i,Finset.mem_compl.mpr hi⟩
    intro m
    apply LinearMap.mem_ker.mpr
    exact funext fun i => congrFun (LinearMap.mem_ker.mp m) i.val
  have hi : 4 * width Z ≤ finrank F r.range + 4 * width K := directions rep
  have fq := q.finrank_range_add_finrank_ker
  rw [eq] at fq
  have fr := r.finrank_range_add_finrank_ker
  have sur : Function.Surjective q := LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq
    (le_antisymm (Submodule.finrank_le _) (by rw [finrank_pi,Fintype.card_coe,Finset.card_compl]; omega)))
  intro u hu
  obtain ⟨t,et⟩ := sur (readAt sᶜ u)
  refine ⟨t,funext fun i => ?_⟩
  by_cases m : i ∈ s
  · exact (dead t _ m).trans (hu _ (by simpa using m)).symm
  exact congrFun et ⟨i,Finset.mem_compl.mpr m⟩

theorem isolate (rep : Formula Z h a b) (co : Coords K a s)
    {i : I} (m : i ∉ s) (j : Fin 4) :
    ∃ t : orth K, ∀ z : Z, evaluate Z t.val z = h z i • Square.out b i j := by
  obtain ⟨A,ha⟩ := co (fun l => if l = i then 1 else 0)
    (by intro l hl; simp only [ite_eq_right_iff]; rintro rfl; exact (hl (Finset.mem_compl.mpr m)).elim)
  refine ⟨A j,fun z => ?_⟩
  ext k
  change mv z.val (fun l => pack K A l j) k = _
  rw [← probe,rep,ha]
  simp [tri,Square.out]

theorem separates_T (w : width Z = 4) : Function.Injective (evaluate Z) := by
  have d := dims Z
  exact LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp (by change finrank F (orth Z) = 0; omega))
end

-- Mask
/-! The eight coordinates permit arbitrary coordinatewise masks. Swapping the two labels gives a symmetric evaluation identity. -/
section
variable {Z K : Space} {I : Type} {a b c : M →ₗ[F] (I → F)}
    {h : Z →ₗ[F] (I → F)} {s : Finset I}

variable {t r u v : V} {i j : I}

structure Axis (h : Z →ₗ[F] (I → F)) (K : Space) (t v : V) (i : I) : Prop where
  mem : t ∈ orth K
  nt : t ≠ 0
  nv : v ≠ 0
  ev : ∀ z : Z, evaluate Z t z = h z i • v

theorem Axis.neq (act : Active h) (ht : Axis h K t v i)
    (hr : Axis h K r u j) (ne : v ≠ u) : t ≠ r := by
  rintro rfl
  obtain ⟨z,hz⟩ := act i
  have eq := (ht.ev z).symm.trans (hr.ev z)
  rw [(binary_scalar _).resolve_left hz,one_smul] at eq
  rcases binary_scalar (h z j) with e|e
  · rw [e,zero_smul] at eq; exact ht.nv eq
  rw [e,one_smul] at eq
  exact ne eq

theorem Axis.different (act : Active h) (ht : Axis h K t v i)
    (hr : Axis h K r u j) (ne : v ≠ u) (repdim : finrank F (orth K) = 2)
    (big : 5 ≤ finrank F Z) (base : Base Z) :
    ¬ Same h i j := by
  intro eq
  let f := (LinearMap.proj i).comp h
  let L := f.ker.map Z.subtype
  have inc : L ≤ Z := Z.map_subtype_le _
  have high : 4 ≤ finrank F L := by
    have e := f.finrank_range_add_finrank_ker
    have b := Submodule.finrank_le f.range
    rw [finrank_self] at b
    unfold L
    rw [Submodule.finrank_map_subtype_eq]
    omega
  have anti : orth K ≤ orth L := by
    intro w hw
    apply mem_orth.mpr
    rintro _ ⟨x,hx,rfl⟩
    have z : h x i = 0 := hx
    have a : evaluate Z t x = 0 := by rw [ht.ev,z,zero_smul]
    have b : evaluate Z r x = 0 := by rw [hr.ev,← eq x,z,zero_smul]
    change evaluate Z w x = 0
    by_cases nw : w = 0
    · rw [nw,map_zero]; rfl
    by_cases wt : t = w
    · rwa [← wt]
    by_cases wr : r = w
    · rwa [← wr]
    rw [← Square.Pencil.third repdim ht.mem hr.mem hw ht.nt hr.nt nw
      (ht.neq act hr ne) wt wr,map_add,LinearMap.add_apply,a,b,add_zero]
  have h1 := Submodule.finrank_mono anti
  have h2 := dims L
  have h3 := (base.four L inc high).1
  omega

def masked (h : Z →ₗ[F] (I → F)) (a : M →ₗ[F] (I → F)) (x : Z) (A : M) :=
  h x * a A

theorem mask_eval [Fintype I] (rep : Formula Z h a b) (x y : Z) (A B C : M)
    (b1 : a B = masked h a x A) (c1 : a C = masked h a y A) (k : Fin 4) :
    evaluate Z (fun l => B l k) y = evaluate Z (fun l => C l k) x := by
  ext l
  change mv y.val (fun j => B j k) l = mv x.val (fun j => C j k) l
  rw [← probe,← probe,rep,rep,b1,c1]
  simp only [tri,masked,Pi.mul_apply]
  exact Finset.sum_congr rfl fun i _ => by rw [mul_left_comm (h y i)]

theorem mask_idem [Fintype I] (rep : Formula Z h a b) (x : Z) (A B : M)
    (e : a B = masked h a x A) (k : Fin 4) :
    evaluate Z (fun l => B l k) x = evaluate Z (fun l => A l k) x := by
  ext l
  change mv x.val (fun j => B j k) l = mv x.val (fun j => A j k) l
  rw [← probe,← probe,rep,rep,e]
  simp only [tri,masked,Pi.mul_apply]
  exact Finset.sum_congr rfl fun i _ => by rcases binary_scalar (h x i) with e|e <;> simp [e]

theorem either_coord (act : Active h) (ht : Axis h K t v i)
    (hr : Axis h K r u j) (ne : v ≠ u) (d : finrank F (orth K) = 2)
    (x : Z) (hx : h x i = 0) (w : orth K) :
    evaluate Z w.val x = 0 ∨ evaluate Z w.val x = h x j • u := by
  by_cases nw : w.val = 0
  · left; rw [nw,map_zero]; rfl
  by_cases wt : t = w.val
  · left; rw [← wt,ht.ev,hx,zero_smul]
  by_cases wr : r = w.val
  · right; rw [← wr,hr.ev]
  right
  rw [← Square.Pencil.third d ht.mem hr.mem w.property ht.nt hr.nt nw
    (ht.neq act hr ne) wt wr,map_add,LinearMap.add_apply,ht.ev,hr.ev,hx,zero_smul,zero_add]

theorem on_axis [Fintype I] (rep : Formula Z h a b) (act : Active h)
    (co : Coords K a s) (dead : ∀ w : Fin 4 → orth K, ∀ l ∈ s, a (pack K w) l = 0)
    (ht : Axis h K t v i) (hr : Axis h K r u j) (ne : v ≠ u)
    (d : finrank F (orth K) = 2) (df : ¬ Same h i j)
    (y : V) (l : I) (hit : a (imageRuling t y) l ≠ 0) : Same h i l := by
  let A := imageRuling t y
  have ea : A = pack K (fun k => y k • (⟨t,ht.mem⟩ : orth K)) := by
    ext m k
    exact mul_comm _ _
  have cv (x : Z) : ∃ w : Fin 4 → orth K, a (pack K w) = masked h a x A := by
    apply co
    intro m hm
    rw [masked,ea,Pi.mul_apply,dead _ m (by simpa using hm),mul_zero]
  choose w hw using cv
  by_contra notsame
  obtain ⟨x,hx,hl⟩ := separate act notsame
  obtain ⟨z,hz,hi⟩ := separate act (show ¬ Same h j i from fun f => df (fun m => (f m).symm))
  have zero (k : Fin 4) : (w x k).val = 0 := by
    have cross (q : Z) : evaluate Z (w x k).val q = evaluate Z (w q k).val x :=
      mask_eval rep x q A _ _ (hw x) (hw q) k
    have self : evaluate Z (w x k).val x = 0 := by
      have e := mask_idem rep x A _ (hw x) k
      change evaluate Z (w x k).val x = _ at e
      rw [e,ea]
      change evaluate Z (y k • t) x = _
      rw [map_smul,LinearMap.smul_apply,ht.ev,hx,zero_smul,smul_zero]
    have orthz : evaluate Z (w x k).val z = 0 := by
      have m := either_coord act hr ht ne.symm d z hz (w x k)
      rw [hi,one_smul] at m
      rcases m with a|a
      · exact a
      have n := either_coord act ht hr ne d x hx (w z k)
      rw [← cross z,a] at n
      rcases n with n|n
      · exact (ht.nv n).elim
      rcases binary_scalar (h x j) with e|e <;> rw [e] at n
      · rw [zero_smul] at n; exact (ht.nv n).elim
      rw [one_smul] at n
      exact (ne n).elim
    by_contra nw
    by_cases wt : t = (w x k).val
    · rw [← wt,ht.ev,hi,one_smul] at orthz
      exact ht.nv orthz
    by_cases wr : r = (w x k).val
    · rw [← wr,hr.ev] at self
      have r0 := cross (Classical.choose (act j))
      rw [← wr,hr.ev,(binary_scalar _).resolve_left (Classical.choose_spec (act j)),one_smul] at r0
      exact hr.nv (r0.trans ((either_coord act ht hr ne d x hx _).elim id fun f => f.trans self))
    rw [← Square.Pencil.third d ht.mem hr.mem (w x k).property ht.nt hr.nt nw
      (ht.neq act hr ne) wt wr,map_add,LinearMap.add_apply,ht.ev,hi,hr.ev,hz,
      one_smul,zero_smul,add_zero] at orthz
    exact ht.nv orthz
  have eq : pack K (w x) = 0 := by ext m k; exact congrFun (zero k) m
  have f := congrFun (hw x) l
  rw [eq,map_zero,Pi.zero_apply,masked,Pi.mul_apply,hl,one_mul] at f
  exact hit f.symm
end

-- AvoidTriple
/-! Two independent directions cannot be confined to disjoint labels on eight of the twenty survivors. -/
section
variable {Z K : Space} {I : Type} {a b c : M →ₗ[F] (I → F)}
    {h : Z →ₗ[F] (I → F)} {s : Finset I}

def marked (a : M →ₗ[F] (I → F)) (v : V) (i : I) : Prop :=
  ∃ y : V, a (imageRuling v y) i ≠ 0

def Separated (h : Z →ₗ[F] (I → F)) (a : M →ₗ[F] (I → F)) :=
  ∀ (t r : V), t ≠ 0 → r ≠ 0 → ∀ p : Finset I, p.card ≤ 8 →
    (∀ l, marked a t l → l ∈ p) → (∀ l, marked a r l → l ∈ p) →
    ∀ i j : I, ¬ Same h i j →
    (∀ l, marked a t l → Same h i l) → (∀ l, marked a r l → Same h j l) → False

variable [Fintype I]

theorem find_axis (rep : Formula Z h a b) (act : Active h) (co : Coords K a s)
    (big : 5 ≤ finrank F Z) (free : NoRuling Z) (cs : s.card ≤ 12)
    {v : V} (nv : v ≠ 0) :
    ∃ (t w : V) (i : I), Axis h K t w i ∧ w ≠ v := by
  obtain ⟨i,hi,j,no⟩ : ∃ i ∉ s, ∃ j, Square.out b i j ∉ Submodule.span F {v} := by
    by_contra! bad
    exact many_images rep big free cs nv bad
  have nz : Square.out b i j ≠ 0 := fun e => no (e.symm ▸ Submodule.zero_mem _)
  obtain ⟨t,e⟩ := isolate rep co hi j
  have nt : t.val ≠ 0 := by
    obtain ⟨z,n⟩ := act i
    intro eq
    have m := e z
    rw [eq,map_zero,LinearMap.zero_apply,(binary_scalar _).resolve_left n,one_smul] at m
    exact nz m.symm
  exact ⟨t.val,_,i,⟨t.property,nt,nz,e⟩,fun he => no (he.symm ▸
    Submodule.subset_span (Set.mem_singleton v))⟩

theorem no_rectangle (rep : Formula Z h a b) (base : Base Z)
    (n : Fintype.card I = 20) (w : width Z = 4) (free : NoRuling Z)
    (act : Active h) (sep : Separated h a) : NoSmallTriple Z := by
  intro K le d wk
  by_contra! lt
  let k := h.comp (Submodule.inclusion le)
  let s := Finset.univ.filter fun i => ∃ z, k z i ≠ 0
  have sup : IsSupport k s := fun i => by simp [s]
  obtain ⟨cs,two,co,dead⟩ := coordinates rep base n w le d wk (by omega) sup
  have dk : finrank F (orth K) = 2 := by have := dims K; omega
  obtain ⟨v₀,nz⟩ := exists_ne (0 : V)
  obtain ⟨t,v,i,ht,_⟩ := find_axis rep act co base.dim free cs.le nz
  obtain ⟨r,u,j,hr,ne⟩ := find_axis rep act co base.dim free cs.le ht.nv
  have df := ht.different act hr ne.symm dk base.dim base
  have sub (x : V) (hx : x ∈ orth K) (l : I) (hit : marked a x l) : l ∈ sᶜ := by
    obtain ⟨y,m⟩ := hit
    have eq : imageRuling x y = pack K (fun k => y k • (⟨x,hx⟩ : orth K)) := by
      ext l k; exact mul_comm _ _
    rw [eq] at m
    exact Finset.mem_compl.mpr fun g => m (dead _ _ g)
  refine sep t r ht.nt hr.nt sᶜ (by rw [Finset.card_compl]; omega)
    (sub _ ht.mem) (sub _ hr.mem) i j df ?_ ?_
  · rintro l ⟨y,m⟩
    exact on_axis rep act co dead ht hr ne.symm dk df y l m
  rintro l ⟨y,m⟩
  exact on_axis rep act co dead hr ht ne dk (fun e => df fun z => (e z).symm) y l m

/-- A dropped term is a linear combination of the remaining label-input products.
On a ruling with a single label, that label is preserved. -/
def Reconstruct {J : Type} [Fintype J] (h : Z →ₗ[F] (I → F)) (a : M →ₗ[F] (I → F))
    (f : J → I) (p : Finset I) :=
  ∀ i ∈ p, (∃ z, h z i ≠ 0) ∧ ∃ w : J → F, ∀ z x,
    h z i * a x i = ∑ j, h z (f j) * a x (f j) * w j

variable {J : Type} [Fintype J]

def restrictTo (f : J → I) : (I → F) →ₗ[F] (J → F) := LinearMap.pi (fun i => LinearMap.proj (f i))

omit [Fintype I] in
theorem inherit_label (f : J → I) (p : Finset I) (rest : Reconstruct h a f p)
    (t : V) (i : J)
    (only : ∀ j, marked ((restrictTo f).comp a) t j → Same ((restrictTo f).comp h) i j)
    (l : I) (m : l ∈ p) (use : marked a t l) : Same h (f i) l := by
  obtain ⟨live,w,eq⟩ := rest l m
  obtain ⟨y,ny⟩ := use
  have aux (z) (hz : h z (f i) = 0) : h z l = 0 := by
    apply (mul_eq_zero.mp (show h z l * a (imageRuling t y) l = 0 from ?_)).resolve_right ny
    rw [eq]
    apply Finset.sum_eq_zero
    intro j _
    by_cases n : a (imageRuling t y) (f j) = 0
    · rw [n,mul_zero,zero_mul]
    have e : h z (f i) = h z (f j) := only j ⟨y,n⟩ z
    rw [← e,hz,zero_mul,zero_mul]
  obtain ⟨v,hv⟩ := live
  have vi := (binary_scalar _).resolve_left (mt (aux v) hv)
  have vl := (binary_scalar _).resolve_left hv
  intro z
  rcases binary_scalar (h z (f i)) with e|e
  · exact e.trans (aux z e).symm
  have d := aux (z+v) (by rw [map_add,Pi.add_apply,e,vi]; exact twice _)
  rw [map_add,Pi.add_apply,vl] at d
  exact e.trans ((add_zero_iff _ _).mp d).symm

theorem large_ruling (pa : Plane20 a) (t : V) (nt : t ≠ 0)
    (p : Finset I) (use : ∀ i, marked a t i → i ∈ p) : 26 ≤ p.card := by
  have step : Lower (a.comp (imageRuling t)) 3 24 :=
    next_lower (pa t nt).2 (by intro m he hh; change m ≤ 7*(m-20) at hh; omega)
  have high : Lower (a.comp (imageRuling t)) 4 26 :=
    next_lower step (by intro m he hh; change m ≤ 15*(m-24) at hh; omega)
  apply high ⊤ (by rw [finrank_top,vdim])
  intro y i hi
  exact of_not_not fun n => hi (use i ⟨y.val,n⟩)

theorem restored (pa : Plane20 a) (f : J → I) {p : Finset I}
    (rest : Reconstruct h a f p) (cs : s.card ≤ 20) (cp : p.card ≤ 2)
    (cover : ∀ l, l ∈ s ∨ l ∈ p ∨ ∃ j, f j = l)
    :
    Separated ((restrictTo f).comp h) ((restrictTo f).comp a) := by
  intro t r nt nr q cq st sr i j diff ti rj
  let D := p ∪ q.image f
  let U := D.filter (marked a t)
  let W := D.filter (marked a r)
  have drop (x : V) (nx : x ≠ 0)
      (sx : ∀ l, marked ((restrictTo f).comp a) x l → l ∈ q) :
      6 ≤ (D.filter (marked a x)).card := by
    have lo := large_ruling pa x nx (s ∪ D.filter (marked a x)) (by
      intro l ml
      rcases cover l with m|m|⟨k,rfl⟩
      · exact Finset.mem_union_left _ m
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_union_left _ m,ml⟩)
      exact Finset.mem_union_right _ (Finset.mem_filter.mpr
        ⟨Finset.mem_union_right _ (Finset.mem_image.mpr ⟨k,sx k ml,rfl⟩),ml⟩))
    have := Finset.card_union_le s (D.filter (marked a x))
    omega
  have d : Disjoint U W := by
    apply Finset.disjoint_left.mpr
    intro l m n
    obtain ⟨dl,u⟩ := Finset.mem_filter.mp m
    obtain ⟨_,v⟩ := Finset.mem_filter.mp n
    apply diff
    rcases Finset.mem_union.mp dl with z|z
    · exact fun x => (inherit_label f p rest t i ti l z u x).trans
        (inherit_label f p rest r j rj l z v x).symm
    obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp z
    exact fun x => (ti k u x).trans (rj k v x).symm
  have sub : U ∪ W ⊆ D := Finset.union_subset (Finset.filter_subset ..) (Finset.filter_subset ..)
  have size := Finset.card_le_card sub
  rw [Finset.card_union_of_disjoint d] at size
  have low : 6 ≤ U.card := drop t nt st
  have low' : 6 ≤ W.card := drop r nr sr
  have up : D.card ≤ 10 := (Finset.card_union_le _ _).trans
    (Nat.add_le_add cp (Finset.card_image_le.trans cq))
  omega
end

-- Star
/-! Four pairwise intersecting binary affine lines of distinct directions have a common point. -/
section
variable {Z K : Space} {I : Type} {a b c : M →ₗ[F] (I → F)}
    {h : Z →ₗ[F] (I → F)} {s : Finset I}

variable {J : Type} {v F₀ : J → V}

def Has (v F₀ : J → V) (j : J) (w : V) := F₀ j = w ∨ F₀ j + v j = w

theorem Has.pair {i : J} {x : V} (m : Has v F₀ i x) :
    ∀ y, Has v F₀ i y ↔ y = x ∨ y = x + v i := by
  intro y
  rcases m with e|e <;> rw [← e]
  · unfold Has; grind
  rw [add_assoc,twice,add_zero]
  unfold Has
  grind

theorem star (D : Finset J) (n : 4 ≤ D.card) (inj : Function.Injective v)
    
    (meet : ∀ i ∈ D, ∀ j ∈ D, ∃ w, Has v F₀ i w ∧ Has v F₀ j w) :
    ∃ w, ∀ j ∈ D, Has v F₀ j w := by
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0 < D.card by omega)
  by_contra! no
  let x := F₀ i
  let y := F₀ i + v i
  obtain ⟨j,hj,nj⟩ := no x
  obtain ⟨k,hk,nk⟩ := no y
  have jy : Has v F₀ j y := by
    obtain ⟨z,m,l⟩ := meet i hi j hj
    rcases m with rfl|rfl
    · exact (nj l).elim
    exact l
  have kx : Has v F₀ k x := by
    obtain ⟨z,m,l⟩ := meet i hi k hk
    rcases m with rfl|rfl
    · exact l
    exact (nk l).elim
  have eq : y + v j = x + v k := by
    obtain ⟨z,m,l⟩ := meet j hj k hk
    exact (((jy.pair z).mp m).resolve_left (fun h => nk (h ▸ l))).symm.trans
      (((kx.pair z).mp l).resolve_left (fun h => nj (h ▸ m)))
  have sub : D ⊆ {i,j,k} := by
    intro l hl
    obtain ⟨z,m,r⟩ := meet i hi l hl
    rcases m with rfl|rfl
    · change Has v F₀ l x at r
      obtain ⟨q,qj,ql⟩ := meet j hj l hl
      have e := ((r.pair q).mp ql).resolve_left fun e => nj (e ▸ qj)
      rcases (jy.pair q).mp qj with g|g
      · have h : v l = v i := add_left_cancel (e.symm.trans g : x + v l = x + v i)
        simp [inj h]
      have h : v l = v k := add_left_cancel (e.symm.trans (g.trans eq))
      simp [inj h]
    change Has v F₀ l y at r
    obtain ⟨q,qk,ql⟩ := meet k hk l hl
    have e := ((r.pair q).mp ql).resolve_left fun e => nk (e ▸ qk)
    rcases (kx.pair q).mp qk with g|g
    · have yi : y + v i = x := by unfold y x; rw [add_assoc,twice,add_zero]
      have h : v l = v i := add_left_cancel (e.symm.trans (g.trans yi.symm))
      simp [inj h]
    have h : v l = v j := add_left_cancel (e.symm.trans (g.trans eq.symm))
    simp [inj h]
  have a := Finset.card_le_card sub
  have b : ({i,j,k} : Finset J).card ≤ 3 := by
    have h := Finset.card_insert_le i ({j,k} : Finset J)
    have g := Finset.card_insert_le j ({k} : Finset J)
    rw [Finset.card_singleton] at g
    omega
  omega

def single (j : J) : J → F := fun i => if i = j then 1 else 0

theorem on_singles [Fintype J] (f g : (J → F) →ₗ[F] V)
    (eq : ∀ i, f (single i) = g (single i)) : f = g := by
  apply LinearMap.ext
  intro x
  have e : (∑ i, x i • single i) = x := by ext; simp [single,Finset.sum_apply]
  rw [← e,map_sum,map_sum]
  exact Finset.sum_congr rfl (fun i _ => by rw [map_smul,map_smul,eq])

theorem hyperplane {X : Type} [AddCommGroup X] [Module F X] [FiniteDimensional F X]
    (D : Submodule F X) (d : finrank F X = finrank F D + 1) :
    ∃ l : X →ₗ[F] F, D = l.ker := by
  have r := Subspace.finrank_add_finrank_dualAnnihilator_eq D
  have pos : 0 < finrank F D.dualAnnihilator := by omega
  let : Nontrivial ↥(D.dualAnnihilator) := (Module.finrank_pos_iff (R:=F) (M:=↥(D.dualAnnihilator))).mp pos
  obtain ⟨l,n⟩ := exists_ne (0 : D.dualAnnihilator)
  have nz : l.val ≠ 0 := fun e => n (Subtype.ext e)
  refine ⟨l.val,Submodule.eq_of_le_of_finrank_le ?_ ?_⟩
  · exact fun x hx => LinearMap.mem_ker.mpr ((Submodule.mem_dualAnnihilator l.val).mp l.property x hx)
  have := Dual.finrank_ker_add_one_of_ne_zero nz
  omega
end

-- Diagonal
/-! Pointwise membership in the five-dimensional span forces membership as a linear map. -/
section
variable {Z K : Space} {I : Type} {a b c : M →ₗ[F] (I → F)}
    {h : Z →ₗ[F] (I → F)} {s : Finset I}

variable {J : Type} [Fintype J]

def paint (v : J → V) (d : J → F) : (J → F) →ₗ[F] V :=
  ∑ j, (LinearMap.proj j).smulRight (d j • v j)

theorem paint_on (v : J → V) (d : J → F) (j : J) :
    paint v d (single j) = d j • v j := by
  simp [paint,LinearMap.sum_apply,single,ite_smul]

theorem diagonal (v : J → V) (inj : Function.Injective v)
    (p : V →ₗ[F] (J → F)) (one : Function.Injective p) (n : Fintype.card J = 5)
    (rare : ∀ i j : J, single i ∈ p.range → single j ∈ p.range → i = j)
    (X : V →ₗ[F] V)
    (pt : ∀ t, ∃ d : J → F, X t = paint v d (p t)) :
    ∃ d, ∀ t, X t = paint v d (p t) := by
  obtain ⟨l,eq⟩ := hyperplane p.range (by rw [finrank_pi,n,LinearMap.finrank_range_of_inj one,vdim])
  obtain ⟨q,hq⟩ := p.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr one)
  let g := X.comp q
  have at_p (t) : g (p t) = X t := congrArg X (DFunLike.congr_fun hq t)
  have loc (y) (hy : l y = 0) : ∃ d, g y = paint v d y := by
    obtain ⟨t,rfl⟩ : y ∈ p.range := eq.symm ▸ LinearMap.mem_ker.mpr hy
    rw [at_p]
    exact pt t
  let D := Finset.univ.filter (fun j => l (single j) = 1)
  have many : 4 ≤ D.card := by
    have few : Dᶜ.card ≤ 1 := by
      apply Finset.card_le_one.mpr
      have inD (j) (m : j ∈ Dᶜ) : single j ∈ p.range := by
        rw [eq,LinearMap.mem_ker]
        apply (binary_scalar _).resolve_right
        intro e
        exact Finset.mem_compl.mp m (Finset.mem_filter.mpr ⟨Finset.mem_univ _,e⟩)
      exact fun i hi j hj => rare i j (inD i hi) (inD j hj)
    rw [Finset.card_compl,n] at few
    omega
  have meet : ∀ i ∈ D, ∀ j ∈ D, ∃ w,
      Has v (fun k => g (single k)) i w ∧ Has v (fun k => g (single k)) j w := by
    intro i hi j hj
    obtain ⟨d,e⟩ := loc (single i + single j) (by
      rw [map_add,(Finset.mem_filter.mp hi).2,(Finset.mem_filter.mp hj).2]; exact twice _)
    rw [map_add,map_add,paint_on,paint_on] at e
    have same : g (single i) + d i • v i = g (single j) + d j • v j := by
      apply (add_zero_iff _ _).mp
      rw [add_add_add_comm,e,twice]
    refine ⟨g (single i) + d i • v i,?_,?_⟩
    · exact (show Has v (fun k => g (single k)) i (g (single i) + d i • v i) by
        rcases binary_scalar (d i) with e|e <;> simp [Has,e])
    rw [same]
    rcases binary_scalar (d j) with e|e <;> simp [Has,e]
  obtain ⟨w,hw⟩ := star D many inj meet
  let f := g + l.smulRight w
  have ds (j : J) : ∃ e : F, f (single j) = e • v j := by
    change ∃ e : F, g (single j) + l (single j) • w = e • v j
    rcases binary_scalar (l (single j)) with z|z
    · obtain ⟨d,b⟩ := loc _ z
      exact ⟨d j,by rw [z,zero_smul,add_zero,b,paint_on]⟩
    rw [z,one_smul]
    rcases hw j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,z⟩) with e|e
    · exact ⟨0,by rw [← e,twice,zero_smul]⟩
    exact ⟨1,by rw [← e,← add_assoc,twice,zero_add,one_smul]⟩
  choose d hd using ds
  have same := on_singles f (paint v d) (fun j => (hd j).trans (paint_on _ _ _).symm)
  refine ⟨d,fun t => ?_⟩
  have z : l (p t) = 0 := LinearMap.mem_ker.mp (eq ▸ LinearMap.mem_range_self p t)
  rw [← same]
  change X t = g (p t) + l (p t) • w
  rw [at_p,z,zero_smul,add_zero]

def pattern (c : Basis J F Z) : V →ₗ[F] (J → F) :=
  LinearMap.pi fun j => dot (rowBits (c j))

omit [Fintype J] in
theorem digits (c : Basis J F Z) (v : J → V)
    (thin : ∀ j, Thin (evaluate Z).range (c j) (v j)) (t : V) (j : J) :
    evaluate Z t (c j) = pattern c t j • v j := by
  have e := (outer_bits (c.ne_zero j) (thin j)).2.2
  change mv (c j).val t = dot (rowBits (c j)) t • _
  rw [e,mv_simple]

omit [Fintype J] in
theorem pattern_inj (c : Basis J F Z) (v : J → V)
    (thin : ∀ j, Thin (evaluate Z).range (c j) (v j)) (w : width Z = 4) :
    Function.Injective (pattern c) := by
  intro t r e
  apply separates_T w
  apply c.ext
  intro j
  rw [digits c v thin,digits c v thin,e]
end

-- FiveGroups
/-! Restrictions on the two remaining factors at four positions of one rank-one test. -/
section
variable {Z K : Space} {I : Type} {a b c : M →ₗ[F] (I → F)}
    {h : Z →ₗ[F] (I → F)} {s : Finset I}

variable {J : Type} {d : Basis J F Z} {v : J → V} {S : J → Finset I}

structure Groups (h : Z →ₗ[F] (I → F)) (d : Basis J F Z) (v : J → V) (S : J → Finset I) : Prop where
  live : ∀ j, v j ≠ 0
  inj : Function.Injective v
  thin : ∀ j, Thin (evaluate Z).range (d j) (v j)
  card : ∀ j, (S j).card = 4
  part : ∀ i, ∃! j, i ∈ S j
  hit : ∀ j i, i ∈ S j ↔ h (d j) i ≠ 0

theorem Groups.active (g : Groups h d v S) {j : J} {i : I} (m : i ∈ S j) :
    h (d j) i = 1 := (binary_scalar _).resolve_left ((g.hit j i).mp m)

theorem Groups.off (g : Groups h d v S) {j : J} {i : I} (m : i ∈ S j)
    {k : J} (ne : k ≠ j) : h (d k) i = 0 := by
  obtain ⟨l,_,eq⟩ := g.part i
  exact of_not_not fun n => ne ((eq k ((g.hit _ _).mpr n)).trans (eq j m).symm)

theorem Groups.same (g : Groups h d v S) {i l : I} {j : J} (m : i ∈ S j)
    (n : l ∈ S j) : Same h i l := by
  have eq : (LinearMap.proj i).comp h = (LinearMap.proj l).comp h := by
    apply d.ext
    intro k
    by_cases e : k = j
    · subst k; exact (g.active m).trans (g.active n).symm
    exact (g.off m e).trans (g.off n e).symm
  exact fun z => DFunLike.congr_fun eq z

variable [Fintype I]

theorem Groups.tight (g : Groups h d v S) (rep : Formula Z h a b)
    {j : J} {i : I} (m : i ∈ S j) : Square.Tight (d j) a i (Square.out b i) := by
  have eq : ones h Finset.univ (d j) = S j := by
    ext l
    simp only [ones,Finset.mem_filter,Finset.mem_univ,true_and]
    exact ⟨fun n => (g.hit _ _).mpr (n ▸ one_ne_zero),g.active⟩
  have lo := Square.word_cost rep (d j)
  have nz : Square.xr (d j) ≠ 0 := by
    intro z
    unfold Square.xr at z
    have zero := LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp z)
    exact d.ne_zero j (separate_eval Z _ fun f m => DFunLike.congr_fun zero ⟨f,m⟩)
  rw [eq,g.card] at lo
  exact Square.tight rep (by rw [eq,g.card]; omega) (g.active m)

theorem Groups.vanish (g : Groups h d v S) (rep : Formula Z h a b)
    {j : J} {i : I} (m : i ∈ S j) {t : V} (dead : evaluate Z t (d j) = 0)
    (y : V) : a (imageRuling t y) i = 0 := by
  apply (g.tight rep m).zero
  funext k
  have e : (fun l => imageRuling t y l k) = y k • t := by ext; exact mul_comm _ _
  change evaluate Z (fun l => imageRuling t y l k) (d j) = 0
  rw [e,map_smul,LinearMap.smul_apply,dead,smul_zero]

theorem Groups.only (g : Groups h d v S) (rep : Formula Z h a b)
    {j : J} {t : V} (e : pattern d t = single j) (i : I) (hi : marked a t i) : i ∈ S j := by
  obtain ⟨k,m,_⟩ := g.part i
  obtain ⟨y,n⟩ := hi
  by_cases b : k = j
  · exact b ▸ m
  exact (n (g.vanish rep m (by rw [digits d v g.thin,e]; simp [single,b]) y)).elim

theorem Groups.rare (g : Groups h d v S) (rep : Formula Z h a b)
    (sep : Separated h a) :
    ∀ i j : J, single i ∈ (pattern d).range → single j ∈ (pattern d).range → i = j := by
  rintro i j ⟨t,ht⟩ ⟨r,hr⟩
  by_contra ne
  have nt : t ≠ 0 := by intro e; rw [e,map_zero] at ht; simpa [single] using congrFun ht i
  have nr : r ≠ 0 := by intro e; rw [e,map_zero] at hr; simpa [single] using congrFun hr j
  obtain ⟨l,hl⟩ := Finset.card_pos.mp (by rw [g.card]; decide : 0 < (S i).card)
  obtain ⟨m,hm⟩ := Finset.card_pos.mp (by rw [g.card]; decide : 0 < (S j).card)
  refine sep t r nt nr (S i ∪ S j) ((Finset.card_union_le _ _).trans (by rw [g.card,g.card]))
    (fun k h => Finset.mem_union_left _ (g.only rep ht k h))
    (fun k h => Finset.mem_union_right _ (g.only rep hr k h)) l m ?_
    (fun k h => g.same hl (g.only rep ht k h)) (fun k h => g.same hm (g.only rep hr k h))
  intro f
  exact one_ne_zero ((g.active hl).symm.trans ((f (d i)).trans (g.off hm ne)))

theorem Groups.independent (g : Groups h d v S) (rep : Formula Z h a b)
    {j : J} {t : V} (nz : evaluate Z t (d j) ≠ 0) :
    Function.Surjective ((readAt (S j)).comp (a.comp (imageRuling t))) := by
  let f := (readAt (S j)).comp (a.comp (imageRuling t))
  have inj : Function.Injective f := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro y hy
    funext k
    have z : mv (d j).val (fun l => imageRuling t y l k) = 0 := by
      ext l
      rw [← probe,rep]
      apply Finset.sum_eq_zero
      intro i _
      by_cases q : h (d j) i = 0
      · rw [q,zero_mul,zero_mul]
      have m : a (imageRuling t y) i = 0 := congrFun hy ⟨i,(g.hit j i).mpr q⟩
      rw [m,mul_zero,zero_mul]
    have e : (fun l => imageRuling t y l k) = y k • t := by ext; exact mul_comm _ _
    change evaluate Z (fun l => imageRuling t y l k) (d j) = 0 at z
    rw [e,map_smul,LinearMap.smul_apply] at z
    exact (smul_eq_zero.mp z).resolve_right nz
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by rw [vdim,finrank_pi,Fintype.card_coe,g.card])).mp inj

theorem Groups.unique_group (g : Groups h d v S) (rep : Formula Z h a b)
    (free : NoRuling Z) (r : I → F) (f : Z → F) (L : M → F)
    (rel : ∀ z x, f z * L x = tri (h z) (a x) r)
    {i l : I} {j k : J} (mi : i ∈ S j) (ml : l ∈ S k)
    (ni : r i ≠ 0) (nl : r l ≠ 0) : j = k := by
  have pick {i : I} {j : J} {t : V} (m : i ∈ S j) (n : r i ≠ 0)
      (e : evaluate Z t (d j) ≠ 0) : ∃ y, f (d j) * L (imageRuling t y) ≠ 0 := by
    obtain ⟨y,hy⟩ := g.independent rep e (fun u => if u.val = i then 1 else 0)
    refine ⟨y,?_⟩
    rw [rel,tri,Finset.sum_eq_single i]
    · have o : a (imageRuling t y) i = 1 := (congrFun hy ⟨i,m⟩).trans (ite_eq_left rfl)
      rw [o,g.active m,one_mul,one_mul]
      exact n
    · intro w _ ne
      by_cases e : w ∈ S j
      · have o : a (imageRuling t y) w = 0 := (congrFun hy ⟨w,e⟩).trans (ite_eq_right ne)
        rw [o,mul_zero,zero_mul]
      have o := of_not_not (fun x => e ((g.hit j w).mpr x))
      rw [o,zero_mul,zero_mul]
    simp
  by_contra ne
  obtain ⟨_,⟨t,rfl⟩,tj,tk⟩ := free.apart.rows (d.ne_zero j) (d.ne_zero k)
    (fun q => ne (d.injective q)) (g.thin j) (g.thin k)
  obtain ⟨_,⟨u,rfl⟩,ku,_⟩ := free.apart.rows (d.ne_zero k) (d.ne_zero j)
    (fun q => ne (d.injective q.symm)) (g.thin k) (g.thin j)
  obtain ⟨y,ny⟩ := pick mi ni tj
  obtain ⟨z,nz⟩ := pick ml nl ku
  have zero : f (d k) * L (imageRuling t y) = 0 := by
    rw [rel]
    apply Finset.sum_eq_zero
    intro m _
    by_cases e : h (d k) m = 0
    · rw [e,zero_mul,zero_mul]
    rw [g.vanish rep ((g.hit k m).mpr e) tk,mul_zero,zero_mul]
  exact ny (by rw [(mul_eq_zero.mp zero).resolve_left (left_ne_zero_of_mul nz),mul_zero])
end

-- Reflective
/-! The split space is determined by its values on individual input vectors. Short words must lift into the space. -/
section
variable {Z K : Space} {I : Type} {a b c : M →ₗ[F] (I → F)}
    {h : Z →ₗ[F] (I → F)} {s : Finset I}

variable {J : Type} [Fintype I] {d : Basis J F Z} {v : J → V} {S : J → Finset I}

def atVector (x : M) : V →ₗ[F] V := (evaluate (⊤ : Space)).flip ⟨x,Submodule.mem_top⟩

theorem Groups.reflective [Fintype J] (g : Groups h d v S) (rep : Formula Z h a b)
    (sep : Separated h a) (w : width Z = 4) (dim : finrank F Z = 5)
    (x : M) (pointwise : ∀ t, atVector x t ∈ (evaluate Z t).range) : x ∈ Z := by
  have value (y : Z) (t : V) :
      evaluate Z t y = paint v (d.equivFun y) (pattern d t) := by
    have eq := d.sum_repr y
    nth_rw 1 [← eq]
    rw [map_sum]
    simp only [map_smul,paint,LinearMap.sum_apply,LinearMap.smulRight_apply,LinearMap.proj_apply]
    apply Finset.sum_congr rfl
    intro j _
    rw [digits d v g.thin]
    exact smul_comm _ _ _
  have n := (finrank_eq_card_basis d).symm.trans dim
  obtain ⟨u,hu⟩ := diagonal v g.inj (pattern d) (pattern_inj d v g.thin w) n
    (g.rare rep sep) (atVector x) (fun t => by
      obtain ⟨y,hy⟩ := pointwise t
      exact ⟨d.equivFun y,hy.symm.trans (value y t)⟩)
  let z := d.equivFun.symm u
  have eq : x = z.val := by
    ext i j
    have e := value z (unit j)
    rw [show d.equivFun z = u from d.equivFun.apply_symm_apply _] at e
    have f : mv x (unit j) = mv z.val (unit j) := (hu _).trans e.symm
    rw [entry,entry] at f
    exact congrFun f i
  exact eq.symm ▸ z.property

/-- A corrected identity on a single row of the A input. -/
def Visible (a b : M →ₗ[F] (I → F)) (x : M) :=
  ∀ t : V, ∃ (y : V) (r : I → F), y ≠ 0 ∧
    ∀ B, trABC (imageRuling t y) B x = tri r (a (imageRuling t y)) (b B)

theorem Groups.seen (g : Groups h d v S) (rep : Formula Z h a b)
    {x : M} (vis : Visible a b x) (t : V) :
    atVector x t ∈ (evaluate Z t).range := by
  obtain ⟨y,r,ny,eq⟩ := vis t
  obtain ⟨j,hj⟩ : ∃ j, y j = 1 := by
    by_contra! no
    exact ny (funext fun k => (binary_scalar _).resolve_right (no k))
  let A := imageRuling t y
  have same : atVector x t = ∑ i, (r i * a A i) • Square.out b i j := by
    ext k
    change mv x t k = _
    have col : t = (fun l => A l j) := by ext; simp [A,imageRuling,hj]
    conv_lhs => rw [col,← probe,eq]
    simp only [A,tri,Square.out,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  rw [same]
  apply Submodule.sum_mem
  intro i _
  obtain ⟨l,m,_⟩ := g.part i
  by_cases zero : evaluate Z t (d l) = 0
  · rw [show a A i = 0 from g.vanish rep m zero y,mul_zero,zero_smul]
    exact Submodule.zero_mem _
  apply Submodule.smul_mem
  obtain ⟨q,e⟩ := (g.tight rep m).image j
  have z := g.thin l q.val q.property
  change Square.ev (evaluate Z).range (d l) q ∈ _ at z
  rw [e] at z
  rcases on_line z with z|z
  · rw [z]; exact Submodule.zero_mem _
  exact ⟨d l,((on_line (g.thin l _ ⟨t,rfl⟩)).resolve_left zero).trans z.symm⟩

/-- Orthogonality supplies one more vanishing equation than the rank bound alone. -/
theorem avoid_four {r : I → F} (orth : r ∈ ortho a)
    (size : s.card ≤ 4) (supp : onSet s r) (nz : r ≠ 0) (t : V) :
    ∃ y : V, y ≠ 0 ∧ ∀ i ∈ s, a (imageRuling t y) i = 0 := by
  obtain ⟨l,nl⟩ : ∃ i, r i ≠ 0 := by by_contra! no; exact nz (funext no)
  have m : l ∈ s := of_not_not fun n => nl (supp l n)
  let f := (readAt (s.erase l)).comp (a.comp (imageRuling t))
  have bnd := Submodule.finrank_le f.range
  rw [finrank_pi,Fintype.card_coe,Finset.card_erase_of_mem m] at bnd
  have dim := f.finrank_range_add_finrank_ker
  rw [vdim] at dim
  have : Nontrivial f.ker := Module.finrank_pos_iff.mp (show 0 < finrank F f.ker by omega)
  obtain ⟨y,ny⟩ := exists_ne (0 : f.ker)
  have dead (i) (mem : i ∈ s) (ne : i ≠ l) : a (imageRuling t y.val) i = 0 :=
    congrFun (LinearMap.mem_ker.mp y.property) ⟨i,Finset.mem_erase.mpr ⟨ne,mem⟩⟩
  refine ⟨y.val,fun e => ny (Subtype.ext e),fun i mi => ?_⟩
  by_cases ne : i = l
  · subst i
    have eq := orth (imageRuling t y.val)
    rw [Finset.sum_eq_single l] at eq
    · exact (mul_eq_zero.mp eq).resolve_right nl
    · intro i _ ineq
      by_cases mem : i ∈ s
      · rw [dead i mem ineq,zero_mul]
      rw [supp i mem,mul_zero]
    simp
  exact dead i mi ne
end

-- LocalDistance
/-! A dimension count on a union of label groups, using only binary incidence. -/
section
variable {Z K : Space} {I : Type} {a b c : M →ₗ[F] (I → F)}
    {h : Z →ₗ[F] (I → F)} {s : Finset I}

variable {X : Type} [AddCommGroup X] [Module F X]
    {r : X →ₗ[F] (I → F)} {J : Submodule F (I → F)} [Fintype I]

def group (r : X →ₗ[F] (I → F)) (i : I) := Finset.univ.filter (Same r i)

def Distance (J : Submodule F (I → F)) :=
  ∀ x ∈ J, x ≠ 0 → ∀ t : Finset I, onSet t x → 5 ≤ t.card

theorem rate {D : Submodule F (I → F)} (small : s.card ≤ 10)
    (dist : Distance D) (fit : ∀ x ∈ D, onSet s x) :
    10 * finrank F D ≤ 3 * s.card := by
  have one : Lower D.subtype 1 5 := by
    intro P d t live
    have : Nontrivial P := (Module.finrank_pos_iff (R:=F) (M:=↥P)).mp (show 0 < finrank F P by omega)
    obtain ⟨x,nx⟩ := exists_ne (0 : P)
    exact dist x.val.val x.val.property (fun e => nx (Subtype.ext (Subtype.ext e))) _ (live x)
  have two : Lower D.subtype 2 8 :=
    next_lower one (by intro m a b; change m ≤ 3*(m-5) at b; omega)
  have three : Lower D.subtype 3 10 :=
    next_lower two (by intro m a b; change m ≤ 7*(m-8) at b; omega)
  have four : Lower D.subtype 4 11 :=
    next_lower three (by intro m a b; change m ≤ 15*(m-10) at b; omega)
  have cost {k p : ℕ} (lo : Lower D.subtype k p) (dim : k ≤ finrank F D) : p ≤ s.card := by
    obtain ⟨L,_,d⟩ := take_dim (⊤ : Submodule F D)
      (n:=k) (by rw [finrank_top]; exact dim)
    exact lo L d s (fun x => fit _ x.val.property)
  have := cost one
  have := cost two
  have := cost three
  have := cost four
  omega

def locals (r : X →ₗ[F] (I → F)) (J : Submodule F (I → F)) (s : Finset I) :=
  Submodule.span F {x | x ∈ J ∧ onSet s x ∧ ∃ i, ∀ j, ¬ Same r i j → x j = 0}

theorem sum_rates (lim : ∀ i, (group r i).card ≤ 10)
    (dist : Distance (allowed r J)) (q : Finset I) :
    10 * finrank F (locals r J q) ≤ 3 * q.card := by
  induction q using Finset.strongInductionOn with
  | _ q ih =>
    by_cases empty : q = ∅
    · have z : locals r J q ≤ ⊥ := by
        apply Submodule.span_le.mpr
        rintro x ⟨_,f,_⟩
        exact funext fun i => f i (by simp [empty])
      rw [le_bot_iff.mp z,finrank_bot]; omega
    obtain ⟨i,m⟩ := Finset.ne_empty_iff_nonempty.mp empty
    let p := group r i
    let D := allowed r J ⊓ (readAt (q ∩ p)ᶜ).ker
    have fit (x) (e : x ∈ D) : onSet (q ∩ p) x := by
      intro j n
      exact congrFun (LinearMap.mem_ker.mp e.2) ⟨j,Finset.mem_compl.mpr n⟩
    have sub : locals r J q ≤ D ⊔ locals r J (q \ p) := by
      apply Submodule.span_le.mpr
      rintro x ⟨a,b,j,g⟩
      by_cases h : Same r i j
      · apply (le_sup_left : D ≤ D ⊔ locals r J (q \ p))
        refine ⟨local_allowed a j g,LinearMap.mem_ker.mpr ?_⟩
        funext l
        by_cases n : l.val ∈ q
        · apply g
          intro f
          exact Finset.mem_compl.mp l.property (Finset.mem_inter.mpr ⟨n,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun y => (h y).trans (f y)⟩⟩)
        exact b _ n
      apply (le_sup_right : locals r J (q \ p) ≤ D ⊔ locals r J (q \ p))
      refine Submodule.subset_span ⟨a,?_,j,g⟩
      intro l n
      by_cases ml : l ∈ q
      · apply g
        intro f
        exact n (Finset.mem_sdiff.mpr ⟨ml,fun t => h (fun y =>
          ((Finset.mem_filter.mp t).2 y).trans (f y).symm)⟩)
      exact b l ml
    have bd := rate ((Finset.card_le_card (Finset.inter_subset_right (s₁:=q))).trans (lim i))
      (D:=D) (fun x e => dist x e.1) fit
    have next := ih (q \ p) (by
      refine ⟨Finset.sdiff_subset,fun l => (Finset.mem_sdiff.mp (l m)).2 ?_⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun _ => rfl⟩)
    have a := Submodule.finrank_mono sub
    have b := Submodule.finrank_sup_add_finrank_inf_eq D (locals r J (q \ p))
    have c := Finset.card_sdiff_add_card_inter q p
    change 10 * finrank F D ≤ 3 * (q ∩ p).card at bd
    omega

theorem packed (act : Active r) (lim : ∀ i, (group r i).card ≤ 10)
    (n : Fintype.card I = 20) (dim : 7 ≤ finrank F (allowed r J))
    (cap : finrank F J ≤ 7) (dist : Distance (allowed r J)) : False := by
  obtain ⟨_,_,_,_,_,_,top⟩ := systematic act J
  have sub : pieces r J ≤ locals r J Finset.univ := by
    apply Submodule.span_le.mpr
    rintro x ⟨m,g⟩
    exact Submodule.subset_span ⟨m,fun i h => (h (Finset.mem_univ _)).elim,g⟩
  have d := Submodule.finrank_mono ((exact_split act (J:=J) (by omega)).trans sub)
  have bd := sum_rates lim dist Finset.univ
  rw [Finset.card_univ,n] at bd
  omega
end

-- Extension
/-! One word off the ruling plane using at most five further positions limits each plane label to ten occurrences. -/
section
variable {Z K : Space} {I : Type} {a b c : M →ₗ[F] (I → F)}
    {h : Z →ₗ[F] (I → F)} {s : Finset I}

def planeCode (r : V →ₗ[F] (I → F)) (P : Submodule F V) (s : Finset I) :=
  (readAt s).comp (r.domRestrict P)

theorem extension_bound (r : V →ₗ[F] (I → F)) (low : Lower r 2 20)
    (cs : s.card = 20) {P : Submodule F V} (dp : finrank F P = 2)
    (loc : IsSupport (r.domRestrict P) s) {y : V} (ny : y ∉ P)
    {q : Finset I} (cq : q.card ≤ 5) (fit : onSet (s ∪ q) (r y)) (i : s) :
    (group (planeCode r P s) i).card ≤ 10 := by
  let L := planeCode r P s
  let f := (LinearMap.proj i).comp L
  have nz : f ≠ 0 := by
    obtain ⟨x,hx⟩ := (loc i).mp i.property
    exact fun e => hx (DFunLike.congr_fun e x)
  have d := Dual.finrank_ker_add_one_of_ne_zero nz
  have : Nontrivial f.ker := (Module.finrank_pos_iff (R:=F) (M:=↥f.ker)).mp (by omega)
  obtain ⟨v,nv⟩ := exists_ne (0 : f.ker)
  have n : v.val.val ≠ 0 := fun e => nv (Subtype.ext (Subtype.ext e))
  let p := group L i
  let hit (b : F) := p.filter fun j : s => r y j.val = b
  have lim (b) : (hit b).card ≤ 5 := by
    obtain ⟨x,ex⟩ : ∃ x : P, f x = b := by
      obtain ⟨x,hx⟩ := (loc i).mp i.property
      refine ⟨b • x,?_⟩
      rw [map_smul,(binary_scalar (f x)).resolve_left hx,smul_eq_mul,mul_one]
    let z := y + x.val
    have z0 : z ∉ P := fun m => ny (by simpa [z] using P.sub_mem m x.property)
    let E := (hit b).image Subtype.val
    have card : E.card = (hit b).card := Finset.card_image_of_injective _ Subtype.val_injective
    have sub : E ⊆ s ∪ q := by
      intro l h
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp h
      exact Finset.mem_union_left _ j.property
    have lo : 20 ≤ ((s ∪ q) \ E).card := by
      apply pair_plane low n (show z ≠ 0 from fun e => z0 (e.symm ▸ P.zero_mem))
        (fun e => z0 (e ▸ v.val.property))
      · intro l m
        by_cases h : l ∈ s
        · have el : l ∈ E := of_not_not fun u => m (Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ h,u⟩)
          obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp el
          have same := (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).2
          exact (same v.val).symm.trans (LinearMap.mem_ker.mp v.property)
        exact on_actual loc v.val l h
      intro l m
      rw [show z = y + x.val from rfl,map_add,Pi.add_apply]
      by_cases h : l ∈ s ∪ q
      · have el : l ∈ E := of_not_not fun u => m (Finset.mem_sdiff.mpr ⟨h,u⟩)
        obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp el
        have same := (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).2
        exact (add_zero_iff _ _).mpr (((Finset.mem_filter.mp hj).2.trans ex.symm).trans (same x))
      rw [fit l h,zero_add]
      exact on_actual loc x l (fun e => h (Finset.mem_union_left _ e))
    have := Finset.card_sdiff_add_card_eq_card sub
    have := Finset.card_union_le s q
    omega
  have sub : p ⊆ hit 0 ∪ hit 1 := by
    intro j m
    rcases binary_scalar (r y j) with b|b
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨m,b⟩)
    exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨m,b⟩)
  exact (Finset.card_le_card sub).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add (lim 0) (lim 1)))

variable {J : Type} [Fintype I] {d : Basis J F Z} {v : J → V} {S : J → Finset I}

theorem Groups.relation (g : Groups h d v S) (rep : Formula Z h a b)
    (free : NoRuling Z) (r : I → F) (f : Z → F) (L : M → F)
    (rel : ∀ z x, f z * L x = tri (h z) (a x) r) :
    ∃ t : Finset I, t.card ≤ 4 ∧ onSet t r := by
  by_cases use : ∃ i, r i ≠ 0
  · obtain ⟨i,ni⟩ := use
    obtain ⟨j,mi,_⟩ := g.part i
    refine ⟨S j,(g.card j).le,fun l no => ?_⟩
    obtain ⟨k,ml,_⟩ := g.part l
    exact of_not_not fun nl => no (by
      rw [g.unique_group rep free r f L rel mi ml ni nl]
      exact ml)
  exact ⟨∅,by simp,fun i _ => of_not_not fun n => use ⟨i,n⟩⟩
end

-- SevenOnTwenty
/-! An exact complementarity on twenty positions cannot coexist with the split space. -/
section
variable {Z K : Space} {I : Type} {a b c : M →ₗ[F] (I → F)}
    {h : Z →ₗ[F] (I → F)} {s : Finset I}

variable [Fintype I] {u : V} {P : Submodule F V}

theorem saturated (e : Exact a b c) (cs : s.card = 20)
    (loc : IsSupport ((b.comp (ruling u)).domRestrict P) s)
    (ga : finrank F ((readAt s).comp a).ker ≤ 3)
    (zc : finrank F ((readAt s).comp c).ker = 5) :
    let x := (readAt s).comp a
    let z := project c (rowAction u).ker s
    let r := planeCode (b.comp (ruling u)) P s
    z.range = allowed r (ortho x) ∧ 7 ≤ finrank F z.range ∧
      finrank F (ortho x) ≤ 7 ∧ z.range ≤ ortho x := by
  intro x z r
  have act : Active r := fun i => (loc i).mp i.property
  have sub : z.range ≤ allowed r (ortho x) := by
    rintro _ ⟨v,rfl⟩ y A
    let w (i : I) := a A i * b (ruling u y.val) i * c v.val i
    have zero : ∑ i, w i = 0 := (e A (ruling u y.val) v.val).symm.trans (kills A u y.val v)
    calc
      _ = ∑ i : s, w i.val := Finset.sum_congr rfl (fun i _ =>
        (mul_assoc (a A i) (b (ruling u y.val) i) (c v.val i)).symm)
      _ = ∑ i ∈ s, w i := (Finset.sum_subtype s (fun _ => Iff.rfl) w).symm
      _ = ∑ i, w i := Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => by
        have hz : b (ruling u y.val) i = 0 := on_actual loc y i hi
        simp [w,hz])
      _ = _ := zero
  have dm : finrank F M = 16 := by simp [M,Mat,finrank_pi_fintype]
  have az : 7 ≤ finrank F z.range := by
    let U := (rowAction u).ker
    let q := (readAt s).comp c
    let inc : z.ker →ₗ[F] q.ker :=
      (U.subtype.comp z.ker.subtype).codRestrict q.ker (fun t => t.property)
    have mono : finrank F z.ker ≤ finrank F q.ker :=
      LinearMap.finrank_le_finrank_of_injective (f:=inc) fun x y h =>
        Subtype.ext (Subtype.ext (congrArg (fun z : q.ker => z.val) h))
    have r1 := (rowAction u).finrank_range_add_finrank_ker
    rw [show finrank F (Mat F) = 16 from dm] at r1
    have r2 := Submodule.finrank_le (rowAction u).range
    rw [vdim] at r2
    have r3 := z.finrank_range_add_finrank_ker
    change finrank F q.ker = 5 at zc
    omega
  have dx : finrank F (ortho x) ≤ 7 := by
    have inc : ortho x ≤ ortho x.range.subtype := by
      rintro v hv ⟨_,y,rfl⟩
      exact hv y
    have := Submodule.finrank_mono inc
    have bnd := ortho_le x.range.subtype x.range.injective_subtype
    rw [Fintype.card_coe] at bnd
    have eq := x.finrank_range_add_finrank_ker
    change finrank F x.ker ≤ 3 at ga
    omega
  obtain ⟨_,_,_,_,_,_,lim⟩ := systematic act (ortho x)
  have eq := Submodule.eq_of_le_of_finrank_le sub (by omega)
  have all := (Submodule.finrank_mono sub)
  refine ⟨eq,az,dx,?_⟩
  apply le_trans (sub.trans (exact_split act (by omega)))
  exact Submodule.span_le.mpr (fun _ hx => hx.1)

theorem seven_impossible (e : Exact a b c) (cs : s.card = 20)
    (loc : IsSupport ((b.comp (ruling u)).domRestrict P) s)
    (ga : finrank F ((readAt s).comp a).ker ≤ 3)
    (zc : finrank F ((readAt s).comp c).ker = 5)
    (lim : ∀ i, (group (planeCode (b.comp (ruling u)) P s) i).card ≤ 10)
    (short : ∀ (X : (rowAction u).ker) (t : Finset s), t.card ≤ 4 →
      onSet t (project c (rowAction u).ker s X) →
      (∀ w : V, ∃ y : V, y ≠ 0 ∧ ∀ i ∈ t, a (imageRuling w y) i.val = 0) →
      X.val ∈ ((readAt s).comp c).ker) : False := by
  let x := (readAt s).comp a
  let z := project c (rowAction u).ker s
  let r := planeCode (b.comp (ruling u)) P s
  have act : Active r := fun i => (loc i).mp i.property
  obtain ⟨eq,az,dx,sub⟩ := saturated e cs loc ga zc
  apply packed act lim ((Fintype.card_coe _).trans cs) _ dx
  · rw [← eq]
    rintro _ ⟨X,rfl⟩ nz t fit
    by_contra! sm
    have m : z X ∈ ortho x := sub (LinearMap.mem_range_self z X)
    have ke := short X t (by omega) fit (fun w => avoid_four m (by omega : t.card ≤ 4) fit nz w)
    exact nz (LinearMap.mem_ker.mp ke)
  rw [← eq]
  exact az
end

-- Restore
/-! Eliminate two original positions while retaining the correction on the entire image hyperplane. -/
section
variable {Z K : Space} {I : Type} {a b c : M →ₗ[F] (I → F)}
    {h : Z →ₗ[F] (I → F)} {s : Finset I}

variable [Fintype I] {u : V} {q t : Finset I}

theorem two_picks (r : V →ₗ[F] (I → F)) (n : Fintype.card I ≤ 42)
    (low : Lower r 2 20) (cs : 19 ≤ s.card) (cap : finrank F ((readAt s).comp r).range ≤ 2) :
    ∃ q ⊆ s, q.card = 2 ∧ Function.Surjective ((readAt q).comp r) := by
  let f := (readAt s).comp r
  have lo := pivots low n s cs
  obtain ⟨p,_,cp,bij⟩ := information f.range.subtype _ (all_detect f.range.injective_subtype)
  let q := p.image (fun i : s => i.val)
  have sub : q ⊆ s := by
    intro i hi
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hi
    exact j.property
  refine ⟨q,sub,(Finset.card_image_of_injective _ Subtype.val_injective).trans
    (cp.trans (le_antisymm cap lo)),?_⟩
  intro x
  obtain ⟨⟨_,y,rfl⟩,hy⟩ := bij.2 (fun i => x ⟨i.val.val,Finset.mem_image.mpr
    ⟨i.val,i.property,rfl⟩⟩)
  refine ⟨y,funext fun i => ?_⟩
  obtain ⟨i,hi⟩ := i
  obtain ⟨j,m,rfl⟩ := Finset.mem_image.mp hi
  exact congrFun hy ⟨j,m⟩

theorem off_original (x : I → F) (sub : q ⊆ sᶜ) (tq : t = sᶜ \ q)
    (zero : ∀ i ∈ s, x i = 0) :
    ∑ i, x i = (∑ i : t, x i.val) + ∑ i ∈ q, x i := by
  rw [← Finset.sum_subtype t (fun _ => Iff.rfl) x,tq,Finset.sum_sdiff sub]
  symm
  exact Finset.sum_subset (Finset.subset_univ _) fun i _ hi => zero _ (by simpa using hi)

/-- This relation uses the actual word of a member of the original ruling. -/
theorem pivot_identity (e : Exact a b c) (sub : q ⊆ sᶜ) (tq : t = sᶜ \ q)
    (sup : IsSupport (c.domRestrict Z) sᶜ) (inc : Z ≤ (rowAction u).ker)
    (full : Function.Surjective ((readAt q).comp (b.comp (ruling u))))
    (i : I) (m : i ∈ q) :
    ∃ y, b (ruling u y) i = 1 ∧ (∀ j ∈ q, j ≠ i → b (ruling u y) j = 0) ∧
      ∀ z : Z, ∀ A, c z.val i * a A i =
        tri (readAt t (c z.val)) (readAt t (a A)) (readAt t (b (ruling u y))) := by
  obtain ⟨y,hy⟩ := full (fun j => if j.val = i then 1 else 0)
  have on : b (ruling u y) i = 1 := (congrFun hy ⟨i,m⟩).trans (ite_eq_left rfl)
  have off : ∀ j ∈ q, j ≠ i → b (ruling u y) j = 0 :=
    fun j h n => (congrFun hy ⟨j,h⟩).trans (ite_eq_right n)
  refine ⟨y,on,off,fun z A => ?_⟩
  let w := fun k => a A k * b (ruling u y) k * c z.val k
  have z0 : ∑ k, w k = 0 :=
    (e A (ruling u y) z.val).symm.trans (kills A u y ⟨_,inc z.property⟩)
  have sum := off_original w sub tq (fun l ml => by
    have ho := on_actual sup z l (fun h => Finset.mem_compl.mp h ml)
    change c z.val l = 0 at ho
    simp [w,ho])
  have unit : ∑ j ∈ q, w j = c z.val i * a A i := by
    rw [Finset.sum_eq_single i]
    · simp [w,on,mul_comm]
    · intro j h n
      simp [w,off j h n]
    simp [m]
  rw [z0,unit] at sum
  refine ((add_zero_iff _ _).mp sum.symm).symm.trans ?_
  exact Finset.sum_congr rfl fun j _ =>
    (mul_comm (a A j.val * b (ruling u y) j.val) (c z.val j.val)).trans
      (mul_assoc _ _ _).symm

theorem global_reduce (e : Exact a b c) (sub : q ⊆ sᶜ) (tq : t = sᶜ \ q)
    (sup : IsSupport (c.domRestrict Z) sᶜ) (inc : Z ≤ (rowAction u).ker)
    (full : Function.Surjective ((readAt q).comp (b.comp (ruling u)))) :
    ∃ B : M →ₗ[F] (t → F), Formula Z (project c Z t) ((readAt t).comp a) B ∧
    ∀ X : (rowAction u).ker, ∀ l : Finset s, onSet l (project c (rowAction u).ker s X) →
      (∀ w : V, ∃ y : V, y ≠ 0 ∧ ∀ i ∈ l, a (imageRuling w y) i.val = 0) →
      Visible ((readAt t).comp a) B X.val := by
  let r := b.comp (ruling u)
  obtain ⟨d,hd⟩ := LinearMap.exists_rightInverse_of_surjective ((readAt q).comp r)
    (LinearMap.range_eq_top.mpr full)
  let f := d.comp ((readAt q).comp b)
  let g := b - r.comp f
  have rep (X : (rowAction u).ker) (A B : M)
      (zero : ∀ i ∈ s, a A i * c X.val i = 0) :
      trABC A B X.val = tri (readAt t (c X.val)) (readAt t (a A)) (readAt t (g B)) := by
    let w := fun i => a A i * g B i * c X.val i
    have calc0 : trABC A B X.val = ∑ i, w i := by
      have z := (e A (ruling u (f B)) X.val).symm.trans (kills A u (f B) X)
      rw [e]
      change _ = ∑ i, a A i * (b B i - b (ruling u (f B)) i) * c X.val i
      unfold tri at *
      simp only [mul_sub,sub_mul,Finset.sum_sub_distrib,z,sub_zero]
    have sum := off_original w sub tq (fun i m => by
      change a A i * g B i * c X.val i = _
      rw [mul_right_comm,zero i m,zero_mul])
    have zq : ∑ i ∈ q, w i = 0 := by
      apply Finset.sum_eq_zero
      intro i m
      have h : r (f B) i = b B i := congrFun (DFunLike.congr_fun hd (readAt q (b B))) ⟨i,m⟩
      change a A i * (b B i - r (f B) i) * _ = 0
      rw [h,sub_self,mul_zero,zero_mul]
    rw [calc0,sum,zq,add_zero]
    exact Finset.sum_congr rfl fun j _ =>
      (mul_comm (a A j.val * g B j.val) (c X.val j.val)).trans (mul_assoc _ _ _).symm
  refine ⟨(readAt t).comp g,?_,?_⟩
  · intro z x y
    apply rep ⟨z.val,inc z.property⟩ x y
    intro i m
    exact mul_eq_zero.mpr (Or.inr (on_actual sup z i (fun h => Finset.mem_compl.mp h m)))
  intro X l on avoid w
  obtain ⟨y,ny,hy⟩ := avoid w
  refine ⟨y,readAt t (c X.val),ny,fun B => rep X _ B ?_⟩
  intro i m
  by_cases n : (⟨i,m⟩ : s) ∈ l
  · exact mul_eq_zero.mpr (.inl (hy ⟨i,m⟩ n))
  exact mul_eq_zero.mpr (.inr (on ⟨i,m⟩ n))
end

-- WideBoundary
/-! Use the full identity on the original twenty positions and both directions deleted on their complement. -/
section
variable {Z K : Space} {I : Type} {a b c : M →ₗ[F] (I → F)}
    {h : Z →ₗ[F] (I → F)} {s : Finset I}

variable [Fintype I] {u : V} {P : Submodule F V} {q t : Finset I}

omit [Fintype I] in
theorem no_plane (pc : Plane20 c) (q : Finset I) (n : q.card ≤ 2)
    (t : Finset I) (on : ∀ z : Z, onSet (t ∪ q) (c z.val)) :
    PlaneBound (project c Z t) 18 := by
  intro K le pl d sup
  let r := d.image (fun i : t => i.val) ∪ q
  have fit (x) (hx : x ∈ K) : onSet r (c x) := by
    intro i hi
    have nq : i ∉ q := fun h => hi (Finset.mem_union_right _ h)
    by_cases m : i ∈ t
    · exact sup ⟨x,le hx⟩ hx ⟨i,m⟩ (fun h => hi
        (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨⟨i,m⟩,h,rfl⟩)))
    exact on ⟨x,le hx⟩ i (fun h => (Finset.mem_union.mp h).elim m nq)
  have lim : r.card ≤ d.card + 2 :=
    (Finset.card_union_le _ _).trans (Nat.add_le_add Finset.card_image_le n)
  obtain ⟨v,L,nv,dl,e|e⟩ := pl
  · have := (pc v nv).1 L dl r (fun x => fit _ (e.symm ▸
      LinearMap.mem_range_self ((ruling v).domRestrict L) x))
    omega
  have := (pc v nv).2 L dl r (fun x => fit _ (e.symm ▸
    LinearMap.mem_range_self ((imageRuling v).domRestrict L) x))
  omega

theorem limited_groups (e : Exact a b c)
    (pb : Lower (b.comp (ruling u)) 2 20) (cs : s.card = 20)
    (dp : finrank F P = 2) (loc : IsSupport ((b.comp (ruling u)).domRestrict P) s)
    (sup : IsSupport (c.domRestrict Z) sᶜ) (inc : Z ≤ (rowAction u).ker)
    (sub : q ⊆ sᶜ) (cq : q.card = 2) (tq : t = sᶜ \ q)
    (full : Function.Surjective ((readAt q).comp (b.comp (ruling u))))
    {J : Type} {d : Basis J F Z} {v : J → V} {S : J → Finset t} {B : M →ₗ[F] (t → F)}
    (g : Groups (project c Z t) d v S)
    (rep : Formula Z (project c Z t) ((readAt t).comp a) B) (free : NoRuling Z) :
    ∀ i, (group (planeCode (b.comp (ruling u)) P s) i).card ≤ 10 := by
  obtain ⟨i,m⟩ := Finset.card_pos.mp (show 0 < q.card by omega)
  obtain ⟨y,on,off,rel⟩ := pivot_identity e sub tq sup inc full i m
  obtain ⟨l,cl,fit⟩ := g.relation rep free (readAt t (b (ruling u y)))
    (fun z => c z.val i) (fun A => a A i) rel
  have ny : y ∉ P := by
    intro h
    have zero : b (ruling u y) i = 0 := on_actual loc ⟨y,h⟩ i (Finset.mem_compl.mp (sub m))
    exact one_ne_zero (on.symm.trans zero)
  let W := insert i (l.image (fun j : t => j.val))
  have small : W.card ≤ 5 := by
    have a := Finset.card_insert_le i (l.image (fun j : t => j.val))
    have high : (l.image (fun j : t => j.val)).card ≤ l.card := Finset.card_image_le
    unfold W; omega
  apply extension_bound _ pb cs dp loc ny small
  intro j hj
  have h := Finset.notMem_union.mp hj
  have ne : j ≠ i := fun e => h.2 (Finset.mem_insert.mpr (.inl e))
  by_cases mem : j ∈ q
  · exact off j mem ne
  have jt : j ∈ t := tq.symm ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_compl.mpr h.1,mem⟩
  exact fit ⟨j,jt⟩ (fun g => h.2 (Finset.mem_insert.mpr
    (.inr (Finset.mem_image.mpr ⟨⟨j,jt⟩,g,rfl⟩))))

theorem wide_impossible (e : Exact a b c) (n : Fintype.card I ≤ 42)
    (pa : Plane20 a) (pb : Plane20 b) (pc : Plane20 c)
    (hu : u ≠ 0) (dp : finrank F P = 2) (cs : s.card = 20)
    (loc : IsSupport ((b.comp (ruling u)).domRestrict P) s)
    (ga : finrank F ((readAt s).comp a).ker ≤ 3)
    (eq : Z = ((readAt s).comp c).ker)
    (base : Base Z) (inc : Z ≤ (rowAction u).ker) (w : width Z = 4)
    (sup : IsSupport (c.domRestrict Z) sᶜ) (len : sᶜ.card = 22) : False := by
  have fit : Fits c Z sᶜ := fun x hx => on_actual sup ⟨x,hx⟩
  have zero (y : P) (i) (m : i ∈ sᶜ) : b (ruling u y.val) i = 0 :=
    on_actual loc y i (Finset.mem_compl.mp m)
  have edge := at_edge e w fit dp zero
  obtain ⟨q,sub,cq,full⟩ := two_picks (b.comp (ruling u)) n
    (pb u hu).1 (by omega : 19 ≤ sᶜ.card) edge.2
  let t := sᶜ \ q
  have ct : Fintype.card t = 20 := by rw [Fintype.card_coe,Finset.card_sdiff_of_subset sub,len,cq]
  obtain ⟨B,rep,bigrep⟩ := global_reduce e sub (t:=t) rfl sup inc full
  have act : Active (project c Z t) := fun i => (sup i).mp (Finset.mem_sdiff.mp i.property).1
  have cover (i : I) : i ∈ s ∨ i ∈ q ∨ ∃ j : t, j.val = i := by
    by_cases a : i ∈ s
    · exact .inl a
    by_cases m : i ∈ q
    · exact .inr (.inl m)
    exact .inr (.inr ⟨⟨i,Finset.mem_sdiff.mpr ⟨Finset.mem_compl.mpr a,m⟩⟩,rfl⟩)
  have rest : Reconstruct (c.domRestrict Z) a (fun i : t => i.val) q := by
    intro i m
    obtain ⟨y,_,_,rel⟩ := pivot_identity e sub (t:=t) rfl sup inc full i m
    exact ⟨(sup i).mp (sub m),readAt t (b (ruling u y)),rel⟩
  have sep : Separated (project c Z t) ((readAt t).comp a) :=
    restored pa _ rest cs.le cq.le cover
  have pl := no_plane (Z:=Z) pc q cq.le t (by
    intro z i h
    apply on_actual sup z
    intro m
    by_cases mem : i ∈ q
    · exact h (Finset.mem_union_right _ mem)
    exact h (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨m,mem⟩)))
  have free := exclude_ruling rep base.ht (by omega) (by
    intro K le k d supp
    exact le_trans (by omega : 4 * width Z + 1 ≤ 18) (pl K le k d supp))
  have avoid := no_rectangle rep base ct w free act sep
  obtain ⟨dim,J,inst,d,v,nv,inj,thin,S,sz,part,hit⟩ :=
    splitting rep (by omega) (by have := base.dim; omega) free avoid
  have g : Groups (project c Z t) d v S := ⟨nv,inj,thin,sz,part,hit⟩
  have lim := limited_groups e (pb u hu).1 cs dp loc sup inc sub cq rfl full g rep free
  apply seven_impossible e cs loc ga (by rw [← eq]; omega) lim
  intro X l _ on avoid
  rw [← eq]
  exact g.reflective rep sep w (by omega) X.val (g.seen rep (bigrep X l on avoid))
end

-- OnlyPlanes
section
variable {Z K : Space} {I : Type} {a b c : M →ₗ[F] (I → F)}
    {h : Z →ₗ[F] (I → F)} {s : Finset I}

variable [Fintype I]

theorem twenty_false (e : Exact a b c) (n : Fintype.card I ≤ 42)
    (pa : Plane20 a) (pb : Plane20 b) (pc : Plane20 c)
    (da : BlockFour a) (dc : BlockFour c)
    {u : V} (hu : u ≠ 0) {P : Submodule F V} (dp : finrank F P = 2)
    (cs : s.card = 20) (loc : IsSupport ((b.comp (ruling u)).domRestrict P) s) : False := by
  let Z := ((readAt s).comp c).ker
  have bound : sᶜ.card ≤ 22 := by rw [Finset.card_compl]; omega
  have dn := neighbours a b c e u P s loc
  have dg := left_small e hu da dp bound loc
  have need : 28 ≤ 20 + 3 + finrank F Z := le_trans dn (Nat.add_le_add (Nat.add_le_add cs.le dg) le_rfl)
  have dz : 5 ≤ finrank F Z := by omega
  have fit : Fits c Z sᶜ := by
    intro x hx i hi
    have mem : i ∈ s := by simpa using hi
    exact congrFun (LinearMap.mem_ker.mp hx) ⟨i,mem⟩
  have live : Nontrivial P := Module.finrank_pos_iff.mp (show 0 < finrank F P by omega)
  obtain ⟨y,ny⟩ := exists_ne (0 : P)
  have sub : Z ≤ (rowAction u).ker := by
    intro x hx
    apply LinearMap.mem_ker.mpr
    apply miss_row (u:=u) e (show y.val ≠ 0 from fun h => ny (Subtype.ext h))
    intro i hi
    exact congrFun (LinearMap.mem_ker.mp hx) ⟨i,(loc i).mpr ⟨y,hi⟩⟩
  have four : NoBlock Z := fun K le => dc K sᶜ (fun x hx => fit x (le hx)) bound
  have both := four Z le_rfl (by omega)
  have base : Base Z := ⟨dz,le_antisymm (into_three hu sub) both.2,four⟩
  obtain ⟨p,hp,ps⟩ := trim fit
  have lim := (Finset.card_le_card ps).trans bound
  have d := dims Z
  by_cases w : width Z = 3
  · exact Square.no_distinct (distinct_square (to_square e n pa pb pc hu base sub w hp lim))
  have full : width Z = 4 := by omega
  have low := surplus Z (by omega)
  rw [full] at low
  have cp := (reduce e n (pb u hu).1 sub low hp lim).2.1
  have eq : p = sᶜ := Finset.eq_of_subset_of_card_le ps (bound.trans_eq cp.symm)
  exact wide_impossible e n pa pb pc hu dp cs loc dg rfl base sub full (eq ▸ hp) (eq ▸ cp)

theorem improve (e : Exact a b c) (n : Fintype.card I ≤ 42)
    (pa : Plane20 a) (pb : Plane20 b) (pc : Plane20 c)
    (da : BlockFour a) (dc : BlockFour c)
    {v : V} (nv : v ≠ 0) : Lower (b.comp (ruling v)) 2 21 := by
  intro P dp s fit
  by_contra! bad
  let r := (b.comp (ruling v)).domRestrict P
  let t := Finset.univ.filter fun i => ∃ y, r y i ≠ 0
  have loc : IsSupport r t := fun i => by simp [t]
  have sub : t ⊆ s := by
    intro i hi
    obtain ⟨y,m⟩ := (loc i).mp hi
    exact of_not_not fun h => m (fit y i h)
  have lo := (pb v nv).1 P dp t (fun y => on_actual loc y)
  have up := Finset.card_le_card sub
  exact twenty_false e n pa pb pc da dc nv dp (by omega : t.card = 20) loc

theorem both_sides (e : Exact a b c) (n : Fintype.card I ≤ 42)
    (pa : Plane20 a) (pb : Plane20 b) (pc : Plane20 c)
    (da : BlockFour a) (dc : BlockFour c) : Planes b := by
  have flip (r : M →ₗ[F] (I → F)) (h : Plane20 r) : Plane20 (r.comp transpose4) := by
    intro v nv
    rw [flip_row,flip_col]
    exact (h v nv).symm
  have revf (r : M →ₗ[F] (I → F)) (h : BlockFour r) : BlockFour (r.comp transpose4) := by
    intro L t fit ct dl
    have ft : Fits r (rev L) t := by rintro _ ⟨x,hx,rfl⟩; exact fit _ hx
    have both := h (rev L) t ft ct (by rw [dim_rev]; exact dl)
    unfold height at both
    rw [rev_rev] at both
    exact both.symm
  intro v nv
  refine ⟨improve e n pa pb pc da dc nv,?_⟩
  rw [← flip_row]
  exact improve e.reverse n (flip _ pc) (flip _ pb) (flip _ pa) (revf _ dc) (revf _ da) nv
end

end Audit43.Binary.Boundary
end

noncomputable section
namespace Audit43.Binary.Eighteen
open Module Expansion Costing Twenty Nineteen
open Square (twice add_zero_iff)
open scoped Classical

-- OppositeSize
/-! Two consecutive short spaces and their common complement. -/
section
variable {I : Type} {a b c : M →ₗ[F] (I → F)} {u : V}
    {Z K H : Space} {p s : Finset I} [Fintype I]

def away (a : M →ₗ[F] (I → F)) (s : Finset I) : Space := ((readAt s).comp a).ker

theorem off_fit (a : M →ₗ[F] (I → F)) (s : Finset I) : Fits a (away a s) sᶜ := by
  intro x hx i hi
  have m : i ∈ s := by simpa using hi
  exact congrFun (LinearMap.mem_ker.mp hx) ⟨i,m⟩

theorem inside_fit (a : M →ₗ[F] (I → F)) (s : Finset I) : Fits a (away a sᶜ) s := by
  simpa using off_fit a sᶜ

theorem in_away (fit : Fits a H sᶜ) : H ≤ away a s := by
  intro x hx
  apply LinearMap.mem_ker.mpr
  exact funext fun i => fit _ hx i fun t => Finset.mem_compl.mp t i.property

theorem in_short (fit : Fits a H s) : H ≤ away a sᶜ :=
  in_away (by simpa using fit)

theorem area (H : Space) : width H ≤ 4 ∧ height H ≤ 4 := by
  have h := dims H
  have r := dims (rev H)
  unfold height
  omega

theorem behind (e : Exact a b c) (fx : Fits a H s) (fz : Fits c Z p)
    (dis : ∀ i ∈ s, i ∉ p) : height H + width Z ≤ 4 := by
  have le : height H ≤ finrank F (orth Z) := by
    apply height_le
    intro x hx y
    apply mem_orth.mpr
    intro z hz
    ext i
    have eq : trABC x (ruling (unit i) y) z = 0 := by
      rw [e]
      apply Finset.sum_eq_zero
      intro j _
      by_cases h : j ∈ s
      · rw [fz _ hz j (dis j h),mul_zero]
      rw [fx _ hx j h,zero_mul,zero_mul]
    rw [trace_ruling] at eq
    have r (k) : rowAction (unit i) z k = z i k := by
      change ∑ j, unit i j * z j k = _
      simp [unit]
    simp_rw [r] at eq
    simpa only [mv,Pi.zero_apply,mul_comm] using eq
  have := dims Z
  omega

theorem sides (e : Exact a b c) (s : Finset I) :
    height (away b sᶜ) + width (away a s) ≤ 4 ∧
    height (away a s) + width (away c sᶜ) ≤ 4 :=
  ⟨behind e.cycle (inside_fit b s) (off_fit a s) (fun _ h m => Finset.mem_compl.mp m h),
    behind e (off_fit a s) (inside_fit c s) (fun _ h => Finset.mem_compl.mp h)⟩

omit [Fintype I] in
theorem three_small (pa : Inputs a) (fit : Fits a H s) (cs : s.card ≤ 22)
    (small : height H ≤ 2 ∨ width H ≤ 2) : finrank F H ≤ 3 := by
  by_contra! big
  have := pa.four H s fit cs big
  omega

omit [Fintype I] in
theorem five_wide (pa : Inputs a) (fit : Fits a H p) (cp : p.card ≤ 24)
    (w : width H ≤ 2) : finrank F H ≤ 5 := by
  by_contra! big
  have f : Floor 23 (a.comp transpose4) := by
    intro L q fl d lo
    by_contra! sz
    have := pa.flip.four L q fl (by omega) d
    omega
  have := f.growth (by decide) (fits_flip fit) (by unfold height; rwa [rev_rev]) (by rw [dim_rev]; omega)
  rw [dim_rev] at this
  omega

theorem prices (e : Exact a b c) (act : IsSupport (a.domRestrict H) sᶜ)
    {k : ℕ} (cost : Cost H k) :
    k + (16 - 4 * width H - finrank F (away b sᶜ)) +
      (16 - 4 * height H - finrank F (away c sᶜ)) ≤ sᶜ.card := by
  have price := pay_pair e.cycle act cost
  obtain ⟨B,fb,_,db⟩ := other_block (p:=sᶜ) (s:=s)
    (fun i hi => by simpa using hi) H b
  obtain ⟨C,fc,_,dc⟩ := other_block (p:=sᶜ) (s:=s)
    (fun i hi => by simpa using hi) (rev H) (c.comp transpose4)
  have y := Submodule.finrank_mono (in_short fb)
  have fc' : Fits c (rev C) s := fun _ m => by
    obtain ⟨x,hx,rfl⟩ := m
    exact fc x hx
  have z := Submodule.finrank_mono (in_short fc')
  rw [dim_rev] at z
  unfold height
  omega

theorem all_at_five (pa : Inputs a) (fit : Fits a H p) (cp : p.card ≤ 24)
    (w : width H ≤ 2) (big : 5 ≤ finrank F H) :
    IsSupport (a.domRestrict H) p ∧ p.card = 24 := by
  obtain ⟨q,hq,qp⟩ := trim fit
  have cq := Finset.card_le_card qp
  have hi : 24 ≤ q.card := by
    by_contra! low
    have fq : Fits a H q := fun x hx => on_actual hq ⟨x,hx⟩
    have := (before_edge pa fq (by omega) big).1
    omega
  exact ⟨(Finset.eq_of_subset_of_card_le qp (by omega)) ▸ hq,by omega⟩

theorem plane_off (e : Exact a b c) (pb : Inputs b)
    (cs : s.card = 18) (short : width (away b sᶜ) ≤ 1)
    (two : 2 ≤ finrank F (away b sᶜ)) :
    width (away a s) ≤ 2 ∧ 10 ≤ finrank F (away a s) + finrank F (away c s) := by
  let B := away b sᶜ
  have hi := rectangle B
  change width B ≤ 1 at short
  change 2 ≤ finrank F B at two
  have mul := Nat.mul_le_mul_right (height B) short
  have side := (sides e s).1
  change height B + _ ≤ _ at side
  refine ⟨by omega,?_⟩
  obtain ⟨K,le,d⟩ := take_dim B two
  obtain ⟨v,nv,P,dp,inc⟩ := row_plane K ((width_mono le).trans short) d
  let h := (b.comp (ruling v)).domRestrict P
  let t := Finset.univ.filter fun i => ∃ y : P, h y i ≠ 0
  have ht : IsSupport h t := fun i => by simp [t]
  have ts : t ⊆ s := by
    intro i m
    obtain ⟨y,l⟩ := (ht i).mp m
    exact of_not_not fun n => l (inside_fit b s _ (le (inc y)) i n)
  have sz := (pb.ruling v nv).1.1 P dp t (fun y => on_actual ht y)
  have eq := Finset.eq_of_subset_of_card_le ts (by omega)
  subst s
  have g := neighbours a b c e v P t ht
  change 28 ≤ t.card + finrank F (away a t) + finrank F (away c t) at g
  omega
end

-- CycleFive
/-! A fifth dimension forces a second occurrence at the next slot. -/
section
variable {I : Type} {a b c : M →ₗ[F] (I → F)} {u : V}
    {Z K H : Space} {p s : Finset I} [Fintype I]

theorem five_shape (e : Exact a b c) (n : Fintype.card I ≤ 42)
    (pa : Inputs a) (pb : Inputs b) (pc : Inputs c)
    (cs : s.card = 18) (w : width (away a s) ≤ 2) (big : 5 ≤ finrank F (away a s)) :
    finrank F (away a s) = 5 ∧ 3 ≤ finrank F (away b sᶜ) ∧
    width (away c sᶜ) ≤ 1 ∧ finrank F (away c sᶜ) = 2 := by
  have bound : sᶜ.card ≤ 24 := by rw [Finset.card_compl]; omega
  have d := five_wide pa (off_fit a s) bound w
  obtain ⟨loc,_⟩ := all_at_five pa (off_fit a s) bound w big
  have rect := rectangle (away a s)
  have cap := area (away a s)
  have used := Nat.mul_le_mul_right (height (away a s)) w
  have two : width (away a s) = 2 := by
    by_contra ne
    have := Nat.mul_le_mul_left (width (away a s)) cap.2
    omega
  have t := sides e s
  have fb := three_small pb (inside_fit b s) (by omega) (.inl (by omega))
  have ht : height (rev (away c sᶜ)) ≤ 1 := by
    unfold height
    rw [rev_rev]
    omega
  have few := on_short pc.flip (fits_flip (inside_fit c s)) ht (by omega)
  rw [dim_rev] at few
  have high := retain_cost (rev (away a s)) (by
    rw [dim_rev]; change height (away a s) < _; omega)
  rw [dim_rev] at high
  have pay := prices e loc (cost_rev high)
  change 3 * height (away a s) + finrank F (away a s) + 3 + _ + _ ≤ _ at pay
  exact ⟨by omega,by omega,by omega,by omega⟩

theorem no_five (e : Exact a b c) (n : Fintype.card I ≤ 42)
    (pa : Inputs a) (pb : Inputs b) (pc : Inputs c)
    (cs : s.card = 18) (w : width (away a s) ≤ 2) : finrank F (away a s) ≤ 4 := by
  by_contra! large
  obtain ⟨d,_,wc,dc⟩ := five_shape e n pa pb pc cs w large
  obtain ⟨wb,g⟩ := plane_off e.cycle pc cs wc dc.ge
  have high := (five_shape e.cycle n pb pc pa cs wb (by omega)).2.1
  omega

theorem four_cap (e : Exact a b c) (n : Fintype.card I ≤ 42)
    (pa : Inputs a) (pb : Inputs b) (pc : Inputs c)
    (cs : 18 ≤ s.card) (w : width (away a s) ≤ 2) : finrank F (away a s) ≤ 4 := by
  by_cases k : s.card = 18
  · exact no_five e n pa pb pc k w
  by_contra! big
  have := (before_edge pa (off_fit a s) (by rw [Finset.card_compl]; omega) big).1
  omega

theorem no_third (e : Exact a b c) (n : Fintype.card I ≤ 42)
    (pa : Inputs a) (pb : Inputs b) (pc : Inputs c)
    (cs : s.card = 18) (w : width (away a s) ≤ 2) (ht : 3 ≤ height (away a s)) :
    finrank F (away c sᶜ) ≤ 1 := by
  by_contra! big
  have d := no_five e n pa pb pc cs w
  have wc := (sides e s).2
  obtain ⟨wb,t⟩ := plane_off e.cycle pc cs (by omega) big
  have := no_five e.cycle n pb pc pa cs wb
  omega
end

-- SixAndFour
section
variable {I : Type} {a b c : M →ₗ[F] (I → F)} {u : V}
    {Z K H : Space} {p s : Finset I} [Fintype I]

theorem grow_short (a : M →ₗ[F] (I → F)) (s : Finset I) (i : I) :
    finrank F (away a s) ≤ finrank F (away a (insert i s)) + 1 := by
  obtain ⟨K,_,d,f,_⟩ := erase_one (off_fit a s) i
  have g : Fits a K (insert i s)ᶜ := by
    intro x h j m
    apply f x h
    simp only [Finset.mem_erase,Finset.mem_compl,Finset.mem_insert] at m ⊢
    tauto
  exact d.trans (Nat.add_le_add (Submodule.finrank_mono (in_away g)) le_rfl)

theorem whole (e : Exact a b c) (n : Fintype.card I ≤ 42)
    (pa : Inputs a) (pb : Inputs b) (pc : Inputs c)
    (cs : s.card = 18) (w : width (away a s) ≤ 2)
    (d : finrank F (away a s) = 4) (z : 6 ≤ finrank F (away c s)) :
    sᶜ.card = 24 ∧ IsSupport (a.domRestrict (away a s)) sᶜ := by
  obtain ⟨q,hq,qp⟩ := trim (off_fit a s)
  have sz := Finset.card_le_card qp
  have csize := Finset.card_compl s
  have high : 24 ≤ q.card := by
    by_contra! bad
    have fq : Fits a (away a s) q := fun x hx => on_actual hq ⟨x,hx⟩
    have cq : q.card = 23 := by
      by_contra ne
      have := three_small pa fq (by omega) (.inr w)
      omega
    have sm : qᶜ.card ≤ 19 := by rw [Finset.card_compl]; omega
    have cut : 5 ≤ finrank F (away c qᶜ) := by
      by_cases h : sᶜ ⊆ q
      · rw [Finset.Subset.antisymm qp h,compl_compl]; omega
      obtain ⟨i,hi,ni⟩ := Finset.not_subset.mp h
      have eq : insert i q = sᶜ := Finset.eq_of_subset_of_card_le
        (Finset.insert_subset hi qp) (by rw [Finset.card_insert_of_notMem ni]; omega)
      have le : away c (insert i s) ≤ away c qᶜ := by
        apply in_short
        intro x hx j hj
        apply off_fit c (insert i s) x hx
        intro m
        obtain rfl|a := Finset.mem_insert.mp (show j ∈ insert i q by
          rw [eq]; exact Finset.mem_compl.mpr fun g => Finset.mem_compl.mp m (Finset.mem_insert_of_mem g))
        · exact Finset.mem_compl.mp m (Finset.mem_insert_self _ _)
        exact hj a
      have := Submodule.finrank_mono le
      have := grow_short c s i
      omega
    have f := inside_fit c q
    have h := (before_edge pc f cq.le cut).2
    have sb : Small b qᶜ := by
      have r := disjoint_small e.reverse.cycle pb.flip sm (fits_flip f)
        (fun i m => Finset.mem_compl.mp m) h
      intro H m
      rw [← dim_rev]; exact r _ (fits_flip m)
    have := high_width e.cycle pb pc pa sm cq.le (fun i m => Finset.mem_compl.mpr m) sb fq d.ge
    omega
  have eq := Finset.eq_of_subset_of_card_le qp (by omega)
  exact ⟨by omega,eq ▸ hq⟩

theorem full_side (e : Exact a b c) (n : Fintype.card I ≤ 42)
    (pa : Inputs a) (pb : Inputs b) (pc : Inputs c)
    (cs : s.card = 18) (w : width (away a s) ≤ 2)
    (d : finrank F (away a s) = 4) (wb : width (away b sᶜ) ≤ 1)
    (loc : IsSupport (a.domRestrict (away a s)) sᶜ) :
    width (away a s) = 2 ∧ height (away a s) = 4 := by
  let G := away a s
  have bound : sᶜ.card ≤ 24 := by rw [Finset.card_compl]; omega
  have small := on_short pb.flip (fits_flip (inside_fit b s))
    (by unfold height; rwa [rev_rev]) (by omega)
  rw [dim_rev] at small
  have both := area G
  change finrank F G = 4 at d
  change width G ≤ 2 at w
  have two : width G = 2 := by
    by_contra ne
    have := (row_limits pa.ruling (off_fit a s) (by change width G ≤ 1; omega)).2.2 d
    omega
  have l : 2 ≤ height G := by
    by_contra! low
    have := (line_limits pa (off_fit a s) (by change height G ≤ 1; omega)).2.2 d
    omega
  refine ⟨two,?_⟩
  change height G = 4
  have v : 3 ≤ height G := by
    by_contra! bad
    have wc := (sides e s).2
    change height G + _ ≤ 4 at wc
    have few := three_small pc (inside_fit c s) (by omega) (.inr (by omega))
    have fee := prices e loc (fourteen (H:=G) d two (by omega))
    change 14 + (16 - 4 * width G - _) + (16 - 4 * height G - _) ≤ _ at fee
    omega
  have third := no_third e n pa pb pc cs w v
  have cost := cost_rev (width_three (H:=rev G) (by rw [dim_rev]; omega) v)
  have fee := prices e loc cost
  change 16 + (16 - 4 * width G - _) + (16 - 4 * height G - _) ≤ _ at fee
  omega
end

-- ThreeValues
/-! An unseen test forces at least three distinct active maps. -/
section
variable {X U Y I : Type} [AddCommGroup X] [Module F X] [FiniteDimensional F X]
    [AddCommGroup U] [Module F U] [FiniteDimensional F U]
    [AddCommGroup Y] [Module F Y] [FiniteDimensional F Y]
    {E : Submodule F (X →ₗ[F] U)} {g : I → (Y →ₗ[F] X →ₗ[F] U)} {x : X}

def dark (E : Submodule F (X →ₗ[F] U)) (x : X) : Prop :=
  ∀ e ∈ E, ∀ l : X →ₗ[F] F, (∀ z, l z = 0 → e z = 0) → e x = 0

abbrev value (x : X) (a : Y →ₗ[F] X →ₗ[F] U) := (LinearMap.applyₗ x).comp a

omit [FiniteDimensional F U] [FiniteDimensional F X] [FiniteDimensional F Y] in
theorem hit_test (cov : Covers E g) (sep : Separates E) (nx : x ≠ 0)
    {y : Y} (ny : y ≠ 0) : ∃ i, value x (g i) y ≠ 0 := by
  by_contra! z
  have le : Submodule.span F (Set.range fun i => g i y) ≤
      (LinearMap.applyₗ x : (X →ₗ[F] U) →ₗ[F] U).ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact z i
  exact nx (sep x fun _ he => le (scalar_span E g cov ny he))

omit [FiniteDimensional F U] [FiniteDimensional F X] [FiniteDimensional F Y] in
theorem factor_value {a : Y →ₗ[F] X →ₗ[F] U} {l : X →ₗ[F] F}
    (lab : HasLabel a l) (nz : value x a ≠ 0) :
    l x = 1 ∧ ∀ y z, a y z = l z • value x a y := by
  have one := (binary_scalar (l x)).resolve_left (fun h => nz (LinearMap.ext fun y => lab y _ h))
  refine ⟨one,fun y z => ?_⟩
  have h := lab y (z - l z • x) (by simp [one])
  rwa [map_sub,map_smul,sub_eq_zero] at h

omit [FiniteDimensional F X] [FiniteDimensional F U] [FiniteDimensional F Y] in
theorem value_mark (sim : ∀ i, Simple (g i)) (bad : dark E x) {i : I}
    (nz : value x (g i) ≠ 0) : mark Y E (g i) ≠ 0 := by
  intro eq
  obtain ⟨l,h⟩ := sim i
  exact nz (LinearMap.ext fun y => bad _ ((mark_zero E _ y).mp (DFunLike.congr_fun eq y)) l (h y))

theorem one_check (cov : Covers E g) (sep : Separates E) (sim : ∀ i, Simple (g i))
    (bad : dark E x) (nx : x ≠ 0) (lim : finrank F (checks E g) ≤ 1) {i : I}
    (nz : value x (g i) ≠ 0) :
    Function.Injective (value x (g i)) ∧
      ∀ j, value x (g j) ≠ 0 → mark Y E (g j) = mark Y E (g i) := by
  have n := value_mark sim bad nz
  have le : Submodule.span F {mark Y E (g i)} ≤ checks E g := Submodule.span_le.mpr
    (Set.singleton_subset_iff.mpr (Submodule.subset_span ⟨i,rfl⟩))
  have eq := Submodule.eq_of_le_of_finrank_le le (by rw [finrank_span_singleton n]; exact lim)
  have same (j) (m : value x (g j) ≠ 0) : mark Y E (g j) = mark Y E (g i) := by
    have h : mark Y E (g j) ∈ checks E g := Submodule.subset_span ⟨j,rfl⟩
    rw [← eq] at h
    exact (on_line h).resolve_left (value_mark sim bad m)
  refine ⟨LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr ?_),same⟩
  intro y hy
  by_contra ny
  obtain ⟨j,hj⟩ := hit_test cov sep nx ny
  obtain ⟨l,hl⟩ := sim i
  obtain ⟨k,hk⟩ := sim j
  apply hj
  apply bad _ _ k (hk y)
  apply (mark_zero E _ y).mp
  rw [same j (fun h => hj (DFunLike.congr_fun h y))]
  exact (mark_zero E _ y).mpr (by
    rw [show g i y = 0 from LinearMap.ext fun z => by rw [(factor_value hl nz).2,hy,smul_zero]; rfl]
    exact E.zero_mem)

omit [FiniteDimensional F X] in
theorem three_values [Fintype I] (cov : Covers E g) (sep : Separates E)
    (nx : x ≠ 0) (dy : 2 ≤ finrank F Y)
    (inj : ∀ i, value x (g i) ≠ 0 → Function.Injective (value x (g i))) :
    ∃ f : Fin 3 → I, Function.Injective (fun j => value x (g (f j))) ∧
      ∀ j, value x (g (f j)) ≠ 0 := by
  obtain ⟨e,he,ne⟩ : ∃ e ∈ E, e x ≠ 0 := by by_contra! h; exact nx (sep x h)
  let D := fun i => value x (g i)
  let T : (Y →ₗ[F] F) →ₗ[F] (Y →ₗ[F] U) := LinearMap.smulRightₗ.flip (e x)
  have ti : Function.Injective T := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro l h
    apply LinearMap.ext
    intro y
    have hz : l y • e x = 0 := DFunLike.congr_fun h y
    exact (smul_eq_zero.mp hz).resolve_right ne
  have sub : T.range ≤ Submodule.span F (Set.range D) := by
    rintro _ ⟨l,rfl⟩
    exact send_span (post Y (LinearMap.applyₗ x)) g (cov (l.smulRight (⟨e,he⟩ : E)))
  have strict : T.range < Submodule.span F (Set.range D) := by
    apply lt_of_le_of_ne sub
    intro eq
    have : Nontrivial Y := finrank_pos_iff.mp (by omega : 0 < finrank F Y)
    obtain ⟨y,ny⟩ := exists_ne (0 : Y)
    obtain ⟨i,ni⟩ := hit_test cov sep nx ny
    have m : D i ∈ T.range := eq.symm ▸ (show D i ∈ Submodule.span F (Set.range D)
      from Submodule.subset_span ⟨i,rfl⟩)
    obtain ⟨l,hl⟩ := m
    have il : Function.Injective l := by
      intro u v huv
      apply inj i (fun h => ni (DFunLike.congr_fun h y))
      change D i u = D i v
      rw [← hl]
      exact congrArg (fun r : F => r • e x) huv
    have := LinearMap.finrank_le_finrank_of_injective il
    rw [finrank_self] at this
    omega
  obtain ⟨J,f,if',sp,li⟩ := exists_linearIndependent' F D
  let : Fintype J := Fintype.ofInjective f if'
  have h := Submodule.finrank_lt_finrank_of_lt strict
  rw [← sp,finrank_span_eq_card li,LinearMap.finrank_range_of_inj ti,finrank_linearMap,
    finrank_self,mul_one] at h
  obtain ⟨j⟩ := Function.Embedding.nonempty_of_card_le (α:=Fin 3) (β:=J)
    (by rw [Fintype.card_fin]; omega)
  exact ⟨f ∘ j,li.injective.comp j.injective,fun k => li.ne_zero (j k)⟩
end

-- ThreeLabels
/-! Three labels would account for the whole evaluation space. -/
section
variable {X U Y I : Type} [AddCommGroup X] [Module F X] [FiniteDimensional F X]
    [AddCommGroup U] [Module F U] [FiniteDimensional F U]
    [AddCommGroup Y] [Module F Y] [FiniteDimensional F Y]
    {E : Submodule F (X →ₗ[F] U)} {g : I → (Y →ₗ[F] X →ₗ[F] U)} {x : X}

theorem label_conflict [Fintype I] (cov : Covers E g) (sep : Separates E)
    (sim : ∀ i, Simple (g i)) (bad : dark E x) (nx : x ≠ 0)
    (dx : finrank F X = 4) (de : finrank F E = 4) (dy : 2 ≤ finrank F Y)
    (lim : finrank F (checks E g) ≤ 1) : False := by
  obtain ⟨f,dist,nz⟩ := three_values cov sep nx dy
    (fun _ n => (one_check cov sep sim bad nx lim n).1)
  let a := fun j => g (f j)
  choose l hl using (fun j => sim (f j))
  have matchQ (i j) : mark Y E (a i) = mark Y E (a j) :=
    (one_check cov sep sim bad nx lim (nz j)).2 _ (nz i)
  have mem (i j y) : (a i + a j) y ∈ E := by
    apply (mark_zero E _ y).mp
    rw [map_add,matchQ i j,twice]; rfl
  have diff : Function.Injective l := by
    intro i j h
    apply dist
    apply LinearMap.ext
    intro y
    have k := bad _ (mem i j y) (l i) (fun z hz => by
      simp only [a,LinearMap.add_apply,hl i y z hz,hl j y z (h ▸ hz),zero_add])
    exact (add_zero_iff _ _).mp k
  have val (i) := (factor_value (l:=l i) (a:=a i) (hl i) (nz i)).1
  have neq (i j k) : l i + l j ≠ l k := by
    intro e
    have h := DFunLike.congr_fun e x
    rw [LinearMap.add_apply,val,val,val,twice] at h
    exact zero_ne_one h
  let r : Y × Y →ₗ[F] (X →ₗ[F] U) := (a 0 + a 2).coprod (a 1 + a 2)
  have sub : r.range ≤ E := by
    rintro _ ⟨⟨y,z⟩,rfl⟩
    exact E.add_mem (mem 0 2 y) (mem 1 2 z)
  have inj : Function.Injective r := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    rintro ⟨y,z⟩ h
    change a 0 y + a 2 y + (a 1 z + a 2 z) = 0 at h
    have s : a 0 y + a 1 z + a 2 (y+z) = 0 := by
      rw [map_add,← h]; abel
    have e0 := isolated (a:=a 0 y) (b:=a 1 z) (c:=a 2 (y+z))
      (hl 0 y) (hl 1 z) (hl 2 _) (diff.ne (by decide)) (diff.ne (by decide)) (neq 0 1 2) s
    have e1 := isolated (a:=a 1 z) (b:=a 0 y) (c:=a 2 (y+z))
      (hl 1 z) (hl 0 y) (hl 2 _) (diff.ne (by decide)) (diff.ne (by decide)) (neq 1 0 2)
      (by rw [add_comm (a 1 z),s])
    have vanish (i y) (v : a i y = 0) : y = 0 := by
      apply (one_check cov sep sim bad nx lim (nz i)).1
      rw [map_zero]
      exact DFunLike.congr_fun v x
    exact Prod.ext (vanish 0 y e0) (vanish 1 z e1)
  have eq : r.range = E := Submodule.eq_of_le_of_finrank_le sub (by
    rw [LinearMap.finrank_range_of_inj inj,finrank_prod]; omega)
  let t := LinearMap.pi l
  have ti : Function.Injective t := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro u hu
    apply sep
    rw [← eq]
    rintro _ ⟨⟨y,z⟩,rfl⟩
    have v (i y) : a i y u = 0 := hl i y u (congrFun hu i)
    change a 0 y u + a 2 y u + (a 1 z u + a 2 z u) = 0
    simp only [v,add_zero]
  have bound := LinearMap.finrank_le_finrank_of_injective ti
  rw [finrank_pi,Fintype.card_fin] at bound
  omega

theorem no_dark [Fintype I] (cov : Covers E g) (sep : Separates E)
    (sim : ∀ i, Simple (g i)) (bad : dark E x) (nx : x ≠ 0)
    (dx : finrank F X = 4) (de : finrank F E = 4) (dy : finrank F Y = 4)
    (cap : Fintype.card I ≤ 18) (small : ∀ i, finrank F (value x (g i)).range ≤ 2) :
    False := by
  have : Nontrivial Y := finrank_pos_iff.mp (by omega : 0 < finrank F Y)
  obtain ⟨y,ny⟩ := exists_ne (0 : Y)
  obtain ⟨i,ni⟩ := hit_test cov sep nx ny
  have nz : value x (g i) ≠ 0 := fun h => ni (DFunLike.congr_fun h y)
  let q := mark Y E (g i)
  have ker : (value x (g i)).ker ≤ q.ker := by
    intro z hz
    obtain ⟨l,hl⟩ := sim i
    have t : value x (g i) z = 0 := hz
    exact (mark_zero E _ z).mpr (by
      rw [show g i z = 0 from LinearMap.ext fun w => by rw [(factor_value hl nz).2,t,smul_zero]; rfl]
      exact E.zero_mem)
  have d := Submodule.finrank_mono ker
  have b := (value x (g i)).finrank_range_add_finrank_ker
  have u := small i
  let G := fun j => (g j).domRestrict q.ker
  have rc : Covers E G := by
    have r : Covers E (fun j : (Finset.univ : Finset I) => (g j.val).domRestrict q.ker) :=
      restrict_cover E g cov q.ker _ (by simp)
    intro f
    exact (Submodule.span_mono (show Set.range (fun j : (Finset.univ : Finset I) =>
      (g j.val).domRestrict q.ker) ⊆ Set.range G from by
        rintro _ ⟨j,rfl⟩; exact ⟨j.val,rfl⟩)) (r f)
  have rs (j) : Simple (G j) := by
    obtain ⟨l,hl⟩ := sim j
    exact ⟨l,fun w => hl w.val⟩
  apply label_conflict rc sep rs bad nx dx de (by omega)
  have h : finrank F (checks E G) < finrank F (checks E g) :=
    lose_check (fun j => mark Y E (g j)) q (Submodule.subset_span ⟨i,rfl⟩) (value_mark sim bad nz)
  have a := span_budget E g cov
  rw [dy,de] at a
  unfold checks at *
  omega
end

-- ThinEighteen
/-! A plane on eighteen products via separation by simple tests. -/
section
variable {X U Y I : Type} [AddCommGroup X] [Module F X] [FiniteDimensional F X]
    [AddCommGroup U] [Module F U] [FiniteDimensional F U]
    [AddCommGroup Y] [Module F Y] [FiniteDimensional F Y]
    {E : Submodule F (X →ₗ[F] U)} {g : I → (Y →ₗ[F] X →ₗ[F] U)} {x : X}

theorem simple_grid [Fintype I] (cov : Covers E g) (sep : Separates E)
    (sim : ∀ i, Simple (g i)) (dx : finrank F X = 4) (de : finrank F E = 4)
    (dy : finrank F Y = 4) (cap : Fintype.card I ≤ 18)
    (small : ∀ x i, finrank F (value x (g i)).range ≤ 2) :
    ∃ (J : Type) (_ : Fintype J) (b : Basis J F X) (d : J → (X →ₗ[F] U)), Grid E b d ∧
      Submodule.span F (Set.range d) = E := by
  obtain ⟨inst,_⟩ := binary_size E
  let S := {e : E // ∃ l : X →ₗ[F] F, ∀ z, l z = 0 → e.val z = 0}
  let a : S → (X →ₗ[F] U) := fun e => e.val.val
  let B := Submodule.span F (Set.range a)
  have le : B ≤ E := Submodule.span_le.mpr (by rintro _ ⟨e,rfl⟩; exact e.val.property)
  have sp : Separates B := by
    intro x hx
    by_contra nx
    apply no_dark cov sep sim _ nx dx de dy cap (small x)
    intro e he l h
    exact hx e (Submodule.subset_span ⟨⟨⟨e,he⟩,l,h⟩,rfl⟩)
  have lim := (Submodule.finrank_mono le).trans (show finrank F E ≤ finrank F X by omega)
  have sa (i : S) : ∃ l : X →ₗ[F] F, ∀ z, l z = 0 → a i z = 0 := i.property
  obtain ⟨J,f,inj,hf,li⟩ := exists_linearIndependent' F a
  let : Fintype J := Fintype.ofInjective f inj
  obtain ⟨b,_⟩ := coordinate_tests sp le_rfl lim sa f hf li
  have eq : B = E := Submodule.eq_of_le_of_finrank_le le (by
    unfold B
    rw [← hf,finrank_span_eq_card li,← finrank_eq_card_basis b,de,dx])
  obtain ⟨K,fk,c,d,grid,h⟩ := grid_exists sep (show E ≤ B from eq.ge) lim sa
  exact ⟨K,fk,c,d,grid,h.trans eq⟩

variable {Z : Space} [Fintype I] {a b : M →ₗ[F] (I → F)} {h : Z →ₗ[F] (I → F)}

theorem thin_eighteen (rep : Formula Z h a b) (cap : Fintype.card I ≤ 18)
    (d : finrank F Z = 4) (w : width Z = 4) (ht : height Z ≤ 2) :
    ¬ NoRuling Z := by
  intro free
  obtain ⟨p,rp,fix⟩ := projection Z
  let E := (evaluate Z).range
  let T := post V (post Z p)
  let g := fun i => T (generator h b i)
  have cov : Covers E g := by
    intro f
    have eq : T (E.subtype.comp f) = E.subtype.comp f :=
      LinearMap.ext fun y => fix _ (f y).property
    rw [← eq]
    have le : Submodule.span F (Set.range (generator h b)) ≤
        (Submodule.span F (Set.range g)).comap T := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      exact Submodule.subset_span ⟨i,rfl⟩
    exact le (covers_trace rep f)
  have small (x : Z) (i) : finrank F (value x (g i)).range ≤ 2 := by
    have le : (value x (g i)).range ≤ images Z := by
      rintro _ ⟨y,rfl⟩
      exact rp ⟨generator h b i y x,rfl⟩
    exact (Submodule.finrank_mono le).trans ((images_dim Z).trans ht)
  have sim (i) : Simple (g i) := by
    obtain ⟨l,hl⟩ := simple_gen h b i
    refine ⟨l,fun y x hx => ?_⟩
    change p (generator h b i y x) = 0
    rw [hl _ _ hx,map_zero]
  obtain ⟨J,inst,c,q,grid,sp⟩ := simple_grid cov (separate_eval Z) sim d w vdim cap small
  let v := fun j => q j (c j)
  have live (j) : v j ∈ images Z := by
    have m : q j ∈ Submodule.span F (Set.range q) := Submodule.subset_span ⟨j,rfl⟩
    rw [sp] at m
    obtain ⟨t,e⟩ := m
    rw [show v j = mv (c j).val t from DFunLike.congr_fun e.symm (c j)]
    exact annihilates (c j).property t
  let f : J → images Z := fun j => ⟨_, live j⟩
  have inj : Function.Injective f :=
    fun _ _ he => grid.distinct free.apart (congrArg Subtype.val he)
  obtain ⟨inst,card⟩ := binary_size (images Z)
  have bound := (images_dim Z).trans ht
  have cc : Fintype.card J = 4 := (finrank_eq_card_basis c).symm.trans d
  have eq : Fintype.card J = Fintype.card (images Z) := by
    refine le_antisymm (Fintype.card_le_of_injective f inj) ?_
    rw [card,cc]
    exact Nat.pow_le_pow_right (by decide : 0 < 2) bound
  obtain ⟨j,e⟩ := ((Fintype.bijective_iff_injective_and_card f).mpr ⟨inj,eq⟩).2 0
  exact grid.live j (congrArg Subtype.val e)
end

-- SecondPlane
section
variable {I : Type} {a b c : M →ₗ[F] (I → F)} {u : V}
    {Z K H : Space} {p s : Finset I} [Fintype I]

structure Edge (a b c : M →ₗ[F] (I → F)) (s : Finset I) : Prop where
  size : s.card = 18
  rest : sᶜ.card = 24
  act : IsSupport (a.domRestrict (away a s)) sᶜ
  dim : finrank F (away a s) = 4
  w : width (away a s) = 2
  ht : height (away a s) = 4
  two : finrank F (away b sᶜ) = 2
  six : finrank F (away c s) = 6

theorem second_slice (e : Exact a b c) (ed : Edge a b c s) :
    ∃ u, u ∉ orth (away a s) ∧ 2 ≤ finrank F (slice (away a s) u) := by
  let G := away a s
  have w : width (rev G) = 4 := ed.ht
  have ht : height (rev G) = 2 := by unfold height; rw [rev_rev]; exact ed.w
  have d : finrank F (rev G) = 4 := by rw [dim_rev]; exact ed.dim
  by_contra! no
  have cost : Cost (rev G) 19 := by
    intro J inst h f g rep
    by_contra! bad
    apply thin_eighteen rep (by omega) d w ht.le
    intro K le pl
    have op := ruling_dims pl
    obtain ⟨v,P,nv,dp,k|k⟩ := pl
    · have wk := (ruling_size nv dp k).1
      have := cut le (n:=20) op.2 (by omega) J _ _ _ rep
      omega
    have rt : rev K = ((ruling v).domRestrict P).range := by
      rw [k]
      ext x
      constructor
      · rintro ⟨_,⟨x,rfl⟩,rfl⟩
        exact ⟨x,by ext; exact mul_comm _ _⟩
      rintro ⟨x,rfl⟩
      exact ⟨_,⟨x,rfl⟩,by ext; exact mul_comm _ _⟩
    have wk := (ruling_size nv dp rt).1
    have inj : Function.Injective ((ruling v).domRestrict P) := by
      obtain ⟨j,nj⟩ : ∃ j, v j ≠ 0 := by by_contra! no'; exact nv (funext no')
      intro x y hx
      ext i
      exact mul_right_cancel₀ nj (congrFun (congrFun hx i) j)
    obtain ⟨u,hu,nu⟩ : ∃ u ∈ orth (rev K), u ∉ orth G := by
      by_contra! wrong
      have q := Submodule.finrank_mono (show orth (rev K) ≤ orth G from fun _ m => wrong _ m)
      have v₁ := dims (rev K)
      have v₂ := dims G
      have v₃ : width G = 2 := ed.w
      omega
    have kk := rev_mono le
    rw [rev_rev] at kk
    have sub : rev K ≤ slice G u := fun _ h => mem_slice.mpr ⟨kk h,mem_orth.mp hu _ h⟩
    have sz := Submodule.finrank_mono sub
    rw [rt,LinearMap.finrank_range_of_inj inj,dp] at sz
    exact (no u nu).not_ge sz
  have := prices e ed.act (cost_rev cost)
  rw [ed.w,ed.two,ed.ht,ed.rest] at this
  omega
end

-- TwoExtra
/-! Adding two positions to a critical support cannot add a word. -/
section
variable {I : Type} {a b c : M →ₗ[F] (I → F)} {u : V}
    {Z K H : Space} {p s : Finset I} [Fintype I]

theorem enlarge_by (a : M →ₗ[F] (I → F)) (s p : Finset I) :
    finrank F (away a s) ≤ finrank F (away a (s ∪ p)) + p.card := by
  induction p using Finset.induction_on with
  | empty => rw [Finset.union_empty,Finset.card_empty,Nat.add_zero]
  | @insert i p ni ih =>
    have := grow_short a (s ∪ p) i
    rw [Finset.union_insert, Finset.card_insert_of_notMem ni]
    omega

theorem two_extra (e : Exact a b c) (n : Fintype.card I ≤ 42)
    (pb : Inputs b) (pc : Inputs c) (ed : Edge a b c s)
    (le : s ⊆ p) (sz : p.card ≤ 20) :
    away b pᶜ ≤ away b sᶜ := by
  have cs := ed.size
  have inc : away b sᶜ ≤ away b pᶜ := in_short
    (fun x h i m => inside_fit b s x h i fun k => m (le k))
  suffices d : finrank F (away b pᶜ) ≤ 2 by
    exact (Submodule.eq_of_le_of_finrank_le inc (d.trans ed.two.ge)).ge
  by_contra! big
  have w : 2 ≤ width (away b pᶜ) := by
    by_contra! low
    obtain ⟨K,k,d⟩ := take_dim (away b pᶜ) (show 3 ≤ finrank F (away b pᶜ) by omega)
    have f : Fits b K p := fun x h => inside_fit b p x (k h)
    have := (row_limits pb.ruling f ((width_mono k).trans (by omega))).2.1 d
    omega
  have h : height (away c p) ≤ 2 := by
    have := (sides e.cycle.cycle p).2
    omega
  have cmp := Finset.card_le_card le
  have ext := enlarge_by c s (p \ s)
  rw [Finset.union_sdiff_of_subset le,Finset.card_sdiff_of_subset le,ed.six] at ext
  have floor : Floor 23 c := by
    intro L q fl d lo
    by_contra! bad
    have := pc.four L q fl (by omega) d
    omega
  have sum := floor.growth (by decide) (off_fit c p) h (by omega)
  rw [Finset.card_compl] at sum
  omega

theorem code_bound (J : Type) [Fintype J] (D : Submodule F (J → F))
    (dist : ∀ x ∈ D, x ≠ 0 → ∀ t : Finset J, onSet t x → 3 ≤ t.card)
    (lo : 2 ≤ finrank F D) (high : Fintype.card J ≤ finrank F D + 2)
    (lim : Fintype.card J ≤ 6) : False := by
  have one : Lower D.subtype 1 3 := by
    intro P d t live
    have : Nontrivial P := (Module.finrank_pos_iff (R:=F) (M:=↥P)).mp (by omega)
    obtain ⟨x,nx⟩ := exists_ne (0 : P)
    exact dist x.val.val x.val.property (fun e => nx (Subtype.ext (Subtype.ext e))) _ (live x)
  have two : Lower D.subtype 2 5 :=
    next_lower one (by intro m a b; change m ≤ 3*(m-3) at b; omega)
  have three : Lower D.subtype 3 6 :=
    next_lower two (by intro m a b; change m ≤ 7*(m-5) at b; omega)
  have four : Lower D.subtype 4 7 :=
    next_lower three (by intro m a b; change m ≤ 15*(m-6) at b; omega)
  have step {k j : ℕ} (l : Lower D.subtype k j) (dim : k ≤ finrank F D) :
      j ≤ Fintype.card J := by
    obtain ⟨L,_,d⟩ := take_dim (⊤ : Submodule F D)
      (n:=k) (by rw [finrank_top]; exact dim)
    simpa using l L d Finset.univ (fun _ i m => False.elim (m (Finset.mem_univ i)))
  have h := step two lo
  have r := step three (by omega)
  have := step four (by omega)
  omega

theorem gap_code (e : Exact a b c) (n : Fintype.card I ≤ 42)
    (pb : Inputs b) (pc : Inputs c) (ed : Edge a b c s)
    {t : Finset I} (q : Finset I) (out : q ⊆ sᶜ) (full : t ∪ q = sᶜ)
    (small : q.card ≤ 6) (big : 4 ≤ finrank F (away b t))
    (large : q.card ≤ finrank F (away b t)) : False := by
  let r := (readAt q).comp (b.domRestrict (away b t))
  have fits (x : away b t) (p : Finset q) (z : onSet p (r x)) :
      Fits b (Submodule.span F {x.val}) (s ∪ p.image Subtype.val) := by
    intro y hy i hi
    obtain ⟨d,rfl⟩ := Submodule.mem_span_singleton.mp hy
    rw [map_smul,Pi.smul_apply]
    apply smul_eq_zero_of_right
    rw [Finset.mem_union] at hi
    have h : i ∈ t ∪ q := full.symm ▸ Finset.mem_compl.mpr (fun m => hi (.inl m))
    rcases Finset.mem_union.mp h with ht|m
    · exact congrFun (LinearMap.mem_ker.mp x.property) ⟨i,ht⟩
    exact z ⟨i,m⟩ fun k => hi (.inr (Finset.mem_image.mpr ⟨_,k,rfl⟩))
  have back (x : away b t) (p : Finset q) (z : onSet p (r x)) (cp : p.card ≤ 2) :
      x.val ∈ away b sᶜ := by
    have count := Finset.card_union_le s (p.image Subtype.val)
    have ci : (p.image Subtype.val).card ≤ p.card := Finset.card_image_le
    have cs := ed.size
    exact two_extra e n pb pc ed Finset.subset_union_left (by omega)
      (in_short (fits x p z) (Submodule.subset_span (Set.mem_singleton _)))
  have ker : r.ker.map (away b t).subtype ≤ away b sᶜ := by
    rintro _ ⟨x,hx,rfl⟩
    exact back x ∅ (by rw [LinearMap.mem_ker.mp hx]; exact fun _ _ => rfl) (by simp)
  have kd := Submodule.finrank_mono ker
  rw [Submodule.finrank_map_subtype_eq,ed.two] at kd
  have eq := r.finrank_range_add_finrank_ker
  apply code_bound q r.range _ (by omega) (by rw [Fintype.card_coe]; omega)
    (by rw [Fintype.card_coe]; exact small)
  rintro _ ⟨x,rfl⟩ nz p hp
  by_contra! bad
  have h := back x p hp (by omega)
  exact nz (funext fun i => inside_fit b s x.val h i.val (Finset.mem_compl.mp (out i.property)))
end

-- Eighteen
section
variable {I : Type} {a b c : M →ₗ[F] (I → F)} {u : V}
    {Z K H : Space} {p s : Finset I} [Fintype I]

theorem no_second (e : Exact a b c) (n : Fintype.card I ≤ 42)
    (pa : Inputs a) (pb : Inputs b) (pc : Inputs c)
    (ed : Edge a b c s) (le : K ≤ away a s) (w : width K ≤ 1) (d : finrank F K = 2) :
    False := by
  obtain ⟨v,nv,P,dp,inc⟩ := row_plane K w d
  let h := (a.comp (ruling v)).domRestrict P
  let t := Finset.univ.filter fun i => ∃ y : P, h y i ≠ 0
  have ht : IsSupport h t := fun i => by simp [t]
  have ts : t ⊆ sᶜ := by
    intro i m
    obtain ⟨y,l⟩ := (ht i).mp m
    exact of_not_not fun k => l (off_fit a s _ (le (inc y)) i k)
  have sz := (pa.ruling v nv).1.1 P dp t (fun y => on_actual ht y)
  have nb := neighbours c a b e.cycle.cycle v P t ht
  change 28 ≤ t.card + finrank F (away c t) + finrank F (away b t) at nb
  let L := ((ruling v).domRestrict P).range
  have fl : Fits a L t := by
    rintro _ ⟨x,rfl⟩
    exact on_actual ht x
  have hl : height L = 2 := (ruling_size (K:=L) nv dp rfl).2
  have side := behind e fl (off_fit c t) (fun _ m k => Finset.mem_compl.mp k m)
  have cap := four_cap e.cycle.cycle n pc pa pb sz (by omega)
  let q := sᶜ \ t
  have full : t ∪ q = sᶜ := Finset.union_sdiff_of_subset ts
  have cnt : q.card = 24 - t.card := (Finset.card_sdiff_of_subset ts).trans (by rw [ed.rest])
  have lim := Finset.card_le_card ts
  rw [ed.rest] at lim
  have z : finrank F (away c sᶜ) = 0 := by
    have high := (sides e s).2
    rw [ed.ht] at high
    have := rectangle (away c sᶜ)
    rw [show width (away c sᶜ) = 0 by omega,zero_mul] at this
    omega
  have cmp := enlarge_by c t q
  rw [full,z] at cmp
  exact gap_code e n pb pc ed q Finset.sdiff_subset full (by omega) (by omega) (by omega)
end

end Audit43.Binary.Eighteen
end
