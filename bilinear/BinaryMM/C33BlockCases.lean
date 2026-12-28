import BinaryMM.C32BlockTable

/-!
# 33. The last entries of the block table
-/

set_option autoImplicit false

noncomputable section
namespace Audit43.Binary.Eight.Early.TableProof
open Module Expansion Costing Twenty Nineteen Eighteen TwentyOne TwentyTwo TwentyThree Square Geo Finset
open Fixed
open scoped Classical

-- TablePostFull
/-! First raise the three-space entry past fifteen, then the full
rectangle past thirty-two. -/
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)}
  {u v : V} {H G : Space}  {s p q t : Finset I}

variable {h : H →ₗ[F] (I → F)}

variable {D : Submodule F (I → F)} {i j : I}

variable {ξ ψ : Level} {k m : ℕ}

def post32 : Level := ⟨16,24,26,28,30,33⟩
def post15 : Level := ⟨16,24,26,28,30,32⟩

theorem tiny_row : Across.Row I raised 3 16 := fun {_ _ _} e {_ _} =>
  no_tiny e.eq e.n e.data e.bc

theorem full_row : Across.Row I raised 8 33 := by
  intro a b c e H s fit w d
  obtain ⟨p,sub,f⟩ := e.setup fit w (by omega) (.inl (by omega))
  have lo : 32 ≤ p.card := (e.data.1.layer _ _ f.fits (.inl w)).2.2.2.2.2.2.2.2 d.ge
  have := card_le_card sub
  by_contra! low
  obtain ⟨K,U,_,_,ht,dim,bfit,len⟩ := f.lifted d (by omega)
  have := e.cycle.row tiny_row bfit (.inr ht) dim.ge
  omega

theorem post_full (e : Across raised a b c) : Across post32 a b c := by
  have small : Across post15 a b c := e.push tiny_row (by
    simp only [post15,raised,Level.allows]; intros; omega)
  have lift {a b c : M →ₗ[F] (I → F)} (e : Across raised a b c) (h : Data post15 a) : Data post32 a := by
    refine ⟨h.plane,h.full,?_⟩
    intro H s fit sm
    obtain ⟨l,u,v,w,t,g,r,b,_⟩ := h.layer H s fit sm
    exact ⟨l,u,v,w,t,g,r,b,e.row full_row fit sm⟩
  exact ⟨e.eq,e.n,⟨lift e small.data.1,lift e.cycle small.data.2.1,
    lift e.cycle.cycle small.data.2.2⟩,e.ab,e.bc,e.ca⟩

theorem first_table (e : Exact a b c) (n : Fintype.card I ≤ 42)
    (ab : IndependentPairs a b) (bc : IndependentPairs b c) (ca : IndependentPairs c a)
    (pa : Start18 a) (pb : Start18 b) (pc : Start18 c) :
    Across post32 a b c :=
  post_full ⟨e,n,first_flags e n pa pb pc,ab,bc,ca⟩
end

-- TableSpread
/-! When deleting one label decreases the collective image, it also
does so on every smaller space where that label is still active. -/
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)}
  {u v : V} {H G : Space}  {s p q t : Finset I}

variable {h : H →ₗ[F] (I → F)}

variable {D : Submodule F (I → F)} {i j : I}

namespace Change

variable {e f g : Change h} {d v : I → F} {m : ℕ}

variable {r W : Finset I}

omit [Fintype I] in
theorem tail_iff {x : M} : x ∈ tail h s ↔ ∃ y : H, y.val = x ∧ ∀ i ∈ s, h y i = 0 := by
  constructor
  · rintro ⟨y,m,rfl⟩
    exact ⟨y,rfl,fun i hi => congrFun (LinearMap.mem_ker.mp m) ⟨i,hi⟩⟩
  rintro ⟨y,rfl,g⟩
  exact ⟨y,LinearMap.mem_ker.mpr (funext fun i => g _ i.property),rfl⟩

omit [Fintype I] in
theorem tail_anti (st : s ⊆ t) : tail h t ≤ tail h s := by
  intro x hx
  obtain ⟨y,eq,v⟩ := tail_iff.mp hx
  exact tail_iff.mpr ⟨y,eq,fun i m => v i (st m)⟩

omit [Fintype I] in
theorem tail_insert (h : H →ₗ[F] (I → F)) (i : I) (s : Finset I) :
    finrank F (tail h s) ≤ finrank F (tail h (insert i s)) + 1 := by
  let g := ((LinearMap.proj i).comp h).comp (Submodule.inclusion (tail_le h s))
  have inc : g.ker.map (tail h s).subtype ≤ tail h (insert i s) := by
    rintro z ⟨v,m,rfl⟩
    refine tail_iff.mpr ⟨Submodule.inclusion (tail_le h s) v,rfl,?_⟩
    intro j p
    rcases mem_insert.mp p with rfl|u
    · exact LinearMap.mem_ker.mp m
    exact tail_zero v u
  have le := Submodule.finrank_mono inc
  rw [Submodule.finrank_map_subtype_eq] at le
  have := scalar_cut g
  omega

omit [Fintype I] in
theorem tail_spread (st : s ⊆ t) (l : height (tail h (insert i s)) < height (tail h s))
    (act : tail h (insert i t) ≠ tail h t) :
    height (tail h (insert i t)) < height (tail h t) := by
  have le : tail h (insert i t) ≤ tail h t := tail_anti (subset_insert _ _)
  by_contra! bad
  have eq := same_orth le (le_antisymm (height_mono le) bad)
  have out : ¬ tail h t ≤ tail h (insert i t) := fun u => act (le_antisymm le u)
  obtain ⟨x,mx,nx⟩ := Set.not_subset.mp out
  obtain ⟨v,rfl,hv⟩ := tail_iff.mp mx
  have one : h v i = 1 := (binary_scalar _).resolve_left fun z => nx
    (tail_iff.mpr ⟨v,rfl,fun j m => (mem_insert.mp m).elim (fun e => e.symm ▸ z) (hv _)⟩)
  have sub : tail h s ≤ tail h (insert i s) ⊔ tail h t := by
    intro x hx
    obtain ⟨w,rfl,hw⟩ := tail_iff.mp hx
    rcases binary_scalar (h w i) with z|z
    · apply (le_sup_left : tail h (insert i s) ≤ _)
      exact tail_iff.mpr ⟨w,rfl,fun j m => (mem_insert.mp m).elim (fun e => e.symm ▸ z) (hw _)⟩
    refine Submodule.mem_sup.mpr ⟨(w-v).val,tail_iff.mpr ⟨w-v,rfl,?_⟩,v.val,mx,sub_add_cancel _ _⟩
    intro j m
    rw [map_sub,Pi.sub_apply,sub_eq_zero]
    rcases mem_insert.mp m with rfl|u
    · exact z.trans one.symm
    exact (hw _ u).trans (hv _ (st u)).symm
  have no : orth (rev (tail h (insert i s))) ≤ orth (rev (tail h s)) := by
    have inc := orth_anti (rev_mono sub)
    rw [rev,Submodule.map_sup] at inc
    refine le_trans ?_ inc
    intro u hu
    apply mem_orth.mpr
    intro x m
    obtain ⟨v,vm,w,mw,rfl⟩ := Submodule.mem_sup.mp m
    have v0 := mem_orth.mp hu v vm
    have w0 : mv w u = 0 := (mem_orth (H:=rev (tail h t))).mp (eq ▸
      (orth_anti (rev_mono (tail_anti (insert_subset_insert i st))) hu)) w mw
    change evaluate ⊤ u ⟨v+w,Submodule.mem_top⟩ = 0
    have a : evaluate ⊤ u ⟨v,Submodule.mem_top⟩ = 0 := v0
    have b : evaluate ⊤ u ⟨w,Submodule.mem_top⟩ = 0 := w0
    exact (map_add (evaluate ⊤ u) ⟨v,Submodule.mem_top⟩ ⟨w,Submodule.mem_top⟩).trans
      (by rw [a,b,zero_add])
  have := Submodule.finrank_mono no
  have := dims (rev (tail h (insert i s)))
  have := dims (rev (tail h s))
  unfold height at l
  omega

end Change
end

-- TableCompressed
/-! A subset of maximum size on which the image remains unchanged
controls the rank of the entire set of leftover labels. -/
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)}
  {u v : V} {H G : Space}  {s p q t : Finset I}

variable {h : H →ₗ[F] (I → F)}

variable {D : Submodule F (I → F)} {i j : I}

namespace Change

variable {e f g : Change h} {d v : I → F} {m : ℕ}

variable {r W : Finset I}

omit [Fintype I] in
theorem many_drop (sub : s ⊆ W)
    (saturated : ∀ i ∈ W, i ∉ s → height (tail h (insert i s)) < height (tail h s)) :
    finrank F (tail h s) + height (tail h W) ≤
      finrank F (tail h W) + height (tail h s) := by
  suffices aux : ∀ t, t ⊆ W → finrank F (tail h s) + height (tail h (s ∪ t)) ≤
      finrank F (tail h (s ∪ t)) + height (tail h s) by
    have y := aux W (Subset.refl _)
    rw [union_eq_right.mpr sub] at y
    exact y
  intro t
  induction t using Finset.induction_on with
  | empty => intro; rw [union_empty]
  | @insert i t hi ih =>
    intro m
    obtain ⟨mi,mt⟩ := insert_subset_iff.mp m
    have k := ih mt
    rw [union_insert]
    by_cases h' : i ∈ s
    · rw [insert_eq_of_mem (mem_union_left t h')]
      exact k
    by_cases eq : tail h (insert i (s ∪ t)) = tail h (s ∪ t)
    · rwa [eq]
    have := tail_spread subset_union_left (saturated _ mi h') eq
    have := tail_insert h i (s ∪ t)
    omega

omit [Fintype I] in
theorem compressed (h : H →ₗ[F] (I → F)) (W : Finset I) (d : ℕ)
    (lose : ∀ s ⊆ W, s.card = d+1 → height (tail h s) < height H) :
    readRank h W + height (tail h W) ≤ height H + d := by
  let T := W.powerset.filter fun s => height (tail h s) = height H
  have bot : tail h ∅ = H := by
    apply le_antisymm (tail_le _ _)
    intro x m
    exact tail_iff.mpr ⟨⟨_,m⟩,rfl,fun _ i => (notMem_empty _ i).elim⟩
  have n : T.Nonempty := ⟨∅,by simp [T,bot]⟩
  obtain ⟨s,m,top⟩ := exists_max_image T card n
  obtain ⟨u,v⟩ := mem_filter.mp m
  have sub := mem_powerset.mp u
  have len : s.card ≤ d := by
    by_contra! hi
    obtain ⟨p,_,psub,eq⟩ := exists_subsuperset_card_eq (empty_subset s)
      (show (∅ : Finset I).card ≤ d+1 by simp) hi
    have := lose p (psub.trans sub) eq
    have := height_mono (tail_anti (h:=h) psub)
    omega
  have all (i : I) (mi : i ∈ W) (ni : i ∉ s) :
      height (tail h (insert i s)) < height (tail h s) := by
    rw [v]
    apply lt_of_le_of_ne (height_mono (tail_le _ _))
    intro eq
    have lim := top _ (show insert i s ∈ T from mem_filter.mpr
      ⟨mem_powerset.mpr (insert_subset_iff.mpr ⟨mi,sub⟩),eq⟩)
    rw [card_insert_of_notMem ni] at lim
    omega
  have := many_drop sub all
  have := tail_size h W
  have := tail_size h s
  have hi : readRank h s ≤ s.card := by
    have l := ((readAt s).comp h).range.finrank_le
    rwa [finrank_pi,Fintype.card_coe] at l
  omega

end Change
end

-- TableClusters
/-! Passing between grouped positions and the original support. -/
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)}
  {u v : V} {H G : Space}  {s p q t : Finset I}

variable {h : H →ₗ[F] (I → F)}

variable {D : Submodule F (I → F)} {i j : I}

variable {ξ : Level} {e : Exact a b c}

namespace Board
variable (f : Board ξ a b c H s)
include f

def clusters (a : M →ₗ[F] (I → F)) (H : Space) (s : Finset I)
    (W : Finset s) := W.biUnion (Boundary.group (front a H s))

def original (a : M →ₗ[F] (I → F)) (H : Space) (s : Finset I)
    (W : Finset s) := (clusters a H s W).image Subtype.val

def Multiplicity (a : M →ₗ[F] (I → F)) (H : Space) (s : Finset I) (r : ℕ) : Prop :=
  ∀ i : s, (Boundary.group (front a H s) i).card ≤ r

omit [Fintype I] f in
theorem original_size (W : Finset s) {r : ℕ} (mult : Multiplicity a H s r) :
    W.card ≤ (original a H s W).card ∧ (original a H s W).card ≤ W.card*r := by
  unfold original
  rw [card_image_of_injective _ Subtype.val_injective]
  constructor
  · apply card_le_card
    intro i mi
    exact mem_biUnion.mpr ⟨i,mi,mem_filter.mpr ⟨mem_univ _,fun _ => rfl⟩⟩
  unfold clusters
  refine card_biUnion_le.trans ((sum_le_sum (fun i _ => mult i)).trans ?_)
  rw [sum_const,smul_eq_mul]

theorem labels_count (W : Finset s) {r : ℕ} (mult : Multiplicity a H s r) :
    W.card ≤ r * (2 ^ Change.readRank (front a H s) W - 1) := by
  let h := front a H s
  let L := marks h W
  obtain ⟨inst,cnt⟩ := binary_size L
  let U := (univ.erase (0 : L)).image Subtype.val
  have sub : ∀ i ∈ W, mark h i ∈ U := by
    intro i mi
    obtain ⟨y,m⟩ := f.act i
    refine mem_image.mpr ⟨⟨_,marked mi⟩,mem_erase.mpr ⟨?_,mem_univ _⟩,rfl⟩
    intro e
    exact m (DFunLike.congr_fun (congrArg Subtype.val e) y)
  have lim (v) (m : v ∈ U) : (W.filter fun i => mark h i = v).card ≤ r := by
    by_cases pos : (W.filter fun i => mark h i = v).Nonempty
    · obtain ⟨i,mi⟩ := pos
      refine (card_le_card ?_).trans (mult i)
      intro j mj
      exact mem_filter.mpr ⟨mem_univ _,fun y =>
        DFunLike.congr_fun ((mem_filter.mp mi).2.trans (mem_filter.mp mj).2.symm) y⟩
    rw [not_nonempty_iff_eq_empty.mp pos,card_empty]
    exact Nat.zero_le _
  have bound := card_le_mul_card_image_of_maps_to sub r lim
  unfold U at bound
  rw [card_image_of_injective _ Subtype.val_injective,card_erase_of_mem (mem_univ _),
    card_univ,cnt] at bound
  rw [Change.readRank,← marks_rank]
  exact bound

theorem tail_fit (W : Finset s) :
    Fits a (Change.tail (front a H s) W) (s \ original a H s W) := by
  intro x m i ni
  by_cases h : i ∈ s
  · have p : i ∈ original a H s W := of_not_not fun u => ni (mem_sdiff.mpr ⟨h,u⟩)
    obtain ⟨j,q,rfl⟩ := mem_image.mp p
    obtain ⟨k,mk,eq⟩ := mem_biUnion.mp q
    obtain ⟨z,rfl,zero⟩ := Change.tail_iff.mp m
    have same : Same (front a H s) k j := (mem_filter.mp eq).2
    exact (same z).symm.trans (zero _ mk)
  exact f.fits _ (Change.tail_le _ _ m) _ h

omit f in
theorem fit_back (e : Change (front a H s)) (W : Finset s) :
    Fits c (away (e.back ((readAt s).comp c)) Wᶜ) (sᶜ ∪ original a H s W) := by
  intro x hx i mi
  have inside : i ∈ s := of_not_not fun p => mi (mem_union_left _ (mem_compl.mpr p))
  let j : s := ⟨i,inside⟩
  by_contra bad
  obtain ⟨k,eq,m⟩ := e.right ((readAt s).comp c x) j bad
  have mk : k ∈ W := of_not_not fun p => m (away_iff.mp hx k (mem_compl.mpr p))
  exact mi (mem_union_right _ (mem_image.mpr ⟨j,mem_biUnion.mpr
    ⟨k,mk,mem_filter.mpr ⟨mem_univ _,fun y => (eq y).symm⟩⟩,rfl⟩))

end Board
end

-- TableDrop
/-! A set of δ+1 leftover positions forces a loss of image. Any one
matrix in the preceding slot suffices at full height. When one image
direction is missing we use the ruling plane bound. -/
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)}
  {u v : V} {H G : Space}  {s p q t : Finset I}

variable {h : H →ₗ[F] (I → F)}

variable {D : Submodule F (I → F)} {i j : I}

variable {ξ : Level} {e : Exact a b c}

namespace Board
variable (f : Board ξ a b c H s)
include f

theorem support_drop {r δ : ℕ} (mult : Multiplicity a H s r)
    (e : Change (front a H s)) (S : Finset s)
    (pay : s.card ≤ 12 + height H + δ + e.spent ((readAt s).comp c) S)
    (ht : 3 ≤ height H)
    (off : height H = 3 → 42 + (δ+1)*r ≤ s.card + 20)
    (W : Finset s) (sub : W ⊆ Sᶜ) (len : W.card = δ+1) :
    height (Change.tail (front a H s) W) < height H := by
  let B := e.back ((readAt s).comp c)
  let L := away B Wᶜ
  have fit : Fits c L (sᶜ ∪ original a H s W) := fit_back e W
  have h := behind f.eq (f.tail_fit W) fit (by
    intro i mi ni
    obtain ⟨inside,out⟩ := mem_sdiff.mp mi
    exact (mem_union.mp ni).elim (fun u => mem_compl.mp u inside) out)
  have d : finrank F (away B S) + S.card = 16 + e.spent ((readAt s).comp c) S := away_rank e S
  have dis : S ⊆ Wᶜ := fun i m => mem_compl.mpr fun z => mem_compl.mp (sub z) m
  have le := grow_off B dis
  have size := card_le_univ W
  rw [Fintype.card_coe] at size
  rw [card_compl,Fintype.card_coe] at le
  have high : 5 ≤ height H + finrank F L := by unfold L; omega
  have lim := (rectangle L).trans (Nat.mul_le_mul_left _ (Eighteen.area L).2)
  have hi := (Eighteen.area H).2
  by_contra! miss
  have eq : height H = 3 := by omega
  have lo := thin_two f.data.2.2.plane fit (by omega) (by omega)
  have ct := (original_size W mult).2
  rw [len] at ct
  have cap := (card_union_le sᶜ (original a H s W))
  rw [card_compl] at cap
  have := f.n
  have := card_le_univ s
  have := off eq
  omega

theorem remaining_data {r δ : ℕ} (mult : Multiplicity a H s r)
    (e : Change (front a H s)) (S : Finset s)
    (pay : s.card ≤ 12 + height H + δ + e.spent ((readAt s).comp c) S)
    (ht : 3 ≤ height H)
    (off : height H = 3 → 42 + (δ+1)*r ≤ s.card + 20) :
    ∃ (L : Space) (P : Finset I) (l : ℕ),
      Fits a L P ∧ Costing.width L ≤ 2 ∧ P.card ≤ S.card ∧
      l + finrank F L = finrank F H ∧
      l + height L ≤ height H + δ ∧ finrank F L ≤ 2 * height L ∧
      (height L ≤ 1 → 2 ≤ finrank F L → 21 ≤ P.card) ∧
      s.card ≤ S.card + r * (2^l-1) ∧ ξ.allows (finrank F L) P.card := by
  let h := front a H s
  let L := Change.tail h Sᶜ
  let P := s \ original a H s Sᶜ
  have len : P.card ≤ S.card := by
    have sub : original a H s Sᶜ ⊆ s := by
      intro i m
      obtain ⟨j,_,rfl⟩ := mem_image.mp m
      exact j.property
    have lo := (original_size Sᶜ mult).1
    rw [card_compl,Fintype.card_coe] at lo
    unfold P
    rw [card_sdiff_of_subset sub]
    omega
  have fit := f.tail_fit Sᶜ
  have w : Costing.width L ≤ 2 := (width_mono (Change.tail_le _ _)).trans f.width.le
  refine ⟨L,P,Change.readRank h Sᶜ,fit,w,len,Change.tail_size _ _,
    Change.compressed _ _ _ (f.support_drop mult e S pay ht off),
    (rectangle L).trans (Nat.mul_le_mul_right _ w),?_,?_,
    f.data.1.layer _ _ fit (.inl w)⟩
  · intro u d
    apply thin_two f.data.1.flip.plane (fits_flip fit) u
    rw [dim_rev]
    exact d
  have c := f.labels_count Sᶜ mult
  rw [card_compl,Fintype.card_coe] at c
  unfold h
  omega

end Board
end

-- TableRefined
/-! Refined flag search, with a combined (6,3) fee and short-code tests. -/
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)}
  {u v : V} {H G : Space}  {s p q t : Finset I}

variable {h : H →ₗ[F] (I → F)}

variable {D : Submodule F (I → F)} {i j : I}

namespace Change

def required (k q u n : ℕ) : ℕ :=
  if k = 4 ∧ 4 ≤ u then max (require k q u n) (q+10) else require k q u n

theorem Need.next {e f : Change h} {n k m : ℕ} (need : Need e D s n) (fix : Fix e s f)
    (low : LowerStep f D s m) (left : finrank F (f.inside D s) + (k+1) = finrank F D)
    (sub : s ⊆ t) : Need f D t (required k s.card m n) := by
  have ok := need.more fix low left sub
  intro g l T incl num
  have prev := ok g l T incl num
  unfold required
  split
  · rename_i yes
    refine max_le prev ?_
    have h := l.smaller sub
    have lo : LowerStep g D s m := fun e k => low e (h.trans k)
    obtain ⟨K,dim,lb⟩ := segment g lo (sub.trans incl)
    by_contra! small
    rw [h.inside,num] at dim
    exact Forbidden.impossible Forbidden.nine (R:=K.subtype) (by omega)
      (by rw [Fintype.card_coe,card_sdiff_of_subset (sub.trans incl)]; omega)
      (fun x n => yes.2.trans (lb x n))
  exact prev

end Change

namespace Test
open Change
variable {t : Test} {k q r u p v n : ℕ}

def newCost (t : Test) (k r u p v : ℕ) :=
  if u = 6 ∧ v = 3 then max (p+6) (r+t.fee k v) else r+t.fee k v

def run (t : Test) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, q, r, _, _, _, n => !(t.cheap 0 q r) || decide (q < n) || t.exit q r
  | k+1, q, r, u, p, m, n => !(t.cheap (k+1) q r) ||
      (List.range (t.positions+1-q-m)).all fun i =>
        let v := m + i
        t.run k (q+v) (t.newCost k r u p v) v r ((v+1)/2) (required k q v n)

theorem new_step {m : ℕ} (ck : t.run (k+1) q r u p m n = true) (good : t.cheap (k+1) q r = true)
    (v : ℕ) (lo : m ≤ v) (hi : q+v ≤ t.positions) :
    t.run k (q+v) (t.newCost k r u p v) v r ((v+1)/2) (required k q v n) = true := by
  rw [run,good,Bool.not_true,Bool.false_or,List.all_eq_true] at ck
  have use := ck (v-m) (List.mem_range.mpr (by omega))
  rw [Nat.add_sub_of_le lo] at use
  exact use

end Test
end

-- TableWalk
/-! Justification of the refined search. -/
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)}
  {u v : V} {H G : Space}  {s p q t : Finset I}

variable {h : H →ₗ[F] (I → F)}

variable {D : Submodule F (I → F)} {i j : I}

namespace Run
open Change
variable {t : Test} (f : Run t h b D) {e : Change h} {d : I → F} {k u p r : ℕ}
include f

theorem valid (count : finrank F (e.inside D s) + k = finrank F D) (pay : r ≤ e.spent b s) :
    t.cheap k s.card r = true := by
  have lim := e.spent_room b s
  have a := card_le_univ s
  have v := f.len
  have z := f.cnt
  have c := f.bound e s
  have := f.rk
  unfold Test.cheap
  exact decide_eq_true (by omega)

theorem next_pay (k : ℕ) (md : d ∈ D) (low : LowerStep e D s (hit s (e.f d)).card)
    (nz : ¬ onSet s (e.f d)) (pay : r ≤ e.spent b s) (prev : History e D b s u p) :
    t.newCost k r u p (hit s (e.f d)).card ≤ e.spent b (s ∪ hit s (e.f d)) := by
  have mul : t.fee k (hit s (e.f d)).card ≤ readRank h (hit s (e.f d)) :=
    max_le ((Nat.log2_lt (grows.mpr nz).ne').mpr (patch_log f.act md low)) (f.high _ k)
  have use := (Nat.add_le_add pay mul).trans (patch f.ort e md s)
  unfold Test.newCost
  split
  · rename_i h
    obtain ⟨rfl,a⟩ := h
    exact max_le (prev.six f.act f.ort md a) use
  exact use

theorem walk (k : ℕ) (e : Change h) (s : Finset I) (r u p m n : ℕ)
    (count : finrank F (e.inside D s) + k = finrank F D) (pay : r ≤ e.spent b s)
    (prev : History e D b s u p) (need : Need e D s n) (req : LowerStep e D s m)
    (ck : t.run k s.card r u p m n = true) : False := by
  induction k generalizing e s r u p m n with
  | zero =>
    have val := f.valid count pay
    have len := need.done count
    rw [Test.run,val,Bool.not_true,Bool.false_or,decide_eq_false (not_lt.mpr len),Bool.false_or] at ck
    exact f.done e s r pay (count.trans f.rk) ck
  | succ k ih =>
    obtain ⟨g,hg,d,md,nz,low⟩ := pick (e:=e) (s:=s) (D:=D) (by omega)
    have cnt : finrank F (g.inside D s) + (k+1) = finrank F D := by rwa [hg.inside]
    have amount : r ≤ g.spent b s := by rwa [hg.cost]
    let T := hit s (g.f d)
    have next : finrank F (g.inside D (s ∪ T)) + k = finrank F D := by
      have eq := increase md nz low
      unfold T
      omega
    have charge := f.next_pay k md low nz amount (prev.move hg)
    have eq : (s ∪ T).card = s.card + T.card := card_union_of_disjoint (hit_disjoint _ _)
    have high := card_le_univ (s ∪ T)
    rw [f.len,eq] at high
    refine ih g (s ∪ T) _ T.card r ((T.card+1)/2) (required k s.card T.card n)
      next charge (fun _ => ⟨s,d,md,low,rfl,rfl,amount⟩)
      (need.next hg low cnt subset_union_left) (residual md low) ?_
    rw [eq]
    exact Test.new_step ck (f.valid count pay) T.card (req _ hg _ md nz) high

theorem refined {m : ℕ} (start : LowerStep (Change.start h) D ∅ m)
    (checked : t.run t.relations 0 0 0 0 m 0 = true) : False := by
  apply f.walk t.relations (Change.start h) ∅ 0 0 0 m 0 _ (Nat.zero_le _)
    (fun m => by omega) (fun _ _ _ _ _ => Nat.zero_le _) start
    (by rw [card_empty]; exact checked)
  have bot : (Change.start h).inside D ∅ = ⊥ := by
    apply le_bot_iff.mp
    intro x m
    exact show x = 0 from funext fun i => (inside_iff.mp m).2 i (notMem_empty _)
  rw [bot,finrank_bot,zero_add,f.rk]

end Run
end

-- TableFourChecks
/-! The tests for the second improvements of the three, six,
and seven dimensional rows. -/
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)}
  {u v : V} {H G : Space}  {s p q t : Finset I}

variable {h : H →ₗ[F] (I → F)}

variable {D : Submodule F (I → F)} {i j : I}

def z26 : Test := ⟨26,5,16,1,fun _ _ => 0, fun q r => decide (q ≤ 15 ∧ 10 ≤ r)⟩
def y26 : Test := ⟨26,5,15,0,fun _ _ => 0, fun q r =>
  decide (q ≤ 18 ∧ 11 ≤ r ∨ q ≤ 15 ∧ 10 ≤ r)⟩
def z28 : Test := ⟨28,6,16,0,fun _ _ => 0, fun q r => decide (q ≤ 18 ∧ 12 ≤ r)⟩
def z30 : Test := ⟨30,6,16,0,fun _ u => if 13 ≤ u then 5 else if 7 ≤ u then 4 else 0, fun q r =>
  decide (q ≤ 26 ∧ 14 ≤ r ∨ q ≤ 20 ∧ 13 ≤ r)⟩

set_option maxHeartbeats 1200000 in
theorem check_z26 : z26.run 5 0 0 0 0 4 0 = true := by decide +kernel

set_option maxHeartbeats 1200000 in
theorem check_y26 : y26.run 5 0 0 0 0 4 0 = true := by decide +kernel

set_option maxHeartbeats 1200000 in
theorem check_z28 : z28.run 6 0 0 0 0 2 0 = true := by decide +kernel

set_option maxHeartbeats 1800000 in
theorem check_z30 : z30.run 6 0 0 0 0 6 0 = true := by decide +kernel
end

-- TableCopyStart
/-! Lower bound for the first step with repeated labels. -/
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)}
  {u v : V} {H G : Space}  {s p q t : Finset I}

variable {h : H →ₗ[F] (I → F)}

variable {D : Submodule F (I → F)} {i j : I}

variable {ξ : Level} {e : Exact a b c}

namespace Board
variable (f : Board ξ a b c H s)
include f

theorem copies {r : ℕ}
    (small : ∀ d l, finrank F H ≤ d+1 → ξ.allows d l → s.card ≤ l+r) :
    Multiplicity a H s r := by
  intro i
  obtain ⟨d,m,h⟩ := f.mult i
  have := small _ _ m h
  have k := card_le_univ (Boundary.group (front a H s) i)
  rw [Fintype.card_coe] at k
  omega

theorem begin_group {r m : ℕ} (mult : Multiplicity a H s r)
    (lo : ∀ k l, finrank F (away b s) < k → ξ.allows k l → 42 + m*r ≤ s.card+l)
    (pos : 0 < r) :
    Change.LowerStep (Change.start (front a H s)) (echoes b H s) ∅ m := by
  intro g _ d md nz
  let W := Change.hit ∅ (g.f d)
  have n : d ≠ 0 := fun z => nz (by rw [z,map_zero]; exact fun _ _ => rfl)
  have fit : onSet (clusters a H s W) d := by
    intro i mi
    by_contra bad
    obtain ⟨k,eq,u⟩ := g.left d i bad
    exact mi (mem_biUnion.mpr ⟨k,Change.has.mpr ⟨notMem_empty _,u⟩,
      mem_filter.mpr ⟨mem_univ _,fun z => (eq z).symm⟩⟩)
  obtain ⟨k,l,a,b,lim⟩ := f.distance md n _ fit
  have lim' := lo k l a b
  have len := (original_size W mult).2
  rw [original,card_image_of_injective _ Subtype.val_injective] at len
  exact Nat.le_of_mul_le_mul_right (show m*r ≤ W.card*r by omega) pos

end Board
end

-- TableLeftBound
/-! If at most four image directions remain after allowing for
the unused checks, three labels suffice on the leftovers. -/
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)}
  {u v : V} {H G : Space}  {s p q t : Finset I}

variable {h : H →ₗ[F] (I → F)}

variable {D : Submodule F (I → F)} {i j : I}

variable {ξ : Level} {e : Exact a b c}

namespace Board
variable (f : Board ξ a b c H s)
include f

theorem tight_four {r δ : ℕ} (mult : Multiplicity a H s r)
    (e : Change (front a H s)) (S : Finset s)
    (pay : s.card ≤ 12 + height H + δ + e.spent ((readAt s).comp c) S)
    (ht : 3 ≤ height H)
    (off : height H = 3 → 42 + (δ+1)*r ≤ s.card + 20)
    (big : 5 ≤ finrank F H)
    (high : height H + δ ≤ 4)
    (short : S.card ≤ 20 ∨ 6 ≤ finrank F H) :
    s.card ≤ S.card + r * 3 := by
  obtain ⟨L,P,l,_,_,le,eq,p,q,k,c,_⟩ := f.remaining_data mult e S pay ht off
  have hi : l ≤ 2 := by omega
  exact c.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right
    (Nat.pow_le_pow_right (by decide : 0 < 2) hi) 1)) _)

theorem tight_general {r δ : ℕ} (mult : Multiplicity a H s r)
    (e : Change (front a H s)) (S : Finset s)
    (pay : s.card ≤ 12 + height H + δ + e.spent ((readAt s).comp c) S)
    (ht : 3 ≤ height H)
    (off : height H = 3 → 42 + (δ+1)*r ≤ s.card + 20) :
    s.card ≤ S.card + r * (2^(2*(height H + δ) - finrank F H) - 1) := by
  obtain ⟨L,P,l,_,_,le,eq,p,q,k,c,_⟩ := f.remaining_data mult e S pay ht off
  have hi : l ≤ 2*(height H + δ)-finrank F H := by omega
  exact c.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right
    (Nat.pow_le_pow_right (by decide : 0 < 2) hi) 1)) _)

end Board
end

-- TableFive26
/-! Five dimensions on twenty-six positions force more than five
opposite pivots, by either height of the rectangle. -/
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)}
  {u v : V} {H G : Space}  {s p q t : Finset I}

variable {h : H →ₗ[F] (I → F)}

variable {D : Submodule F (I → F)} {i j : I}

variable {ξ : Level} {e : Exact a b c}

namespace Board
variable (f : Board post32 a b c H s)
include f

theorem five_on26 (d : finrank F H = 5) (m : s.card = 26)
    (left : 3 ≤ finrank F (away b s)) : False := by
  obtain ⟨lb,lc⟩ := neighbour_caps f.eq f.fits
  rw [f.width] at lb
  have n := f.n
  have cap : sᶜ.card ≤ 16 := by rw [card_compl]; omega
  have use := f.data.2.1.layer _ _ (off_fit b s) (.inr (by omega))
  have bound : finrank F (away b s) = 3 := by
    simp only [post32,Level.allows] at use
    omega
  have ht := (rectangle H).trans (Nat.mul_le_mul_right _ f.width.le)
  obtain ⟨k,p,r⟩ := flipped_rate (H:=H) (by omega) f.width (by omega)
  have bill := actual_cost f.eq p f.actual
  rw [f.width] at bill
  unfold Rate at r
  have copy : Multiplicity a H s 2 := f.copies (by
    simp only [post32,Level.allows]; intros; omega)
  have start := f.begin_group (m:=4) copy (by
    simp only [post32,Level.allows]; intros; omega) (by decide)
  by_cases h : height H = 4
  · have z := (rectangle (away c s)).trans
      (Nat.mul_le_mul (show Costing.width (away c s) ≤ 0 by omega) (Eighteen.area _).2)
    have run := f.run (t:=z26) p m (by change _ + 5 = 8; omega)
      (by change _ + 16 ≤ 16; omega) (by change _ ≤ k+5+16+1; omega)
      (fun _ _ => Nat.zero_le _) (by
        intro e S t high _ out
        change decide (S.card ≤ 15 ∧ 10 ≤ t) = true at out
        obtain ⟨l,big⟩ := of_decide_eq_true out
        have := f.tight_four (δ:=0) copy e S (by omega) (by omega) (by omega)
          d.ge (by omega) (.inl (by omega))
        omega)
    exact run.refined start check_z26
  have z : finrank F (away c s) ≤ 1 := by
    by_contra! hi
    have := thin_two f.data.2.2.plane (off_fit c s) (by omega) hi
    omega
  have run := f.run (t:=y26) p m (by change _ + 5 = 8; omega)
    (by change _ + 15 ≤ 16; omega) (by change _ ≤ k+5+16+0; omega)
    (fun _ _ => Nat.zero_le _) (by
      intro e S t high _ out
      change decide (S.card ≤ 18 ∧ 11 ≤ t ∨ S.card ≤ 15 ∧ 10 ≤ t) = true at out
      rcases of_decide_eq_true out with ⟨l,big⟩|⟨l,big⟩
      · have := f.tight_four (δ:=0) copy e S (by omega) (by omega) (by omega)
          d.ge (by omega) (.inl (by omega))
        omega
      have := f.tight_four (δ:=1) copy e S (by omega) (by omega) (by omega)
        d.ge (by omega) (.inl (by omega))
      omega)
  exact run.refined start check_y26

end Board
end

-- TableNo16
/-! At sixteen, turn to the five dimensions opposite the three-space. -/
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)}
  {u v : V} {H G : Space}  {s p q t : Finset I}

variable {h : H →ₗ[F] (I → F)}

variable {D : Submodule F (I → F)} {i j : I}

variable {ξ ψ : Level} {k m : ℕ}

theorem opp26 (e : Across post32 a b c) (fit : Fits a H s) (d : finrank F H = 3)
    (m : s.card = 16) (w : width H = 2) (big : 5 ≤ finrank F (away b s)) :
    False := by
  have ht : height (away b s) ≤ 2 := by
    have := (neighbour_caps e.eq fit).1
    omega
  have q := e.data.2.1.layer _ _ (off_fit b s) (.inr ht)
  rw [card_compl] at q
  have n := e.n
  have hb : finrank F (rev (away b s)) = 5 := by
    simp only [Level.allows,post32] at q
    rw [dim_rev]
    omega
  obtain ⟨p,sub,f⟩ := e.reverse.cycle.setup (fits_flip (off_fit b s)) ht (by omega) (.inl hb.ge)
  have lo := f.data.1.layer _ _ f.fits (.inl ht)
  have inc : rev H ≤ away (a.comp transpose4) p := by
    apply in_away
    intro x hx i ni
    have h : i ∈ p := of_not_not (fun l => ni (mem_compl.mpr l))
    exact fits_flip fit _ hx i (mem_compl.mp (sub h))
  have le := card_le_card sub
  rw [card_compl] at le
  have h := Submodule.finrank_mono inc
  rw [dim_rev,d] at h
  simp only [Level.allows,post32] at lo
  exact f.five_on26 hb (by omega) h

theorem no16 : Across.Row I post32 3 17 := by
  intro a b c e H s fit w d
  by_contra! bad
  obtain ⟨p,sub,f⟩ := e.setup fit w d.ge (.inr (by omega))
  have len := card_le_card sub
  have lb := f.data.1.layer _ _ f.fits (.inl w)
  have n := f.n
  simp only [Level.allows,post32] at lb
  have m : p.card = 16 := by omega
  obtain ⟨a1,a2⟩ := neighbour_caps f.eq f.fits
  rw [f.width] at a1
  have h₀ : 2 ≤ height H := by
    by_contra! low
    have := (f.data.1.thin f.fits (.inr (by omega))).2.1 d.ge
    omega
  have hi : pᶜ.card ≤ 26 := by rw [card_compl]; omega
  have b1 := f.data.2.1.layer _ _ (off_fit b p) (.inr (by omega))
  have b2 := f.data.2.2.layer _ _ (off_fit c p) (.inl (by omega))
  simp only [Level.allows,post32] at b1 b2
  have cost := bill f.eq f.actual (unrestricted H)
  rw [d,show squareFee 3 = 12 by rfl,f.width] at cost
  have cost' := bill f.eq f.actual (cost_rev (flat (rev H)))
  rw [f.width] at cost'
  change 4*height H+_+_ ≤ p.card at cost'
  have r := (Eighteen.area H).2
  have h : height H = 3 := by omega
  have small := (f.data.2.2.thin (off_fit c p) (.inl (by omega))).2.2
  exact opp26 e f.fits d m f.width (by omega)

def post16 : Level := ⟨17,24,26,28,30,33⟩

theorem after16 (e : Across post32 a b c) : Across post16 a b c :=
  e.push no16 (by simp only [post16,post32,Level.allows]; intros; omega)
end

-- TableTotal
/-! Aggregate the three pair prices at seventeen and at eighteen or nineteen. -/
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)}
  {u v : V} {H G : Space}  {s p q : Finset I}

variable {h : H →ₗ[F] (I → F)}

variable {D : Submodule F (I → F)} {i j : I}

variable {ξ : Level} {x y z : H}
namespace Tight3
variable (t : Tight3 a b c H s)
include t

theorem pair_total (n : Fintype.card I ≤ 42) (p : Data ξ c)
    (cases' : (s.card = 17 ∧ ξ = post16 ∧ 4 ≤ charge b H s) ∨
      (18 ≤ s.card ∧ ξ.six = 29 ∧ ξ.seven = 31 ∧ ξ.eight = 33 ∧
        s.card ≤ 14 + charge b H s)) : False := by
  obtain ⟨x,y,z,nx,ny,nz,xy,xz,yz,u,v,w,len,lim,pc⟩ := t.sizes n p
  obtain ⟨bx,lx⟩ := one_price t.eq (show x.val ≠ 0 from fun h => nx (Subtype.ext h))
  obtain ⟨by',ly⟩ := one_price t.eq (show y.val ≠ 0 from fun h => ny (Subtype.ext h))
  obtain ⟨bz,lz⟩ := one_price t.eq (show z.val ≠ 0 from fun h => nz (Subtype.ext h))
  obtain ⟨d₁,t₁,e₁,c₁,k₁⟩ := pc _ _ nx ny xy u v
  obtain ⟨d₂,t₂,e₂,c₂,k₂⟩ := pc _ _ nx nz xz u w
  obtain ⟨d₃,t₃,e₃,c₃,k₃⟩ := pc _ _ ny nz yz v w
  rcases cases' with ⟨a,rfl,b⟩|⟨a,b,c,d,p⟩
  · have low (i j : ℕ) (u : post16.allows i j) (m : 7 ≤ i) :
        3*i+9 ≤ j := by simp only [Level.allows,post16] at u; omega
    have h₁ := low _ _ c₁ (by omega)
    have h₂ := low _ _ c₂ (by omega)
    have h₃ := low _ _ c₃ (by omega)
    omega
  have low (i j : ℕ) (u : ξ.allows i j) (m : 6 ≤ i) : 2*i+17 ≤ j := by
    simp only [Level.allows] at u
    omega
  have h₁ := low _ _ c₁ (by omega)
  have h₂ := low _ _ c₂ (by omega)
  have h₃ := low _ _ c₃ (by omega)
  omega

end Tight3
end

-- TableMiddle
/-! The opposite dimensions leave exactly twelve terms. -/
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)}
  {u v : V} {H G : Space}  {s p q t : Finset I}

variable {h : H →ₗ[F] (I → F)}

variable {D : Submodule F (I → F)} {i j : I}

variable {ξ : Level} {e : Exact a b c}

namespace Board
variable (f : Board ξ a b c H s)
include f

theorem middle_three (d : finrank F H = 3) (ind : IndependentPairs b c)
    (sel : (s.card = 17 ∧ ξ = post16) ∨
      (18 ≤ s.card ∧ s.card ≤ 19 ∧ ξ.four = 24 ∧ ξ.five = 26 ∧
        ξ.six = 29 ∧ ξ.seven = 31 ∧ ξ.eight = 33)) : False := by
  obtain ⟨lb,lc⟩ := neighbour_caps f.eq f.fits
  rw [f.width] at lb
  have n := f.n
  have small : s.card < 21 := by omega
  have hh : 2 ≤ height H := by
    by_contra! low
    have := (f.data.1.thin f.fits (.inr (by omega))).2.1 d.ge
    omega
  have hi := (Eighteen.area H).2
  have o : s.card + sᶜ.card ≤ 42 := by
    have := card_le_univ s
    rw [card_compl]; omega
  have cap {g : M →ₗ[F] (I → F)} (r : Data ξ g)
      (w : Costing.width (away g s) ≤ 2 ∨ height (away g s) ≤ 2) :
      finrank F (away g s) ≤ 4 ∧ (s.card = 19 → finrank F (away g s) ≤ 3) := by
    have p := r.layer _ _ (off_fit g s) w
    rcases sel with ⟨a,rfl⟩|a <;> simp only [Level.allows,post16] at p <;> omega
  have b' := cap f.data.2.1 (.inr (by omega))
  have c' := cap f.data.2.2 (.inl (by omega))
  have cost := bill f.eq f.actual (unrestricted H)
  rw [d,show squareFee 3 = 12 by rfl,f.width] at cost
  have cost' := bill f.eq f.actual (cost_rev (flat (rev H)))
  rw [f.width] at cost'
  change 4 * height H + _ + _ ≤ _ at cost'
  have h : height H = 3 := by omega
  have high := f.data.2.2.thin (off_fit c s) (.inl (by omega))
  have split : Tight3 a b c H s :=
    ⟨f.eq,ind,f.actual,f.width,h,d,free f.data.1.plane f.fits small,
      by unfold leftOver; omega⟩
  apply split.pair_total n f.data.2.2
  have price := exact_charge f.eq f.fits
  rw [f.width] at price
  rcases sel with ⟨a,e⟩ | ⟨a,b,_,_,g,z,l⟩
  · exact .inl ⟨a,e,by omega⟩
  exact .inr ⟨a,g,z,l,by omega⟩

end Board

def post17 : Level := ⟨18,24,26,28,30,33⟩
def post30 : Level := ⟨18,24,26,29,31,33⟩
def post19 : Level := ⟨20,24,26,29,31,33⟩

theorem no17 : Across.Row I post16 3 18 := by
  intro a b c e H s fit w d
  by_contra! small
  obtain ⟨p,sub,f⟩ := e.setup fit w d.ge (.inr (by omega))
  have lo := (e.data.1.layer _ _ f.fits (.inl w)).2.2.2.1 d.ge
  change 17 ≤ p.card at lo
  have := card_le_card sub
  exact f.middle_three d e.bc (.inl ⟨by omega,rfl⟩)

theorem no19 : Across.Row I post30 3 20 := by
  intro a b c e H s fit w d
  by_contra! small
  obtain ⟨p,sub,f⟩ := e.setup fit w d.ge (.inr (by omega))
  have lo := (e.data.1.layer _ _ f.fits (.inl w)).2.2.2.1 d.ge
  have := card_le_card sub
  exact f.middle_three d e.bc (.inr ⟨lo,by omega,rfl,rfl,rfl,rfl,rfl⟩)
end

-- TableNo28
/-! The six-space and seven-space extremal lengths both require
full height, with six opposite messages and zero slack. -/
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)}
  {u v : V} {H G : Space}  {s p q t : Finset I}

variable {h : H →ₗ[F] (I → F)}

variable {D : Submodule F (I → F)} {i j : I}

variable {ξ ψ : Level} {k m : ℕ}

def post28 : Level := ⟨18,24,26,29,30,33⟩

namespace Board
variable (f : Board ξ a b c H s)
include f

theorem second_gap
    (sel : ξ = post17 ∧ finrank F H = 6 ∧ s.card = 28 ∨
      ξ = post28 ∧ finrank F H = 7 ∧ s.card = 30) :
    height H = 4 ∧ finrank F (away b s) = 2 ∧ finrank F (away c s) = 0 ∧
      Cost H (s.card-6) := by
  obtain ⟨lb,lc⟩ := neighbour_caps f.eq f.fits
  rw [f.width] at lb
  have ht := (rectangle H).trans (Nat.mul_le_mul_right _ f.width.le)
  obtain ⟨k,p,r⟩ := flipped_rate (H:=H) (by omega) f.width (by omega)
  have pay := actual_cost f.eq p f.actual
  rw [f.width] at pay
  have n := f.n
  have size : sᶜ.card ≤ 14 := by rw [card_compl]; omega
  have m : finrank F (away b s) ≤ 2 := by
    have bound := f.data.2.1.layer _ _ (off_fit b s) (.inr (by omega))
    rcases sel with ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> simp only [Level.allows,post17,post28] at bound <;> omega
  have z : finrank F (away c s) ≤ 1 := by
    by_contra! hi
    have := thin_two f.data.2.2.plane (off_fit c s) (by omega) hi
    omega
  unfold Rate at r
  have h : height H = 4 := by omega
  have mag := (rectangle (away c s)).trans
    (Nat.mul_le_mul (show Costing.width (away c s) ≤ 0 by omega) (Eighteen.area _).2)
  exact ⟨h,by omega,by omega,weak p (by omega)⟩

end Board

theorem no28 : Across.Row I post17 6 29 := by
  intro a b c e H s fit w d
  by_contra! small
  obtain ⟨p,sub,f⟩ := e.setup fit w (by omega) (.inl (by omega))
  have len := card_le_card sub
  have m : p.card = 28 := by
    have l := e.data.1.layer _ _ f.fits (.inl w)
    simp only [Level.allows,post17] at l
    omega
  obtain ⟨ht,lb,lc,cost⟩ := f.second_gap (.inl ⟨rfl,d,m⟩)
  have copy : Board.Multiplicity a H p 2 := f.copies (by
    simp only [post17,Level.allows]; intros; omega)
  have start := f.begin_group (m:=2) copy (by
    simp only [post17,Level.allows]; intros; omega) (by decide)
  have run := f.run (t:=z28) cost m (by rw [lb]; rfl) (by rw [lc]; decide)
    (by rw [m,ht,lc]; decide) (fun _ _ => Nat.zero_le _) (by
      intro e S t high _ out
      change decide (S.card ≤ 18 ∧ 12 ≤ t) = true at out
      obtain ⟨l,big⟩ := of_decide_eq_true out
      have := f.tight_four (δ:=0) copy e S (by omega) (by omega) (by omega)
        (by omega) (by omega) (.inl (by omega))
      omega)
  exact run.refined start check_z28
end

-- TableSecond
/-! Finish the three-dimensional row with the second flag checks. -/
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)}
  {u v : V} {H G : Space}  {s p q t : Finset I}

variable {h : H →ₗ[F] (I → F)}

variable {D : Submodule F (I → F)} {i j : I}

variable {ξ ψ : Level} {k m : ℕ}

theorem no30 : Across.Row I post28 7 31 := by
  intro a b c e H s fit w d
  by_contra! small
  obtain ⟨p,sub,f⟩ := e.setup fit w (by omega) (.inl (by omega))
  have len := card_le_card sub
  have m : p.card = 30 := by
    have l := e.data.1.layer _ _ f.fits (.inl w)
    simp only [Level.allows,post28] at l
    omega
  obtain ⟨ht,lb,lc,cost⟩ := f.second_gap (.inr ⟨rfl,d,m⟩)
  have copy : Board.Multiplicity a H p 1 := f.copies (by
    simp only [post28,Level.allows]; intros; omega)
  have start := f.begin_group (m:=6) copy (by
    simp only [post28,Level.allows]; intros; omega) (by decide)
  have run := f.run (t:=z30) cost m (by rw [lb]; rfl) (by rw [lc]; decide)
    (by rw [m,ht,lc]; decide) (by
      intro T k
      obtain ⟨v,eq,u⟩ := f.labels T
      simp only [Level.allows,post28] at u
      change (if 13 ≤ T.card then 5 else if 7 ≤ T.card then 4 else 0) ≤ _
      split_ifs <;> omega) (by
      intro e S t high _ out
      change decide (S.card ≤ 26 ∧ 14 ≤ t ∨ S.card ≤ 20 ∧ 13 ≤ t) = true at out
      rcases of_decide_eq_true out with ⟨l,big⟩|⟨l,big⟩
      · have bound := f.tight_general (δ:=0) copy e S (by omega) (by omega) (by omega)
        rw [ht,d,m] at bound
        norm_num at bound
        omega
      have bound := f.tight_general (δ:=1) copy e S (by omega) (by omega) (by omega)
      rw [ht,d,m] at bound
      norm_num at bound
      omega)
  exact run.refined start check_z30

theorem second_table (e : Across post32 a b c) : Across post19 a b c := by
  have a₁ := after16 e
  have a₂ : Across post17 a b c := a₁.push no17
    (by simp only [post16,post17,Level.allows]; intros; omega)
  have a₃ : Across post28 a b c := a₂.push no28
    (by simp only [post17,post28,Level.allows]; intros; omega)
  have a₄ : Across post30 a b c := a₃.push no30
    (by simp only [post28,post30,Level.allows]; intros; omega)
  exact a₄.push no19 (by simp only [post30,post19,Level.allows]; intros; omega)
end

-- TablePost24
/-! The fourth entry is now twenty-five by the repeated-direction
estimate. Only the rows for dimensions five and six remain. -/
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)}
  {u v : V} {H G : Space}  {s p q t : Finset I}

variable {h : H →ₗ[F] (I → F)}

variable {D : Submodule F (I → F)} {i j : I}

variable {ξ ψ : Level} {k m : ℕ}

def post24 : Level := ⟨20,25,26,29,31,33⟩

theorem no24 : Across.Row I post19 4 25 := by
  intro a b c e H s fit w d
  exact (floor e.eq e.n e.data.1 e.data.2.1 e.data.2.2 fit (.inl w) d.ge).2 (by decide)

theorem table24 (e : Exact a b c) (n : Fintype.card I ≤ 42)
    (ab : IndependentPairs a b) (bc : IndependentPairs b c) (ca : IndependentPairs c a)
    (pa : Start18 a) (pb : Start18 b) (pc : Start18 c) :
    Across post24 a b c :=
  (second_table (first_table e n ab bc ca pa pb pc)).push no24
    (by simp only [Level.allows,post24,post19]; intros; omega)
end

end Audit43.Binary.Eight.Early.TableProof
end

noncomputable section
namespace Audit43.Binary.Eight.Early.FullFive
open Module Expansion Costing Twenty Nineteen Eighteen TwentyOne TwentyTwo TwentyThree Square Fixed
open scoped Classical
open Geo RowEnd Rect Finset WideGrowth ShortPlane Advance Weak Boundary ShortFour

-- FullFiveAll
/-! Each set of twenty-two positions retains all six projected messages. -/
section
variable {I : Type} [Fintype I] {H : Space} {a b c : M →ₗ[F] (I → F)}
    {u : V} {P : Submodule F V} {T S J : Finset I}

theorem sees_six (e : Exact a b c) (n : Fintype.card I ≤ 42) (act : ∀ i, ∃ x, c x i ≠ 0)
    (hu : u ≠ 0) (f : FullCase a b c u P T)
    (st : S ⊆ T) (lo : 22 ≤ S.card) :
    intoP P ⊓ away b S = ((ruling u).domRestrict P).range := by
  have z := zero_messages_of e hu f.kept f.height_eq.ge
  rw [part,compl_compl] at z
  rw [← z]
  refine le_antisymm ?_ (inf_le_inf le_rfl (off_le b st))
  intro x m
  refine ⟨m.1,away_iff.mpr ?_⟩
  intro i mi
  by_contra nz
  let J := T.filter fun j => b x j ≠ 0
  have j : Joint b P Tᶜ J := Joint.single m.1 (by simp [J])
  have bd := remaining21 e n act hu f j ⟨i,mem_filter.mpr ⟨mi,nz⟩⟩
  have sub : S ⊆ (Tᶜ ∪ J)ᶜ := by
    intro k h
    refine mem_compl.mpr (fun v => ?_)
    rcases mem_union.mp v with l|r
    · exact mem_compl.mp l (st h)
    exact (mem_filter.mp r).2 (away_iff.mp m.2 k h)
  have := card_le_card sub
  omega

theorem two_off (e : Exact a b c) (n : Fintype.card I ≤ 42) (act : ∀ i, ∃ x, c x i ≠ 0)
    (hu : u ≠ 0) (f : FullCase a b c u P T)
    (st : S ⊆ T) (lo : 22 ≤ S.card) (w : 2 ≤ width (part a S)) :
    finrank F (away b S) = 2 := by
  have eq := sees_six e n act hu f st lo
  have i := into_original e f.plane f.estimates (T:=S) (by rwa [compl_compl]) w
  rw [inf_eq_right.mpr i] at eq
  rw [eq,LinearMap.finrank_range_of_inj (ruling_inj hu P),f.plane]
end

-- FullFiveLength
/-! Five-dimensional shortenings in a full neighbour have length at least twenty-six. Both possible heights leave zero slack at equality. -/
section
variable {I : Type} [Fintype I] {H : Space} {a b c : M →ₗ[F] (I → F)}
    {u : V} {P : Submodule F V} {T S J : Finset I}

theorem five_eq (e : Exact a b c) (n : Fintype.card I ≤ 42) (act : ∀ i, ∃ x, c x i ≠ 0)
    (hu : u ≠ 0) (f : FullCase a b c u P T)
    (st : S ⊆ T) (d : 5 ≤ finrank F H) (s : IsSupport (a.domRestrict H) S)
    (sm : S.card ≤ 26) :
    S.card = 26 ∧ width H = 2 ∧ finrank F H = 5 ∧ finrank F (away b S) = 2 ∧
      ((height H = 4 ∧ finrank F (away c S) = 0 ∧ Cost H 20) ∨
      (height H = 3 ∧ finrank F (away c S) = 2 ∧ Cost H 18)) := by
  have fit : Fits a H S := fun x hx => on_actual s ⟨x,hx⟩
  have cap : width (part a S) ≤ 2 := by
    have := f.plane
    have := f.estimates.small_width
    exact (width_mono (part_le a st)).trans (show width (away a Tᶜ) ≤ 2 by omega)
  have w' := width_mono (show H ≤ part a S from in_short fit)
  have w : width H ≤ 2 := w'.trans cap
  have pa := (block_table e n).1
  have lo := (pa _ _ fit (.inl w)).fifth d
  have six := (pa _ _ fit (.inl w)).sixth
  have ht := (rectangle H).trans (Nat.mul_le_mul_left _ (Eighteen.area _).2)
  have hd := (rectangle H).trans (Nat.mul_le_mul_right _ w)
  have wc := (neighbour_caps e fit).2
  have two := two_off e n act hu f st (by omega) (by omega)
  obtain ⟨k,price,r⟩ := flipped_rate (H:=H) (by omega) (by omega) (by omega)
  have pay := actual_cost e price s
  have kv := r.2.2.2.2.2.2.2.1 d
  have k4 := r.2.2.2.2.2.2.2.2.1 d
  have four := ((WideGrowth.rules e.cycle n).thin (off_fit c S) (.inl (by omega))).2.2
  rw [card_compl] at four
  have ct := card_le_univ S
  have three : 3 ≤ finrank F (away c S) → 18 ≤ Sᶜ.card := by
    intro high
    obtain ⟨L,l,dl⟩ := take_dim (away c S) high
    obtain ⟨v,hv,Q,dq,m⟩ := row_rep L ((width_mono l).trans (by omega)) (by omega)
    exact (triples18 e.cycle n v hv).1 Q (dq.trans dl) Sᶜ (fun x => off_fit c S _ (l (m x)))
  rw [card_compl] at three
  have := (rectangle (away c S)).trans (Nat.mul_le_mul_left _ (Eighteen.area _).2)
  have := (Eighteen.area H).2
  refine ⟨by omega,by omega,by omega,two,?_⟩
  by_cases high : 4 ≤ height H
  · exact .inl ⟨by omega,by omega,weak price (k4 high)⟩
  exact .inr ⟨by omega,by omega,weak price kv⟩
end

end Audit43.Binary.Eight.Early.FullFive
end

noncomputable section
namespace Audit43.Binary.Eight.Early.FullFive
open Module Expansion Costing Twenty Nineteen Eighteen TwentyOne TwentyTwo TwentyThree Square Geo Finset
open Fixed TableProof TableProof.Board Weak Boundary ShortFour ShortPlane WideGrowth
open scoped Classical

-- FullFiveTest
/-! The flag test restricted to the full neighbour uses only the equality of widths. -/
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)}
  {u v : V} {H G : Space}  {s p q t : Finset I}

variable {h : H →ₗ[F] (I → F)}

variable {D : Submodule F (I → F)} {i j : I}

structure Local (a b c : M →ₗ[F] (I → F)) (H : Space) (s : Finset I) : Prop where
  eq : Exact a b c
  n : Fintype.card I ≤ 42
  width : Costing.width H = 2
  actual : IsSupport (a.domRestrict H) s

namespace Local
variable (f : Local a b c H s)
include f

theorem fits : Fits a H s := fun _ m => on_actual f.actual ⟨_,m⟩

theorem dim : finrank F (echoes b H s) + finrank F (away b s) = 8 := by
  have h := exact_charge f.eq f.fits
  rw [f.width] at h
  change finrank F (away b s) + finrank F (echoes b H s) + _ = 16 at h
  omega

omit [Fintype I] f in
theorem rank : finrank F ((readAt s).comp c).range + finrank F (away c s) = 16 :=
  ((readAt s).comp c).finrank_range_add_finrank_ker.trans Weak.matrix_dim

theorem form : Formula H (front a H s) ((readAt s).comp b) ((readAt s).comp c) :=
  restricted_identity f.eq.cycle H s f.actual

theorem act : Active (front a H s) := fun i => (f.actual i).mp i.property

theorem ort (x : H) (p : echoes b H s) (y : M) :
    tri (front a H s x) p.val ((readAt s).comp c y) = 0 := by
  obtain ⟨_,z,rfl⟩ := p
  exact (f.form x (pack H z) y).symm.trans (vanish H x z y)

theorem run {t : Test} {k : ℕ} (cost : Cost H k) (sz : s.card = t.positions)
    (num : finrank F (away b s) + t.relations = 8)
    (cnt : finrank F (away c s) + t.forms ≤ 16)
    (sl : s.card + finrank F (away c s) + 4*height H ≤ k + t.relations + 16 + t.slack)
    (high : ∀ (S : Finset s) (j : ℕ), t.more j S.card ≤ Change.readRank (front a H s) S)
    (done : ∀ (e : Change (front a H s)) (S : Finset s) (r : ℕ),
      r ≤ e.spent ((readAt s).comp c) S →
      finrank F (e.inside (echoes b H s) S) = t.relations → t.exit S.card r ≠ true) :
    Run t (front a H s) ((readAt s).comp c) (echoes b H s) := by
  have d := f.dim
  have l := rank (s:=s) (c:=c)
  refine ⟨f.act,f.ort,(Fintype.card_coe _).trans sz,by omega,by omega,?_,high,done⟩
  intro E S
  let u := transpose4.comp (pack (rev H))
  have miss (z : H) (x y) : trABC x (u y) z.val = 0 := by
    rw [trace_reverse,trace_cycle]
    exact vanish (rev H) ((turn H).symm z) y (transpose4 x)
  have h := E.reprice f.width f.form cost f.act f.ort u miss S
  rw [Fintype.card_coe] at h
  have eq := exact_charge_right f.eq f.fits
  change finrank F (away c s) + finrank F (((readAt s).comp c).comp u).range +
    4*height H = 16 at eq
  omega

end Local
end

-- FullFiveCopies
/-! A single label has at most three copies. Deleting them retains every message. -/
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)}
  {u v : V} {H G : Space}  {s p q t : Finset I}

variable {h : H →ₗ[F] (I → F)}

variable {D : Submodule F (I → F)} {i j : I}

variable {T : Finset I} {P : Submodule F V}
namespace Local
variable (f : Local a b c H s)
include f

theorem tail_fit (W : Finset s) :
    Fits a (Change.tail (front a H s) W) (s \ original a H s W) := by
  intro x m i ni
  by_cases h : i ∈ s
  · have p : i ∈ original a H s W := of_not_not fun u => ni (mem_sdiff.mpr ⟨h,u⟩)
    obtain ⟨j,q,rfl⟩ := mem_image.mp p
    obtain ⟨k,mk,eq⟩ := mem_biUnion.mp q
    obtain ⟨z,rfl,zero⟩ := Change.tail_iff.mp m
    have same : Same (front a H s) k j := (mem_filter.mp eq).2
    exact (same z).symm.trans (zero _ mk)
  exact f.fits _ (Change.tail_le _ _ m) _ h

theorem few_copies (act : ∀ i, ∃ x, c x i ≠ 0)
    (hu : u ≠ 0) (g : FullCase a b c u P T) (st : s ⊆ T) (len : s.card = 26)
    (d : finrank F H = 5) : Multiplicity a H s 3 := by
  intro i
  let h := front a H s
  let W : Finset s := {i}
  let Q := original a H s W
  have l := f.tail_fit W
  have dim := Change.tail_size h W
  have bd : Change.readRank h W ≤ 1 := by
    apply ((readAt W).comp h).range.finrank_le.trans
    rw [finrank_pi,Fintype.card_coe]
    simp [W]
  have x := Submodule.finrank_mono (in_short l)
  change finrank F (Change.tail h W) ≤ finrank F (part a (s \ Q)) at x
  have z := four23 f.eq f.n act hu g (sdiff_subset.trans st : s \ Q ⊆ T) (by omega)
  have sub : Q ⊆ s := by
    intro j m
    obtain ⟨k,_,rfl⟩ := mem_image.mp m
    exact k.property
  have size : Q.card = (group h i).card := by
    unfold Q original
    rw [card_image_of_injective _ Subtype.val_injective]
    simp [clusters,W,h]
  rw [card_sdiff_of_subset sub] at z
  change (group h i).card ≤ 3
  omega

end Local
end

-- FullFiveStart
/-! Two positions suffice to initiate the refined flag estimate. The final rank must be twelve. -/
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)}
  {u v : V} {H G : Space}  {s p q t : Finset I}

variable {h : H →ₗ[F] (I → F)}

variable {D : Submodule F (I → F)} {i j : I}

variable {T : Finset I} {P : Submodule F V}
namespace Local
variable (f : Local a b c H s)
include f

theorem begin_two (act : ∀ i, ∃ x, c x i ≠ 0)
    (hu : u ≠ 0) (g : FullCase a b c u P T) (st : s ⊆ T) (len : s.card = 26)
    (mult : Multiplicity a H s 3) :
    Change.LowerStep (Change.start (front a H s)) (echoes b H s) ∅ 2 := by
  intro e _ d md nz
  let W := Change.hit ∅ (e.f d)
  by_contra! bad
  have sz : (original a H s W).card ≤ 3 := by
    have l := (original_size W mult).2
    change W.card < 2 at bad
    omega
  have v : onSet (clusters a H s W) d := by
    intro i mi
    by_contra live
    obtain ⟨k,eq,u⟩ := e.left d i live
    exact mi (mem_biUnion.mpr ⟨k,Change.has.mpr ⟨notMem_empty _,u⟩,
      mem_filter.mpr ⟨mem_univ _,fun z => (eq z).symm⟩⟩)
  let U := s \ original a H s W
  have size : 22 ≤ U.card := by
    have := le_card_sdiff (original a H s W) s
    unfold U
    omega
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
  apply nz
  change onSet ∅ (e.f ((readAt s).comp b (pack H x)))
  rw [null,map_zero]
  exact fun _ _ => rfl

omit f

def high26 : Test := ⟨26,6,16,0,fun _ _ => 0, fun _ _ => false⟩
def low26 : Test := ⟨26,6,14,0,fun _ _ => 0, fun q r => decide (q ≤ 19 ∧ 12 ≤ r)⟩

set_option maxHeartbeats 1200000 in
theorem check_high : high26.run 6 0 0 0 0 2 0 = true := by decide +kernel

set_option maxHeartbeats 1200000 in
theorem check_low : low26.run 6 0 0 0 0 2 0 = true := by decide +kernel

end Local
end

-- FullFiveDrop
/-! Three dimensions on the opposite side force height loss on deletion of any unused label. -/
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)}
  {u v : V} {H G : Space}  {s p q t : Finset I}

variable {h : H →ₗ[F] (I → F)}

variable {D : Submodule F (I → F)} {i j : I}

variable {T : Finset I} {P : Submodule F V}
namespace Local
variable (f : Local a b c H s)
include f

theorem drop_single (mult : Multiplicity a H s 3)
    (capw : Costing.width (part a s) ≤ 2) (len : s.card = 26) (ht : height H = 3)
    (e : Change (front a H s)) (S : Finset s)
    (pay : 12 ≤ e.spent ((readAt s).comp c) S)
    (W : Finset s) (sub : W ⊆ Sᶜ) (num : W.card = 0+1) :
    height (Change.tail (front a H s) W) < height H := by
  let B := e.back ((readAt s).comp c)
  let L := away B Wᶜ
  have fit : Fits c L (sᶜ ∪ original a H s W) := fit_back e W
  have h := behind f.eq (f.tail_fit W) fit (by
    intro i mi ni
    obtain ⟨inside,out⟩ := mem_sdiff.mp mi
    exact (mem_union.mp ni).elim (fun u => mem_compl.mp u inside) out)
  have d : finrank F (away B S) + S.card = 16 + e.spent ((readAt s).comp c) S := away_rank e S
  have dis : S ⊆ Wᶜ := fun i m => mem_compl.mpr fun z => mem_compl.mp (sub z) m
  have le := grow_off B dis
  have size := card_le_univ W
  rw [Fintype.card_coe] at size
  rw [card_compl,Fintype.card_coe] at le

  have high : 3 ≤ finrank F L := by unfold L; omega
  by_contra! miss
  have lb := twenty_five f.eq.cycle f.n fit (by omega) high
  have ct := (original_size W mult).2
  have cap := card_union_le sᶜ (original a H s W)
  rw [card_compl] at cap
  have := f.n
  have := card_le_univ s
  have inc : away a (sᶜ ∪ original a H s W) ≤ part a s := off_le _ subset_union_left
  have m := Submodule.finrank_mono inc
  have z := ((block_table f.eq f.n).1 _ _ (inside_fit a s) (.inl capw)).sixth
  change 6 ≤ finrank F (part a s) → 27 ≤ s.card at z
  omega

end Local
end

-- FullFiveNineteen
/-! If twelve relations have been used on at most nineteen positions then four dimensions remain on them. -/
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)}
  {u v : V} {H G : Space}  {s p q t : Finset I}

variable {h : H →ₗ[F] (I → F)}

variable {D : Submodule F (I → F)} {i j : I}

variable {T : Finset I} {P : Submodule F V}
namespace Local
variable (f : Local a b c H s)
include f

theorem not_nineteen (act : ∀ i, ∃ x, c x i ≠ 0)
    (hu : u ≠ 0) (g : FullCase a b c u P T) (st : s ⊆ T) (len : s.card = 26)
    (mult : Multiplicity a H s 3) (d : finrank F H = 5)
    (ht : height H = 3) (e : Change (front a H s)) (S : Finset s)
    (sm : S.card ≤ 19) (pay : 12 ≤ e.spent ((readAt s).comp c) S) : False := by
  have w : Costing.width (part a s) ≤ 2 := by
    have := g.plane
    have := g.estimates.small_width
    exact (width_mono (part_le a st)).trans (show Costing.width (away a Tᶜ) ≤ 2 by omega)
  let h := front a H s
  let L := Change.tail h Sᶜ
  let U := s \ original a H s Sᶜ
  have l := Change.compressed h Sᶜ 0 (f.drop_single mult w len ht e S pay)
  have x := Change.tail_size h Sᶜ
  have wl := (width_mono (Change.tail_le h Sᶜ)).trans f.width.le
  have z := (rectangle L).trans (Nat.mul_le_mul_right _ wl)
  change Change.readRank h Sᶜ + height L ≤ height H + 0 at l
  change Change.readRank h Sᶜ + finrank F L = finrank F H at x
  have bound : 4 ≤ finrank F L := by omega
  have i : L ≤ part a U := in_short (f.tail_fit _)
  have size := four23 f.eq f.n act hu g (show U ⊆ T from sdiff_subset.trans st)
    (bound.trans (Submodule.finrank_mono i))
  have sub : original a H s Sᶜ ⊆ s := by
    intro j m
    obtain ⟨k,_,rfl⟩ := mem_image.mp m
    exact k.property
  have large := (original_size Sᶜ mult).1
  rw [card_compl,Fintype.card_coe] at large
  unfold U at size
  rw [card_sdiff_of_subset sub] at size
  omega

end Local
end

-- FullFiveDone
/-! Five dimensions require twenty-seven positions in the full neighbour. -/
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)}
  {u v : V} {H G : Space}  {s p q t : Finset I}

variable {h : H →ₗ[F] (I → F)}

variable {D : Submodule F (I → F)} {i j : I}

variable {T : Finset I} {P : Submodule F V}

theorem five27 (e : Exact a b c) (n : Fintype.card I ≤ 42) (act : ∀ i, ∃ x, c x i ≠ 0)
    (hu : u ≠ 0) (g : FullCase a b c u P T) (st : s ⊆ T) (d : 5 ≤ finrank F H)
    (fit : Fits a H s) : 27 ≤ s.card := by
  by_contra! bad
  obtain ⟨U,t,us⟩ := trim fit
  have ut := us.trans st
  obtain ⟨len,w,dh,l,h⟩ := five_eq e n act hu g ut d t ((card_le_card us).trans (by omega))
  let f : Local a b c H U := ⟨e,n,w,t⟩
  have mult := f.few_copies act hu g ut len dh
  have first := f.begin_two act hu g ut len mult
  rcases h with ⟨ht,r,p⟩|⟨ht,r,p⟩
  · have run := f.run (t:=Local.high26) p len (by change _ + 6 = 8; omega)
      (by change _ + 16 ≤ 16; omega) (by change _ ≤ 20+6+16+0; omega)
      (fun _ _ => Nat.zero_le _) (fun _ _ _ _ _ v => Bool.false_ne_true v)
    exact run.refined first Local.check_high
  have run := f.run (t:=Local.low26) p len (by change _ + 6 = 8; omega)
    (by change _ + 14 ≤ 16; omega) (by change _ ≤ 18+6+16+0; omega)
    (fun _ _ => Nat.zero_le _) (by
      intro E S k m _ out
      change decide (S.card ≤ 19 ∧ 12 ≤ k) = true at out
      obtain ⟨small,big⟩ := of_decide_eq_true out
      exact f.not_nineteen act hu g ut len mult dh ht E S small (big.trans m))
  exact run.refined first Local.check_low
end

end Audit43.Binary.Eight.Early.FullFive
end

noncomputable section
namespace Audit43.Binary.Eight.Early.TableProof
open Module Expansion Costing Twenty Nineteen Eighteen TwentyOne TwentyTwo TwentyThree Square Geo Finset
open Fixed
open scoped Classical

-- TableOneDrop
/-! A repeated loss of image from a single ordinary position
forces every pair through it to lose exactly one direction. -/
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)}
  {u v : V} {H G : Space}  {s p q t : Finset I}

variable {h : H →ₗ[F] (I → F)}

variable {D : Submodule F (I → F)} {i j : I}

namespace Change

variable {e f g : Change h} {d v : I → F} {m : ℕ}

variable {r W : Finset I}

omit [Fintype I] in
theorem drop_from (rs : r ⊆ s) (sub : s ⊆ W)
    (saturated : ∀ i ∈ W, i ∉ r → height (tail h (insert i r)) < height (tail h r)) :
    finrank F (tail h s) + height (tail h W) ≤
      finrank F (tail h W) + height (tail h s) := by
  suffices aux : ∀ t, t ⊆ W → finrank F (tail h s) + height (tail h (s ∪ t)) ≤
      finrank F (tail h (s ∪ t)) + height (tail h s) by
    have y := aux W (Subset.refl _)
    rw [union_eq_right.mpr sub] at y
    exact y
  intro t
  induction t using Finset.induction_on with
  | empty => intro; rw [union_empty]
  | @insert i t hi ih =>
    intro m
    obtain ⟨mi,mt⟩ := insert_subset_iff.mp m
    have k := ih mt
    rw [union_insert]
    by_cases h' : i ∈ s
    · rw [insert_eq_of_mem (mem_union_left t h')]
      exact k
    by_cases eq : tail h (insert i (s ∪ t)) = tail h (s ∪ t)
    · rwa [eq]
    have := tail_spread (rs.trans subset_union_left) (saturated _ mi (fun n => h' (rs n))) eq
    have := tail_insert h i (s ∪ t)
    omega

end Change

variable {ξ : Level} {e : Exact a b c}

namespace Board
variable (f : Board ξ a b c H s)
include f

theorem low_height {W : Finset s} (dim : finrank F H = 5) (n : s.card = 27)
    (mult : Multiplicity a H s 2)
    (low : Change.readRank (front a H s) W + height (Change.tail (front a H s) W) ≤ 4) :
    W.card ≤ 6 := by
  let L := Change.tail (front a H s) W
  have w : Costing.width L ≤ 2 := (width_mono (Change.tail_le _ _)).trans f.width.le
  have lim : finrank F L ≤ 2 * height L := (rectangle L).trans (Nat.mul_le_mul_right _ w)
  have k : Change.readRank (front a H s) W + finrank F L = 5 :=
    (Change.tail_size _ _).trans dim
  by_contra! hi
  have m := f.labels_count W mult
  have l : 3 ≤ Change.readRank (front a H s) W := by
    by_contra! small
    have := Nat.pow_le_pow_right (by decide : 0 < 2) (show Change.readRank (front a H s) W ≤ 2 by omega)
    omega
  change Change.readRank (front a H s) W + height L ≤ 4 at low
  have bound := thin_two f.data.1.flip.plane (fits_flip (f.tail_fit W))
    (show height L ≤ 1 by omega) (by rw [dim_rev]; change 2 ≤ finrank F L; omega)
  have sub : original a H s W ⊆ s := by
    intro i m
    obtain ⟨j,_,rfl⟩ := mem_image.mp m
    exact j.property
  rw [card_sdiff_of_subset sub] at bound
  have := (original_size W mult).1
  omega

omit f [Fintype I] in
theorem pair_good {W : Finset I}
    (large : 5 ≤ Change.readRank h W + height (Change.tail h W))
    (drop : ∀ T ⊆ W, T.card = 2 → height (Change.tail h T) < 4)
    {i j : I} (mi : i ∈ W) (mj : j ∈ W)
    (full : height (Change.tail h {i}) = 4) :
    3 ≤ height (Change.tail h {i,j}) := by
  have shrink (k : I) (mk : k ∈ W) (nk : k ∉ ({i} : Finset I)) :
      height (Change.tail h (insert k {i})) < height (Change.tail h {i}) := by
    rw [show height (Change.tail h {i}) = 4 from full]
    exact drop _ (insert_subset_iff.mpr ⟨mk,singleton_subset_iff.mpr mi⟩) (by
      rw [card_insert_of_notMem nk,card_singleton])
  have sub : ({i,j} : Finset I) ⊆ W := insert_subset_iff.mpr ⟨mi,singleton_subset_iff.mpr mj⟩
  have z := Change.drop_from (h:=h) (show ({i} : Finset I) ⊆ {i,j} from singleton_subset_iff.mpr (mem_insert_self _ _)) sub shrink
  have a1 := Change.tail_size h W
  have a2 := Change.tail_size h {i,j}
  have a3 : Change.readRank h {i,j} ≤ 2 := by
    have k := ((readAt ({i,j} : Finset I)).comp h).range.finrank_le
    rw [finrank_pi,Fintype.card_coe] at k
    exact k.trans (by have a := card_insert_le i ({j} : Finset I); rw [card_singleton] at a; exact a)
  by_contra! small
  change height (Change.tail h {i,j}) < 3 at small

  omega
end Board
end

-- TableEdges
/-! On ordinary columns one slack check gives unique lifts
of the even-weight code, with rank-one differences. -/
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)}
  {u v : V} {H G : Space}  {s p q t : Finset I}

variable {h : H →ₗ[F] (I → F)}

variable {D : Submodule F (I → F)} {i j : I}

theorem nonzero_line {x : M} (m : x ∈ H) (nx : x ≠ 0) : 1 ≤ Costing.width H :=
  (InvPair.nz_rank nx).trans (width_mono (show lineOf x ≤ H from Submodule.span_le.mpr (Set.singleton_subset_iff.mpr m)))

def edge (i j : I) : I → F := fun k => (if k = i then 1 else 0) + (if k = j then 1 else 0)

theorem edge_inside {x : M} (m : c x = edge i j) (mi : i ∈ s) (mj : j ∈ s) :
    x ∈ away c sᶜ := by
  refine away_iff.mpr fun k u => ?_
  have p : k ≠ i := fun h => mem_compl.mp u (h ▸ mi)
  have q : k ≠ j := fun h => mem_compl.mp u (h ▸ mj)
  simp [m,edge,p,q]

omit [Fintype I] in
theorem edge_weight {x : M} (m : c x = edge i j) (ne : i ≠ j) : x ≠ 0 := by
  rintro rfl
  have := congrFun m i
  simp [edge,ne] at this

theorem edge_lift {P : Finset I}
    (thin : ∀ i ∈ P, Costing.width (away c ({i} : Finset I)ᶜ) = 0)
    (thick : ∀ i ∈ P, ∀ j ∈ P, i ≠ j → 1 ≤ finrank F (away c ({i,j} : Finset I)ᶜ))
    (n : P.Nonempty) :
    ∃ Y : I → M, ∀ i ∈ P, ∀ j ∈ P, c (Y i + Y j) = edge i j := by
  obtain ⟨o,mo⟩ := n
  have step (i : I) : ∃ x : M, i ∈ P → c x = edge i o := by
    by_cases mi : i ∈ P
    · by_cases e : i = o
      · refine ⟨0,fun _ => ?_⟩
        ext k
        simp only [map_zero,Pi.zero_apply,edge,e,twice]
      obtain ⟨⟨x,mx⟩,nx⟩ := finrank_pos_iff_exists_ne_zero.mp (thick i mi o mo e)
      have nz : x ≠ 0 := fun eq => nx (Subtype.ext eq)
      have outside (k : I) (u : k ≠ i) (v : k ≠ o) : c x k = 0 :=
        away_iff.mp mx k (mem_compl.mpr (by simp [u,v]))
      have one (u v : I) (mu : u ∈ P) (z : ∀ k, k ≠ u → k ≠ v → c x k = 0) : c x v = 1 := by
        apply (binary_scalar _).resolve_left
        intro eq
        have k : x ∈ away c ({u} : Finset I)ᶜ := by
          refine away_iff.mpr fun k mk => ?_
          by_cases t : k = v
          · exact t ▸ eq
          exact z k (fun n => mem_compl.mp mk (mem_singleton.mpr n)) t
        have := nonzero_line k nz
        rw [thin u mu] at this
        omega
      refine ⟨x,fun _ => ?_⟩
      ext k
      by_cases p : k = i
      · subst k
        simp [edge, e, one o i mo (fun k u v => outside k v u)]
      by_cases q : k = o
      · subst k
        simp [edge, p, one i o mi outside]
      simp [edge,p,q,outside k p q]
    exact ⟨0,fun n => (mi n).elim⟩
  choose Y h using step
  refine ⟨Y,fun i mi j mj => ?_⟩
  ext k
  rw [map_add,Pi.add_apply,h _ mi,h _ mj]
  unfold edge
  rw [add_add_add_comm,twice,add_zero]

omit [Fintype I] in
theorem three_one (P : Finset I) (col : I → F) (n : 5 ≤ P.card) :
    ∃ i ∈ P, ∃ j ∈ P, ∃ k ∈ P, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ col i = col j ∧ col i = col k := by
  have pos : ∃ z : F, 3 ≤ (P.filter fun i => col i = z).card := by
    by_contra! small
    have lim := card_le_mul_card_image (f:=col) P 2 (fun a _ => Nat.le_of_lt_succ (small a))
    have hi := card_le_univ (P.image col)
    rw [show Fintype.card F = 2 by decide] at hi
    omega
  obtain ⟨z,g⟩ := pos
  obtain ⟨J,_,sub,sz⟩ := exists_subsuperset_card_eq (empty_subset _) (by simp : (∅ : Finset I).card ≤ 3) g
  obtain ⟨i,j,k,ij,ik,jk,rfl⟩ := card_eq_three.mp sz
  rw [insert_subset_iff,insert_subset_iff,singleton_subset_iff] at sub
  obtain ⟨mi,h⟩ := mem_filter.mp sub.1
  obtain ⟨mj,l⟩ := mem_filter.mp sub.2.1
  obtain ⟨mk,m⟩ := mem_filter.mp sub.2.2
  exact ⟨i,mi,j,mj,k,mk,ij,ik,jk,h.trans l.symm,h.trans m.symm⟩
end

-- TableTriangle
/-! Five ordinary positions give a triangle avoiding one fixed outside
coordinate. Its rank-one ruling plane would use at most twenty positions. -/
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)}
  {u v : V} {H G : Space}  {s p q t : Finset I}

variable {h : H →ₗ[F] (I → F)}

variable {D : Submodule F (I → F)} {i j : I}

variable {J : Type} [Fintype J] {P : Finset J}

omit [Fintype I] [Fintype J] in
theorem choose_color (s : Finset I) (Y : J → M) (n : s.card ≤ 15) :
    ∃ t : Finset I, t.card ≤ 14 ∧ ∃ col : J → F, ∀ i j, col i = col j →
      ∀ k ∈ s, k ∉ t → c (Y i + Y j) k = 0 := by
  rcases s.eq_empty_or_nonempty with rfl|⟨k,mk⟩
  · exact ⟨∅,by simp,0,fun _ _ _ _ m => (notMem_empty _ m).elim⟩
  refine ⟨s.erase k,by rw [card_erase_of_mem mk]; omega,fun i => c (Y i) k,?_⟩
  intro i j same l ml out
  have : l = k := of_not_not fun ne => out (mem_erase.mpr ⟨ne,ml⟩)
  change c (Y i) k = c (Y j) k at same
  rw [this,map_add,Pi.add_apply,same,twice]

omit [Fintype I] in
theorem triangle (pc : Planes c) (small : s.card ≤ 15)
    (B : M →ₗ[F] (J → F)) (Y : J → M)
    (n : 5 ≤ P.card)
    (lift : ∀ i ∈ P, ∀ j ∈ P, B (Y i + Y j) = edge i j)
    (high : ∀ i ∈ P, ∀ j ∈ P, Costing.width (away B ({i,j} : Finset J)ᶜ) ≤ 1)
    (support : ∀ R : Finset J, R.card ≤ 3 →
      ∃ q : Finset I, q.card ≤ 6 ∧ Fits c (away B Rᶜ) (s ∪ q)) :
    False := by
  obtain ⟨t,le,col,out⟩ := choose_color (c:=c) s Y small
  obtain ⟨i,mi,j,mj,k,mk,ij,ik,jk,u,v⟩ := three_one P col n
  have one (a : J) (ma : a ∈ P) (b : J) (mb : b ∈ P) (ne : a ≠ b) : rk (Y a + Y b) = 1 := by
    have h := lift a ma b mb
    have m : Y a + Y b ∈ away B ({a,b} : Finset J)ᶜ :=
      edge_inside h (mem_insert_self _ _) (mem_insert_of_mem (mem_singleton_self _))
    have inc : lineOf (Y a+Y b) ≤ away B ({a,b} : Finset J)ᶜ :=
      Submodule.span_le.mpr (Set.singleton_subset_iff.mpr m)
    exact le_antisymm ((width_mono inc).trans (high a ma b mb))
      (InvPair.nz_rank (edge_weight h ne))
  have eq : Y i + Y j + (Y i + Y k) = Y j + Y k := by
    rw [add_add_add_comm,twice,zero_add]
  have d := common_factor (one i mi j mj ij) (one i mi k mk ik)
    (by rw [eq]; exact one j mj k mk jk)
  let R : Finset J := {i,j,k}
  obtain ⟨q,l,fit⟩ := support R (by exact (card_eq_three.mpr ⟨i,j,k,ij,ik,jk,rfl⟩).le)
  have covered (x : J) (m : x ∈ P) (r : x ∈ R) (h : col i = col x) :
      onSet (t ∪ q) (c (Y i + Y x)) := by
    have a := fit _ (edge_inside (lift i mi x m) (show i ∈ R from mem_insert_self _ _) r)
    intro l ml
    by_cases p : l ∈ s
    · exact out i x h l p (fun a => ml (mem_union_left q a))
    exact a l (fun g => ml (mem_union_right _ ((mem_union.mp g).resolve_left p)))
  have mx := covered j mj (by simp [R]) u
  have my := covered k mk (by simp [R]) v
  have lo : 21 ≤ (t ∪ q).card := by
    obtain ⟨u,v,w,nu,nv,nw,ne,eq⟩ := d
    rcases eq with ⟨e,g⟩|⟨e,g⟩
    · rw [e] at mx
      rw [g] at my
      exact pair_plane (pc u nu).1 nv nw ne mx my
    rw [e] at mx
    rw [g] at my
    exact pair_plane (pc u nu).2 nv nw ne mx my
  have := card_union_le t q
  omega
end

-- TableTenLeft
/-! One missing check leaves at most ten columns at length twenty-seven. -/
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)}
  {u v : V} {H G : Space}  {s p q t : Finset I}

variable {h : H →ₗ[F] (I → F)}

variable {D : Submodule F (I → F)} {i j : I}

variable {ξ : Level} {e : Exact a b c}

namespace Board
variable (f : Board ξ a b c H s)
include f

theorem across_tail (e : Change (front a H s)) (W : Finset s) :
    height (Change.tail (front a H s) W) +
      Costing.width (away (e.back ((readAt s).comp c)) Wᶜ) ≤ 4 := by
  exact behind f.eq (f.tail_fit W) (fit_back e W) (by
    intro i mi ni
    obtain ⟨inside,out⟩ := mem_sdiff.mp mi
    exact (mem_union.mp ni).elim (fun u => mem_compl.mp u inside) out)

omit f [Fintype I] in
theorem thick_off (e : Change (front a H s)) {S : Finset s} (W : Finset s)
    (n : s.card = 27) (pay : 10 ≤ e.spent ((readAt s).comp c) S)
    (sub : W ⊆ Sᶜ) (len : W.card = 2) :
    1 ≤ finrank F (away (e.back ((readAt s).comp c)) Wᶜ) := by
  have d := away_rank (c:=c) e S
  have dis : S ⊆ Wᶜ := fun i m => mem_compl.mpr fun z => mem_compl.mp (sub z) m
  have le := grow_off (e.back ((readAt s).comp c)) dis
  rw [card_compl,Fintype.card_coe] at le
  omega

omit f in
theorem get_edges (B : M →ₗ[F] (I → F)) {W : Finset I} (len : 11 ≤ W.card)
    (ht : height H = 4)
    (across : ∀ T, height (Change.tail h T) + Costing.width (away B Tᶜ) ≤ 4)
    (off : ∀ T ⊆ W, T.card = 2 → 1 ≤ finrank F (away B Tᶜ))
    (short : ∀ {T}, Change.readRank h T + height (Change.tail h T) ≤ 4 → T.card ≤ 6)
    (large : 5 ≤ Change.readRank h W + height (Change.tail h W))
    (drop : ∀ T ⊆ W, T.card = 2 → height (Change.tail h T) < 4) :
    ∃ (P : Finset I) (Y : I → M), 5 ≤ P.card ∧
      (∀ i ∈ P, ∀ j ∈ P, B (Y i + Y j) = edge i j) ∧
      (∀ i ∈ P, ∀ j ∈ P, Costing.width (away B ({i,j} : Finset I)ᶜ) ≤ 1) := by
  let P := W.filter (fun i => height (Change.tail h {i}) = 4)
  have card : 5 ≤ P.card := by
    have l : (W \ P).card ≤ 6 := by
      apply short
      refine (Change.compressed h _ 0 ?_).trans (by omega)
      intro T sub size
      obtain ⟨i,rfl⟩ := card_eq_one.mp size
      obtain ⟨mi,ni⟩ := mem_sdiff.mp (singleton_subset_iff.mp sub)
      refine lt_of_le_of_ne (height_mono (Change.tail_le _ _)) ?_
      intro eq
      exact ni (mem_filter.mpr ⟨mi,eq.trans ht⟩)
    rw [card_sdiff_of_subset (filter_subset _ _)] at l
    unfold P
    omega
  have thin (i : I) (mi : i ∈ P) : Costing.width (away B ({i} : Finset I)ᶜ) = 0 := by
    have p : height (Change.tail h {i}) = 4 := (mem_filter.mp mi).2
    have t := across {i}
    rw [p] at t
    omega
  have thick (i : I) (mi : i ∈ P) (j : I) (mj : j ∈ P) (ne : i ≠ j) :
      1 ≤ finrank F (away B ({i,j} : Finset I)ᶜ) := by
    apply off
    · exact insert_subset_iff.mpr ⟨(mem_filter.mp mi).1,
        singleton_subset_iff.mpr (mem_filter.mp mj).1⟩
    exact card_pair ne
  obtain ⟨Y,hy⟩ := edge_lift thin thick (card_pos.mp (by omega))
  refine ⟨P,Y,card,hy,?_⟩
  · intro i mi j mj
    have l := pair_good large drop (mem_filter.mp mi).1 (mem_filter.mp mj).1 (mem_filter.mp mi).2
    have t := across {i,j}
    omega

omit f [Fintype I] in
theorem bad_edges {J : Type} [Fintype J] {h : H →ₗ[F] (J → F)}
    (pc : Planes c) (small : s.card ≤ 15)
    (B : M →ₗ[F] (J → F)) {W : Finset J} (len : 11 ≤ W.card)
    (ht : height H = 4)
    (across : ∀ T, height (Change.tail h T) + Costing.width (away B Tᶜ) ≤ 4)
    (off : ∀ T ⊆ W, T.card = 2 → 1 ≤ finrank F (away B Tᶜ))
    (short : ∀ {T}, Change.readRank h T + height (Change.tail h T) ≤ 4 → T.card ≤ 6)
    (large : 5 ≤ Change.readRank h W + height (Change.tail h W))
    (drop : ∀ T ⊆ W, T.card = 2 → height (Change.tail h T) < 4)
    (support : ∀ R : Finset J, R.card ≤ 3 →
      ∃ q : Finset I, q.card ≤ 6 ∧ Fits c (away B Rᶜ) (s ∪ q)) :
    False := by
  obtain ⟨P,Y,n,hy,high⟩ := get_edges B len ht across off short large drop
  exact triangle pc small B Y n hy high support

omit f [Fintype I] in
theorem compl_eq (T : Finset s) :
    (letI : DecidableEq s := fun _ _ => Classical.propDecidable _; Tᶜ) = Tᶜ := by
  ext i; simp only [mem_compl]

theorem ten_left (dim : finrank F H = 5) (ht : height H = 4)
    (n : s.card = 27) (mult : Multiplicity a H s 2)
    (e : Change (front a H s)) (S : Finset s)
    (pay : 10 ≤ e.spent ((readAt s).comp c) S) :
    17 ≤ S.card := by
  let h := front a H s
  let W := Sᶜ
  let B := e.back ((readAt s).comp c)
  by_contra! small
  have len : 11 ≤ W.card := by unfold W; rw [card_compl,Fintype.card_coe]; omega
  have large : 5 ≤ Change.readRank h W + height (Change.tail h W) := by
    by_contra! low
    have := f.low_height (W:=W) dim n mult (show Change.readRank h W + height (Change.tail h W) ≤ 4 by omega)
    omega
  have drop : ∀ T ⊆ W, T.card = 2 → height (Change.tail h T) < 4 := by
    intro T sub size
    exact lt_of_lt_of_eq (f.support_drop (δ:=1) mult e S (by omega) (by omega) (by intro; omega) T sub size) ht
  have sm : sᶜ.card ≤ 15 := by rw [card_compl]; have := f.n; omega
  refine bad_edges (h:=h) (s:=sᶜ) (W:=W) f.data.2.2.plane sm B len ht ?_ ?_ ?_ large drop ?_
  · intro T
    rw [compl_eq]
    exact f.across_tail e T
  · intro T sub size
    rw [compl_eq]
    exact thick_off (c:=c) (S:=S) e T n pay sub size
  · intro T le
    exact f.low_height (W:=T) dim n mult le
  intro R r
  rw [compl_eq]
  exact ⟨original a H s R,((original_size R mult).2).trans (by omega),fit_back (c:=c) e R⟩
end Board
end

-- TableRules
/-! Work with the entire space of relations to account for any local
dependence among the forms in one group. -/
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)}
  {u v : V} {H G : Space}  {s p q t : Finset I}

variable {h : H →ₗ[F] (I → F)}

variable {D : Submodule F (I → F)} {i j : I}

def rules (h : H →ₗ[F] (I → F)) (c : M →ₗ[F] (I → F)) : Submodule F (I → F) where
  carrier := {v | ∀ z y, tri (h z) v (c y) = 0}
  zero_mem' := by intro z y; simp [tri]
  add_mem' := by
    intro x y a b z t
    have p := a z t
    have q := b z t
    unfold tri at *
    simp only [Pi.add_apply,mul_add,add_mul,sum_add_distrib,p,q,add_zero]
  smul_mem' := by
    intro r x a z y
    rcases binary_scalar r with rfl|rfl
    · rw [zero_smul]
      simp [tri]
    rw [one_smul]
    exact a z y

variable {ξ : Level} {e : Exact a b c}

namespace Board
variable (f : Board ξ a b c H s)
include f

theorem echo_rules : echoes b H s ≤ rules (front a H s) ((readAt s).comp c) :=
  fun d m z y => f.ort z ⟨d,m⟩ y

theorem rules_bound {k : ℕ} (cost : Cost H k) :
    k + finrank F (rules (front a H s) ((readAt s).comp c)) ≤ s.card := by
  let D := rules (front a H s) ((readAt s).comp c)
  have t := cost_on f.form cost f.act D.subtype
    (fun z d y => d.property z y) (0 : M →ₗ[F] M)
    (by
      intro z x y
      rw [LinearMap.zero_apply]
      simp [trABC])
  rw [Submodule.range_subtype,Fintype.card_coe] at t
  unfold D at t
  omega

theorem all_rules {t : Test} {k : ℕ} (cost : Cost H k) (sz : s.card = t.positions)
    (D : Submodule F (s → F)) (sub : D ≤ rules (front a H s) ((readAt s).comp c))
    (num : finrank F D = t.relations) (high : height H = 4)
    (cnt : t.forms ≤ 16)
    (sl : s.card ≤ k + t.relations + t.slack)
    (pay : ∀ (S : Finset s) (j : ℕ), t.more j S.card ≤ Change.readRank (front a H s) S)
    (done : ∀ (e : Change (front a H s)) (S : Finset s) (r : ℕ),
      r ≤ e.spent ((readAt s).comp c) S →
      finrank F (e.inside D S) = t.relations → t.exit S.card r ≠ true) :
    Run t (front a H s) ((readAt s).comp c) D := by
  have ort (z : H) (p : D) (y : M) : tri (front a H s z) p.val ((readAt s).comp c y) = 0 :=
    sub p.property z y
  have l := rank (s:=s) (c:=c)
  have w := (neighbour_caps f.eq f.fits).2
  have z := (rectangle (away c s)).trans
    (Nat.mul_le_mul (show Costing.width (away c s) ≤ 0 by omega) (Eighteen.area _).2)
  refine ⟨f.act,ort,(Fintype.card_coe _).trans sz,num,by omega,?_,pay,done⟩
  intro E S
  let u := transpose4.comp (pack (rev H))
  have miss (z : H) (x y) : trABC x (u y) z.val = 0 := by
    rw [trace_reverse,trace_cycle]
    exact vanish (rev H) ((turn H).symm z) y (transpose4 x)
  have h := E.reprice f.width f.form cost f.act ort u miss S
  rw [Fintype.card_coe] at h
  omega
end Board
end

-- TableLocal
/-! At most one relation can be supported on two transformed
positions. A second would create a three-space on nineteen. -/
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)}
  {u v : V} {H G : Space}  {s p q t : Finset I}

variable {h : H →ₗ[F] (I → F)}

variable {D : Submodule F (I → F)} {i j : I}

variable {ξ : Level} {e : Exact a b c}

namespace Board
variable (f : Board ξ a b c H s)
include f

theorem inside_fit (D : Submodule F (s → F)) (sub : echoes b H s ≤ D)
    (e : Change (front a H s)) (S : Finset s) :
    ∃ K : Space, Fits b K (sᶜ ∪ original a H s S) ∧ height K ≤ 2 ∧
      8 + finrank F (e.inside D S) ≤ finrank F K + finrank F D := by
  let l := (readAt (letI : DecidableEq s := fun _ _ => Classical.propDecidable _; Sᶜ)).comp e.f.toLinearMap
  let r := (readAt s).comp (b.comp (pack H))
  let K := (l.comp r).ker.map (pack H)
  have inj : Function.Injective (pack H) := by
    intro x y z
    exact funext fun j => Subtype.ext (funext fun i => congrFun (congrFun z i) j)
  have dim : finrank F K = finrank F (l.comp r).ker := by
    unfold K
    rw [← LinearMap.range_domRestrict]
    exact LinearMap.finrank_range_of_inj (fun _ _ e => Subtype.ext (inj e))
  have inc : (l.comp r).range ≤ (l.domRestrict D).range := by
    rintro _ ⟨x,rfl⟩
    exact ⟨⟨r x,sub (LinearMap.mem_range_self _ _)⟩,rfl⟩
  have eq := (l.domRestrict D).finrank_range_add_finrank_ker
  have ker : (l.domRestrict D).ker = l.ker.comap D.subtype := rfl
  rw [ker,← Submodule.finrank_map_subtype_eq D,Submodule.map_comap_subtype] at eq
  change finrank F (l.domRestrict D).range + finrank F (e.inside D S) = finrank F D at eq
  have sum := (l.comp r).finrank_range_add_finrank_ker
  simp only [finrank_pi_fintype,Fintype.card_fin,Finset.sum_const,Finset.card_univ,
    smul_eq_mul] at sum
  have w := dims H
  rw [f.width] at w
  have lim : finrank F (orth H) ≤ 2 := by omega
  have ht : height K ≤ 2 :=
    (height_mono (show K ≤ (pack H).range by
      rintro _ ⟨x,_,rfl⟩
      exact LinearMap.mem_range_self _ _)).trans
      ((intoP_height (orth H)).trans lim)
  refine ⟨K,?_,ht,by have := Submodule.finrank_mono inc; omega⟩
  rintro _ ⟨x,mx,rfl⟩ i ni
  have mi : i ∈ s := of_not_not fun n => ni (mem_union_left _ (mem_compl.mpr n))
  let j : s := ⟨i,mi⟩
  by_contra bad
  obtain ⟨k,eq,m⟩ := e.left (r x) j bad
  have mk : k ∈ S := of_not_not fun n =>
    m (congrFun (LinearMap.mem_ker.mp mx) ⟨k,by rw [compl_eq]; exact mem_compl.mpr n⟩)
  exact ni (mem_union_right _ (mem_image.mpr ⟨j,mem_biUnion.mpr
    ⟨k,mk,mem_filter.mpr ⟨mem_univ _,fun y => (eq y).symm⟩⟩,rfl⟩))

theorem inside_limit {D : Submodule F (s → F)} (sub : echoes b H s ≤ D)
    (e : Change (front a H s)) (S : Finset s)
    (ξ₃ : 20 ≤ ξ.three) (mult : Multiplicity a H s 2)
    (big : s.card = 27) (small : S.card ≤ 2) :
    6 + finrank F (e.inside D S) ≤ finrank F D := by
  obtain ⟨K,fit,ht,q⟩ := f.inside_fit D sub e S
  have lo := f.data.2.1.layer _ _ fit (.inr ht)
  have cap := (original_size S mult).2
  have m := card_union_le sᶜ (original a H s S)
  rw [card_compl] at m
  have := f.n
  unfold Level.allows at lo
  omega

end Board
end

-- TableSixChecks
/-! Terminal tests with exact cost on five-dimensional spaces. -/
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)}
  {u v : V} {H G : Space}  {s p q t : Finset I}

variable {h : H →ₗ[F] (I → F)}

variable {D : Submodule F (I → F)} {i j : I}

def m26 : Test := ⟨26,6,16,0,fun _ _ => 0, fun _ _ => false⟩
def m27 : Test := ⟨27,7,16,0,fun _ _ => 0, fun _ _ => false⟩
def n27 : Test := ⟨27,6,15,0,fun _ _ => 0, fun q r => decide (q ≤ 20 ∧ 12 ≤ r)⟩
def m29 : Test := ⟨29,7,16,0,fun _ _ => 0, fun q r => decide (q ≤ 22 ∧ 13 ≤ r ∨ q ≤ 18 ∧ 12 ≤ r)⟩
def n29 : Test := ⟨29,6,16,1,fun _ _ => 0, fun q r => decide (q ≤ 22 ∧ 13 ≤ r ∨ q ≤ 18 ∧ 12 ≤ r)⟩

set_option maxHeartbeats 2200000

theorem check_m26 : m26.run 6 0 0 0 0 2 0 = true := by decide +kernel
theorem check_m27 : m27.run 7 0 0 0 0 2 0 = true := by decide +kernel
theorem check_m27' : m27.run 6 1 1 1 0 2 0 = true := by decide +kernel
theorem check_n27 : n27.run 6 0 0 0 0 3 0 = true := by decide +kernel
theorem check_m29 : m29.run 7 0 0 0 0 2 0 = true := by decide +kernel
theorem check_n29 : n29.run 6 0 0 0 0 7 0 = true := by decide +kernel
end

-- TableSevenRules
/-! Seven relations on twenty-seven permit one local deletion.
The second step must then introduce at least two labels. -/
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)}
  {u v : V} {H G : Space}  {s p q t : Finset I}

variable {h : H →ₗ[F] (I → F)}

variable {D : Submodule F (I → F)} {i j : I}

namespace Change

variable {e f g : Change h} {d v : I → F} {m : ℕ}

theorem short_raise (md : d ∈ D) (nz : ¬ onSet s (e.f d)) :
    finrank F (e.inside D s) < finrank F (e.inside D (s ∪ hit s (e.f d))) := by
  have ex : d ∈ e.inside D (s ∪ hit s (e.f d)) := inside_iff.mpr ⟨md,covered _ _⟩
  apply Submodule.finrank_lt_finrank_of_lt
  refine lt_of_le_not_ge ?_ (fun k => nz (inside_iff.mp (k ex)).2)
  intro v hv
  obtain ⟨m,l⟩ := inside_iff.mp hv
  exact inside_iff.mpr ⟨m,fun i n => l i (fun j => n (mem_union_left _ j))⟩

theorem rule_start (e : Change h)
    (cap : ∀ (g : Change h) (t : Finset I), t.card ≤ 2 →
      6 + finrank F (g.inside D t) ≤ finrank F D)
    (small : finrank F D = 6) : LowerStep e D ∅ 3 := by
  intro g _ v m nz
  have h := short_raise m nz
  by_contra! low
  have := cap g (∅ ∪ hit ∅ (g.f v)) (by rw [empty_union]; omega)
  omega

theorem seven_rules (run : Run m27 h c D)
    (cap : ∀ (g : Change h) (t : Finset I), t.card ≤ 2 →
      6 + finrank F (g.inside D t) ≤ finrank F D) : False := by
  have dim : finrank F D = 7 := run.rk
  by_cases p : LowerStep (Change.start h) D ∅ 2
  · exact run.refined p check_m27
  unfold LowerStep at p
  push Not at p
  obtain ⟨g,_,d,md,nz,low⟩ := p
  let T := ∅ ∪ hit ∅ (g.f d)
  have n : T.card = 1 := by
    have := grows.mpr nz
    rw [show T = hit ∅ (g.f d) by unfold T; rw [empty_union]]
    omega
  have dimT : finrank F (g.inside D T) = 1 := by
    have u : finrank F (g.inside D ∅) < finrank F (g.inside D T) := short_raise md nz
    have := cap g T (by omega)
    omega
  have pay : 1 ≤ g.spent c T := by
    have y := patch run.ort g md ∅
    have req : LowerStep g D ∅ (hit ∅ (g.f d)).card := by
      intro p _ x _ nx
      have := grows.mpr nx
      omega
    have a := patch_log run.act md req
    by_contra! no
    have yy : readRank h (hit ∅ (g.f d)) = 0 := by unfold T at no; omega
    dsimp only at a
    rw [yy] at a
    have := grows.mpr nz
    omega
  have req : LowerStep g D T 2 := by
    intro k fix x m out
    by_contra! le
    have len := card_union_le T (hit T (k.f x))
    have lim := cap k (T ∪ hit T (k.f x)) (by omega)
    have z := short_raise m out
    rw [fix.inside] at z
    omega
  exact run.walk 6 g T 1 0 0 2 0 (by omega) pay (fun x => by omega)
    (fun _ _ _ _ _ => Nat.zero_le _) req (by rw [n]; exact check_m27')
end Change
end

-- TableSeparate
/-! The absence of local relations makes each transformed form
nonzero and separates forms at repeated labels. -/
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)}
  {u v : V} {H G : Space}  {s p q t : Finset I}

variable {h : H →ₗ[F] (I → F)}

variable {D : Submodule F (I → F)} {i j : I}

namespace Change

variable {e f g : Change h} {d v : I → F} {m : ℕ}

structure Separate (h : H →ₗ[F] (I → F)) (c : M →ₗ[F] (I → F)) : Prop where
  live : ∀ i, mark c i ≠ 0
  unique : ∀ i j, Same h i j → mark c i = mark c j → i = j

theorem rules_short (e : Change h)
    (cap : ∀ t : Finset I, t.card ≤ 2 → finrank F (e.inside (rules h c) t) = 0)
    (d : I → F) (m : ∀ z y, tri (h z) d (e.back c y) = 0)
    (t : Finset I) (n : t.card ≤ 2) (loc : onSet t d) :
    d = 0 := by
  let r := e.f.symm d
  have eq : e.f r = d := e.f.apply_symm_apply _
  have mem : r ∈ e.inside (rules h c) t := by
    refine inside_iff.mpr ⟨?_,by rwa [eq]⟩
    intro z y
    rw [← e.keep,eq]
    exact m z y
  rw [Submodule.finrank_eq_zero.mp (cap t n)] at mem
  rw [← eq,show r = 0 from mem,map_zero]

theorem separated (e : Change h)
    (cap : ∀ t : Finset I, t.card ≤ 2 → finrank F (e.inside (rules h c) t) = 0) :
    Separate h (e.back c) := by
  constructor
  · intro i eq
    let d (j : I) : F := if j = i then 1 else 0
    have zero : d = 0 := by
      apply rules_short e (c:=c) cap _ _ {i} (by simp)
      · intro j m
        simp [d,show j ≠ i by simpa using m]
      intro z y
      have p : e.back c y i = 0 := DFunLike.congr_fun eq y
      simp [tri,d,p]
    simpa [d] using congrFun zero i
  intro i j same eq
  by_contra ne
  have zero : edge i j = 0 := by
    apply rules_short e (c:=c) cap _ _ {i,j} (card_pair ne).le
    · intro k m
      simp only [mem_insert,mem_singleton,not_or] at m
      simp [edge,m.1,m.2]
    intro z y
    have p : e.back c y i = e.back c y j := DFunLike.congr_fun eq y
    simp [tri,edge,mul_add,add_mul,sum_add_distrib,p,same z,twice]
  simpa [edge,ne] using congrFun zero i

variable {X : Type} [AddCommGroup X] [Module F X] [FiniteDimensional F X]

omit [Fintype I] in
theorem count_marks (g : X →ₗ[F] (I → F)) (live : ∀ i, mark g i ≠ 0) (s : Finset I) :
    (s.image (mark g)).card < 2 ^ readRank g s := by
  let L := marks g s
  obtain ⟨inst,sz⟩ := binary_size L
  have sub : s.image (mark g) ⊆ (univ.erase (0 : L)).image Subtype.val := by
    intro l m
    obtain ⟨i,mi,rfl⟩ := mem_image.mp m
    exact mem_image.mpr ⟨⟨_,marked mi⟩,mem_erase.mpr
      ⟨fun eq => live i (congrArg Subtype.val eq),mem_univ _⟩,rfl⟩
  have k := card_le_card sub
  rw [card_image_of_injective _ Subtype.val_injective,card_erase_of_mem (mem_univ _),
    card_univ,sz] at k
  rw [readRank,← marks_rank]
  unfold L at k
  have p : 0 < 2 ^ finrank F (marks g s) := by positivity
  omega

omit [Fintype I] in
theorem one_mark (g : X →ₗ[F] (I → F)) (live : ∀ i, mark g i ≠ 0)
    (small : readRank g s ≤ 1) (mi : i ∈ s) (mj : j ∈ s) : mark g i = mark g j := by
  have lo := count_marks g live s
  have k := Nat.pow_le_pow_right (by decide : 0 < 2) small
  exact card_le_one.mp (show (s.image (mark g)).card ≤ 1 by omega)
    _ (mem_image_of_mem (mark g) mi) _ (mem_image_of_mem (mark g) mj)
end Change
end

-- TableMixed
/-! Evaluate the product equations on two matrices simultaneously. -/
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)}
  {u v : V} {H G : Space}  {s p q t : Finset I}

variable {h : H →ₗ[F] (I → F)}

variable {D : Submodule F (I → F)} {i j : I}

namespace Change

variable {e f g : Change h} {d v : I → F} {m : ℕ}

def mixed (h : H →ₗ[F] (I → F)) (b : M →ₗ[F] (I → F)) (y z : M) :
    (H × H) →ₗ[F] (I → F) where
  toFun x i := h x.1 i * b y i + h x.2 i * b z i
  map_add' x u := by
    funext i
    simp only [Prod.fst_add,Prod.snd_add,map_add,Pi.add_apply,add_mul]
    rw [add_add_add_comm]
  map_smul' r x := by
    funext i
    simp [mul_add,mul_assoc]

theorem mixed_size (e : Change h) (s : Finset I)
    (ort : ∀ z (d : D) y, tri (h z) d.val (c y) = 0)
    (y z : M) :
    readRank (mixed h (e.back c) y z) s + finrank F (e.inside D s) ≤ s.card := by
  let A : F →ₗ[F] (s → F) :=
    { toFun := fun r _ => r
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let G := (readAt s).comp (mixed h (e.back c) y z)
  let L := ((readAt s).comp e.f.toLinearMap).domRestrict (e.inside D s)
  have inj : Function.Injective L := by
    intro x u eq
    apply Subtype.ext
    apply e.f.injective
    ext i
    by_cases mi : i ∈ s
    · exact congrFun eq ⟨i,mi⟩
    exact ((inside_iff.mp x.property).2 i mi).trans ((inside_iff.mp u.property).2 i mi).symm
  have rel (r : F) (x : H × H) (d : e.inside D s) :
      tri (A r) (G x) (L d) = 0 := by
    have p (u : H) (w : M) :
        ∑ i : s, h u i * e.back c w i * e.f d.val i = 0 := by
      have eq : tri (h u) (e.f d.val) (e.back c w) = 0 :=
        (e.keep _ _ _).trans (ort _ ⟨_,(inside_iff.mp d.property).1⟩ _)
      let l (i : I) := h u i * e.back c w i * e.f d.val i
      change ∑ i : s, l i.val = 0
      rw [← sum_subtype s (fun _ => Iff.rfl) l]
      refine (sum_subset (subset_univ _) ?_).trans ?_
      · intro i _ mi
        simp [l,(inside_iff.mp d.property).2 i mi]
      rw [← eq]
      apply sum_congr rfl
      intro i _
      unfold l
      ac_rfl
    change ∑ i : s, r * (h x.1 i * e.back c y i + h x.2 i * e.back c z i) *
      e.f d.val i = 0
    simp only [mul_assoc r,add_mul,← mul_sum,sum_add_distrib,p,add_zero,mul_zero]
  have m := rank_pair A G L (fun _ => ⟨1,one_ne_zero⟩) rel
  rw [LinearMap.finrank_range_of_inj inj,Fintype.card_coe] at m
  exact m

omit [Fintype I] in
theorem split_rank {g : H × H →ₗ[F] (I → F)}
    (left : ∀ x : H, (x,0) ∈ ((readAt s).comp g).ker → x ∈ ((readAt p).comp h).ker)
    (right : ∀ x y : H, (x,y) ∈ ((readAt s).comp g).ker → y ∈ ((readAt q).comp h).ker) :
    readRank h p + readRank h q ≤ readRank g s := by
  let R := ((readAt s).comp g).ker
  let f : R →ₗ[F] H := (LinearMap.snd F H H).domRestrict R
  have a : f.range ≤ ((readAt q).comp h).ker := by
    rintro _ ⟨⟨⟨x,y⟩,m⟩,rfl⟩
    exact right x y m
  have b : f.ker.map R.subtype ≤ ((readAt p).comp h).ker.map (LinearMap.inl F H H) := by
    rintro _ ⟨⟨⟨x,y⟩,m⟩,t,rfl⟩
    have : y = 0 := LinearMap.mem_ker.mp t
    subst y
    exact ⟨x,left x m,rfl⟩
  have l := Submodule.finrank_mono b
  rw [Submodule.finrank_map_subtype_eq] at l
  have := l.trans (Submodule.finrank_map_le _ _)
  have := Submodule.finrank_mono a
  have := LinearMap.finrank_range_add_finrank_ker (K:=F) (V:=R) (V₂:=H) f
  have := ((readAt p).comp h).finrank_range_add_finrank_ker
  have := ((readAt q).comp h).finrank_range_add_finrank_ker
  have big := ((readAt s).comp g).finrank_range_add_finrank_ker
  rw [finrank_prod] at big
  unfold readRank
  change _ + finrank F R = _ at big
  omega
end Change
end

-- TableColors
/-! The two-color and three-color alternatives for a rank-two projection. -/
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)}
  {u v : V} {H G : Space}  {s p q t : Finset I}

variable {h : H →ₗ[F] (I → F)}

variable {D : Submodule F (I → F)} {i j : I}

namespace Change

variable {e f g : Change h} {d v : I → F} {m : ℕ}

theorem eight_spent (act : Active h) (sep : Separate h (e.back c))
    (ort : ∀ z (d : D) y, tri (h z) d.val (c y) = 0)
    (sz : s.card = 8) (rk : finrank F (e.inside D s) = 5) :
    e.spent c s ≤ 6 := by
  by_contra! high
  have t := e.budget c s
  have r : readRank (e.back c) s ≤ 1 := by omega
  have fresh : Fresh h s := fun i j mi mj eq =>
    sep.unique i j eq (one_mark _ sep.live r mi mj)
  obtain ⟨i,mi⟩ := card_pos.mp (show 0 < s.card by omega)
  obtain ⟨y,ny⟩ := DFunLike.ne_iff.mp (sep.live i)
  have y1 : ∀ j ∈ s, e.back c y j = 1 := by
    intro j mj
    exact (DFunLike.congr_fun (one_mark _ sep.live r mj mi) y).trans
      ((binary_scalar _).resolve_left ny)
  have p : readRank h s + readRank h ∅ ≤ readRank (mixed h (e.back c) y 0) s := by
    apply split_rank
    · intro x m
      apply LinearMap.mem_ker.mpr
      funext j
      have t : h x j * e.back c y j + h 0 j * e.back c 0 j = 0 :=
        congrFun (LinearMap.mem_ker.mp m) j
      rw [y1 _ j.property,mul_one,map_zero,Pi.zero_apply,zero_mul,add_zero] at t
      exact t
    intro x y m
    exact LinearMap.mem_ker.mpr (funext fun j => (notMem_empty _ j.property).elim)
  have := mixed_size e s ort y 0
  have lim := Nat.pow_le_pow_right (by decide : 0 < 2) (show readRank h s ≤ 3 by omega)
  have := fresh.count act
  omega

omit [Fintype I] in
theorem three_forms {α β : Geo.D M} (ma : α ∈ marks c s) (mb : β ∈ marks c s)
    (na : α ≠ 0) (nb : β ≠ 0) (ne : α ≠ β)
    (small : readRank c s ≤ 2) (mi : i ∈ s) (nz : mark c i ≠ 0) :
    mark c i = α ∨ mark c i = β ∨ mark c i = α+β := by
  let L := marks c s
  obtain ⟨inst,len⟩ := binary_size L
  let U : Finset (Geo.D M) := univ.image (fun x : L => x.val)
  have k : U.card ≤ 4 := by
    unfold U
    rw [card_image_of_injective _ Subtype.val_injective,card_univ,len]
    unfold L
    rw [marks_rank]
    exact Nat.pow_le_pow_right (by decide : 0 < 2) small
  have sub : ({0,α,β,α+β} : Finset (Geo.D M)) ⊆ U := by
    intro x m
    have mx : x ∈ L := by
      simp only [mem_insert,mem_singleton] at m
      rcases m with rfl|rfl|rfl|rfl
      · exact L.zero_mem
      · exact ma
      · exact mb
      · exact L.add_mem ma mb
    exact mem_image.mpr ⟨⟨x,mx⟩,mem_univ _,rfl⟩
  have z : α+β ≠ 0 := fun h => ne (add_right_cancel (h.trans (twice β).symm))
  have eq := eq_of_subset_of_card_le sub (k.trans (by
    have ha : α ≠ α+β := fun h => nb (add_left_cancel (h.symm.trans (add_zero _).symm))
    have hb : β ≠ α+β := fun h => na (add_right_cancel (h.symm.trans (zero_add _).symm))
    simp [ne,na.symm,nb.symm,z.symm,ha,hb]))
  have m : mark c i ∈ U := mem_image.mpr ⟨⟨_,marked mi⟩,mem_univ _,rfl⟩
  rw [← eq] at m
  simpa [nz] using m
end Change
end

-- TableSplitColors
/-! Select the most frequent of the three forms. The remaining
positions are exactly the support of one evaluation. -/
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)}
  {u v : V} {H G : Space}  {s p q t : Finset I}

variable {h : H →ₗ[F] (I → F)}

variable {D : Submodule F (I → F)} {i j : I}

namespace Change

variable {e f g : Change h} {d v : I → F} {m : ℕ}

omit [Fintype I] in
theorem color_split (live : ∀ i, mark c i ≠ 0)
    (size : s.card = 11) (eq : readRank c s = 2) :
    ∃ (B : Finset I) (y z : M), B ⊆ s ∧ B.Nonempty ∧ B.card ≤ 7 ∧
      (∀ i ∈ s, c y i = 1 ↔ i ∈ B) ∧
      (∀ i ∈ s, i ∉ B → c z i = 1) ∧
      (∀ i ∈ s, ∀ j ∈ s, c y i = c y j → c z i = c z j → mark c i = mark c j) := by
  have many : ∃ α ∈ s.image (mark c), 4 ≤ (s.filter fun i => mark c i = α).card := by
    by_contra! neg
    have t := card_le_mul_card_image (f:=mark c) s 3 (fun α m => Nat.le_of_lt_succ (neg α m))
    have p := count_marks c live s
    rw [eq] at p
    omega
  obtain ⟨α,mα,high⟩ := many
  obtain ⟨i,mi,rfl⟩ := mem_image.mp mα
  have ex : ∃ j ∈ s, mark c j ≠ mark c i := by
    by_contra! neg
    have sub : marks c s ≤ F ∙ mark c i :=
      marks_le.mpr (fun j mj => by rw [neg j mj]; exact Submodule.mem_span_singleton_self _)
    have x := Submodule.finrank_mono sub
    rw [marks_rank,finrank_span_singleton (live i)] at x
    unfold readRank at eq
    omega
  obtain ⟨j,mj,ne⟩ := ex
  obtain ⟨y,b1,a0⟩ := RowEnd.separate_dual (live j) ne
  obtain ⟨z,a1,b0⟩ := RowEnd.separate_dual (live i) ne.symm
  let B := s.filter fun k => mark c k ≠ mark c i
  have cases (k : I) (m : k ∈ s) := three_forms (marked mi) (marked mj)
    (live i) (live j) ne.symm eq.le m (live k)
  have test (k : I) (m : k ∈ s) : c y k = 1 ↔ k ∈ B := by
    change mark c k y = 1 ↔ _
    simp only [B,mem_filter,m,true_and]
    constructor
    · intro t u
      rw [u,a0] at t
      contradiction
    intro t
    rcases (cases k m).resolve_left t with e|e
    · rw [e,b1]
    rw [e,LinearMap.add_apply,a0,b1,zero_add]
  have len := card_filter_add_card_filter_not (s:=s) (fun k => mark c k = mark c i)
  refine ⟨B,y,z,filter_subset _ _,⟨j,mem_filter.mpr ⟨mj,ne⟩⟩,?_,test,?_,?_⟩
  · change _ + B.card = _ at len
    omega
  · intro k m n
    have e : mark c k = mark c i := of_not_not fun p => n (mem_filter.mpr ⟨m,p⟩)
    exact (DFunLike.congr_fun e z).trans a1
  intro k m l r
  change mark c k y = mark c l y → mark c k z = mark c l z → _
  rcases cases k m with d|d|d <;> rcases cases l r with u|u|u <;>
    simp [d,u,a0,a1,b0,b1]

omit [Fintype I] in
theorem reps (h : H →ₗ[F] (I → F)) (s : Finset I) :
    ∃ t ⊆ s, Fresh h t ∧ ∀ i ∈ s, ∃ j ∈ t, Same h i j := by
  let R := s.powerset.filter (Fresh h)
  have n : R.Nonempty := ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),
    fun _ _ m => (notMem_empty _ m).elim⟩⟩
  obtain ⟨t,m,hi⟩ := exists_max_image R card n
  obtain ⟨u,f⟩ := mem_filter.mp m
  have ts := mem_powerset.mp u
  refine ⟨t,ts,f,?_⟩
  intro i mi
  by_contra! neg
  have ni : i ∉ t := fun p => neg i p (fun _ => rfl)
  have fresh : Fresh h (insert i t) := by
    intro j k mj mk eq
    rcases mem_insert.mp mj with rfl|r
    · rcases mem_insert.mp mk with rfl|l
      · rfl
      exact (neg k l eq).elim
    rcases mem_insert.mp mk with rfl|l
    · exact (neg j r (fun x => (eq x).symm)).elim
    exact f r l eq
  have z := hi (insert i t) (mem_filter.mpr
    ⟨mem_powerset.mpr (insert_subset_iff.mpr ⟨mi,ts⟩),fresh⟩)
  rw [card_insert_of_notMem ni] at z
  omega
end Change
end

-- TableRemainder
/-! Retain one copy of each label in the less frequent colors.
Discarded copies count against the capacity of the dominant color. -/
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)}
  {u v : V} {H G : Space}  {s p q t : Finset I}

variable {h : H →ₗ[F] (I → F)}

variable {D : Submodule F (I → F)} {i j : I}

namespace Change

variable {e f g : Change h} {d v : I → F} {m : ℕ}

def NoThird (h : H →ₗ[F] (I → F)) : Prop :=
  ∀ i j k, Same h i j → Same h i k → i ≠ j → i ≠ k → j = k

omit [Fintype I] in
theorem two_copies (cap : Board.Multiplicity a H s 2) : NoThird (front a H s) := by
  intro i j k sq sk ij ik
  by_contra jk
  have sub : ({i,j,k} : Finset s) ⊆ Boundary.group (front a H s) i := by
    rw [insert_subset_iff,insert_subset_iff,singleton_subset_iff]
    exact ⟨mem_filter.mpr ⟨mem_univ _,fun _ => rfl⟩,
      mem_filter.mpr ⟨mem_univ _,sq⟩,mem_filter.mpr ⟨mem_univ _,sk⟩⟩
  have m := (card_le_card sub).trans (cap i)
  rw [card_eq_three.mpr ⟨i,j,k,ij,ik,jk,rfl⟩] at m
  omega

omit [Fintype I] in
theorem rest_fresh {B : Finset I} {y z : M} (sep : Separate h c) (cap : NoThird h)
    (keep : ∀ i ∈ B, ∃ j ∈ t, Same h i j)
    (byy : ∀ i ∈ s, c y i = 1 ↔ i ∈ B)
    (bzz : ∀ i ∈ s, i ∉ B → c z i = 1)
    (both : ∀ i ∈ s, ∀ j ∈ s, c y i = c y j → c z i = c z j → mark c i = mark c j) :
    Fresh h (s \ t) := by
  intro i j mi mj eq
  obtain ⟨si,ni⟩ := mem_sdiff.mp mi
  obtain ⟨sj,nj⟩ := mem_sdiff.mp mj
  by_contra ne
  by_cases a : i ∈ B
  · obtain ⟨k,m,p⟩ := keep _ a
    exact nj ((cap _ _ _ eq p ne (fun n => ni (n ▸ m))).symm ▸ m)
  by_cases b : j ∈ B
  · obtain ⟨k,m,p⟩ := keep _ b
    exact ni ((cap _ _ _ (fun x => (eq x).symm) p (Ne.symm ne) (fun n => nj (n ▸ m))).symm ▸ m)
  exact ne (sep.unique i j eq (both i si j sj
    (((binary_scalar _).resolve_right (mt (byy i si).mp a)).trans
      ((binary_scalar _).resolve_right (mt (byy j sj).mp b)).symm)
    ((bzz _ si a).trans (bzz _ sj b).symm)))

omit [Fintype I] in
theorem rest_bound {B : Finset I} {y z : M} (sep : Separate h c)
    (sub : B ⊆ s) (incl : t ⊆ B)
    (keep : ∀ i ∈ B, ∃ j ∈ t, Same h i j)
    (byy : ∀ i ∈ s, c y i = 1 ↔ i ∈ B)
    (bzz : ∀ i ∈ s, i ∉ B → c z i = 1)
    (both : ∀ i ∈ s, ∀ j ∈ s, c y i = c y j → c z i = c z j → mark c i = mark c j) :
    readRank h t + readRank h (s \ t) ≤ readRank (mixed h c y z) s := by
  apply split_rank
  · intro x m
    apply LinearMap.mem_ker.mpr
    funext i
    have l := sub (incl i.property)
    have p : h x i * c y i + h 0 i * c z i = 0 := congrFun (LinearMap.mem_ker.mp m) ⟨_,l⟩
    rw [(byy _ l).mpr (incl i.property),mul_one,map_zero,Pi.zero_apply,zero_mul,add_zero] at p
    exact p
  intro x u m
  have zero (i : I) (mi : i ∈ s) : h x i * c y i + h u i * c z i = 0 :=
    congrFun (LinearMap.mem_ker.mp m) ⟨i,mi⟩
  apply LinearMap.mem_ker.mpr
  funext i
  obtain ⟨si,ni⟩ := mem_sdiff.mp i.property
  have p := zero _ si
  change h u i = 0
  by_cases v : i.val ∈ B
  · obtain ⟨j,mj,eq⟩ := keep _ v
    have sj := sub (incl mj)
    have q := zero j sj
    have py := (byy _ si).mpr v
    have qy := (byy _ sj).mpr (incl mj)
    have ne : c z i ≠ c z j := fun e => ni ((sep.unique i j eq
      (both _ si _ sj (py.trans qy.symm) e)).symm ▸ mj)
    rw [← eq x,← eq u,qy,mul_one] at q
    rw [py,mul_one] at p
    rcases binary_scalar (c z i) with l|l <;> rcases binary_scalar (c z j) with l'|l' <;>
      simp only [l,l',mul_zero,mul_one,add_zero] at p q ne
    · exact (ne rfl).elim
    · simpa [p] using q
    · simpa [q] using p
    exact (ne rfl).elim
  rw [(binary_scalar _).resolve_right (mt (byy _ si).mp v),mul_zero,zero_add,
    bzz _ si v,mul_one] at p
  exact p
end Change
end

-- TableReached
/-! Each chosen position is detected by a relation. Positions
with the same label are distinguished by an earlier relation. -/
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)}
  {u v : V} {H G : Space}  {s p q t : Finset I}

variable {h : H →ₗ[F] (I → F)}

variable {D : Submodule F (I → F)} {i j : I}

namespace Change

variable {e f g : Change h} {d v : I → F} {m : ℕ}

def Reached (e : Change h) (D : Submodule F (I → F)) (s : Finset I) : Prop :=
  ∀ i ∈ s, ∀ j ∈ s, Same h i j →
    ∃ d ∈ e.inside D s, e.f d i ≠ if i = j then 0 else e.f d j

theorem Reached.next (a : Reached e D s) (fix : Fix e s f)
    (md : d ∈ D) (low : LowerStep f D s (hit s (f.f d)).card) :
    Reached f D (s ∪ hit s (f.f d)) := by
  let U := s ∪ hit s (f.f d)
  have prev (x : I → F) (m : x ∈ e.inside D s) :
      x ∈ f.inside D U ∧ f.f x = e.f x := by
    obtain ⟨d,g⟩ := inside_iff.mp m
    have p := fix.all g
    exact ⟨inside_iff.mpr ⟨d,by rw [p]; exact fun i n => g i (fun z => n (mem_union_left _ z))⟩,p⟩
  intro i mi j mj eq
  rcases mem_union.mp mi with p|p <;> rcases mem_union.mp mj with q|q
  · obtain ⟨v,m,n⟩ := a i p j q eq
    exact ⟨v,(prev v m).1,by rwa [(prev v m).2]⟩
  · obtain ⟨v,m,n⟩ := a i p i p (fun _ => rfl)
    simp only [ite_true] at n
    exact ⟨v,(prev v m).1,by
      rw [(prev v m).2,(inside_iff.mp m).2 _ (has.mp q).1,ite_self]; exact n⟩
  · obtain ⟨v,m,n⟩ := a j q j q (fun _ => rfl)
    simp only [ite_true] at n
    have ne : i ≠ j := fun g => (has.mp p).1 (g ▸ q)
    exact ⟨v,(prev v m).1,by
      rw [(prev v m).2,(inside_iff.mp m).2 _ (has.mp p).1,ite_eq_right ne]; exact Ne.symm n⟩
  have t := distinct md low p q eq
  exact ⟨d,inside_iff.mpr ⟨md,covered _ _⟩,by rw [ite_eq_left t]; exact (has.mp p).2⟩

theorem Reached.yields (a : Reached e D s) (cap : NoThird h)
    (act : Active h)
    (ort : ∀ z (d : D) y, tri (h z) d.val (c y) = 0)
    {B : Finset I} {y : M} (sub : B ⊆ s) (n : B.Nonempty)
    (eval : ∀ i ∈ s, e.back c y i = 1 ↔ i ∈ B) :
    ∃ i ∈ B, ∃ j ∈ B, ¬ Same h i j := by
  by_contra! same
  obtain ⟨i,mi⟩ := n
  have eq (i j) (m : i ∈ B) (n : j ∈ B) : Same h i j := same i m j n
  have witness : ∃ j ∈ B, ∀ k ∈ B, k = i ∨ k = j := by
    by_cases p : ∃ j ∈ B, j ≠ i
    · obtain ⟨j,mj,ne⟩ := p
      refine ⟨j,mj,fun k mk => or_iff_not_imp_left.mpr ?_⟩
      exact fun h => cap i k j (eq i k mi mk) (eq i j mi mj) (Ne.symm h) (Ne.symm ne)
    push Not at p
    exact ⟨i,mi,fun k mk => .inl (p k mk)⟩
  obtain ⟨j,mj,all⟩ := witness
  obtain ⟨d,md,neq⟩ := a i (sub mi) j (sub mj) (eq i j mi mj)
  obtain ⟨x,nx⟩ := act i
  let g (k : I) := h x k * e.f d k * e.back c y k
  have total : ∑ k, g k = 0 := (e.keep _ _ _).trans (ort x ⟨d,(inside_iff.mp md).1⟩ y)
  have part : ∑ k ∈ ({i,j} : Finset I), g k = 0 := by
    rw [← total]
    apply sum_subset (subset_univ _)
    intro k _ n
    by_cases m : k ∈ s
    · have no : k ∉ B := fun u => n (by simpa using all k u)
      simp [g,(binary_scalar _).resolve_right (mt (eval k m).mp no)]
    simp [g,(inside_iff.mp md).2 _ m]
  have xi : g i = e.f d i := by
    unfold g
    rw [(binary_scalar _).resolve_left nx,
      (eval _ (sub mi)).mpr mi,one_mul,mul_one]
  have xj : g j = e.f d j := by
    unfold g
    rw [← eq i j mi mj x,(binary_scalar _).resolve_left nx,
      (eval _ (sub mj)).mpr mj,one_mul,mul_one]
  by_cases ne : i = j
  · rw [ite_eq_left ne] at neq
    rw [← ne,insert_eq_of_mem (mem_singleton_self _),sum_singleton,xi] at part
    exact neq part
  rw [sum_insert (by simp [ne]),sum_singleton,xi,xj] at part
  rw [ite_eq_right ne] at neq
  exact neq (add_right_cancel (part.trans (twice _).symm))
end Change
end

-- TableEleven
/-! Two-dimensional form spaces cannot account for eleven chosen
positions supporting six relations. -/
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)}
  {u v : V} {H G : Space}  {s p q t : Finset I}

variable {h : H →ₗ[F] (I → F)}

variable {D : Submodule F (I → F)} {i j : I}

namespace Change

variable {e f g : Change h} {d v : I → F} {m : ℕ}

theorem eleven_spent (act : Active h) (sep : Separate h (e.back c))
    (ort : ∀ z (d : D) y, tri (h z) d.val (c y) = 0)
    (sz : s.card = 11) (rk : finrank F (e.inside D s) = 6)
    (cap : NoThird h) (reach : Reached e D s)
    (bound : 2 * e.spent c s ≤ 18) :
    e.spent c s ≤ 8 := by
  by_contra! high
  have t := e.budget c s
  have r : readRank (e.back c) s = 2 := by omega
  obtain ⟨B,y,z,sub,n,small,byy,bzz,both⟩ := color_split sep.live sz r
  obtain ⟨R,incl,one,keep⟩ := reps h B
  have g := reach.yields cap act ort sub n byy
  have k : 2 ≤ R.card := by
    obtain ⟨i,mi,j,mj,ne⟩ := g
    obtain ⟨a,ma,p⟩ := keep i mi
    obtain ⟨b,mb,q⟩ := keep j mj
    by_contra! x
    have e := card_le_one.mp (show R.card ≤ 1 by omega) a ma b mb
    subst b
    exact ne fun u => (p u).trans (q u).symm
  have fresh := rest_fresh sep cap keep byy bzz both
  have x := rest_bound sep sub incl keep byy bzz both
  have p := mixed_size e s ort y z
  have a := fresh.count act
  have b := one.count act
  have size := card_sdiff_of_subset (incl.trans sub)
  have lim := card_le_card incl
  have hr : 2 ≤ readRank h R := by
    by_contra! lo
    have := Nat.pow_le_pow_right (by decide : 0 < 2) (show readRank h R ≤ 1 by omega)
    omega
  have hs : 3 ≤ readRank h (s \ R) := by
    by_contra! lo
    have := Nat.pow_le_pow_right (by decide : 0 < 2) (show readRank h (s \ R) ≤ 2 by omega)
    omega
  rw [show readRank h R = 2 by omega] at b
  rw [show readRank h (s \ R) = 3 by omega] at a
  omega
end Change
end

-- TableFourteenSeven
/-! The exact fourteen-seven split costs eight. -/
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)}
  {u v : V} {H G : Space}  {s p q t : Finset I}

variable {h : H →ₗ[F] (I → F)}

variable {D : Submodule F (I → F)} {i j : I}

namespace Change

variable {e f g : Change h} {d v : I → F} {m : ℕ}

namespace Pattern
variable {r : Finset I} (P : Pattern h e D s t m p q r)
include P

theorem fourteen_seven (act : Active h) (ort : ∀ z (d : D) y, tri (h z) d.val (b y) = 0)
    (len : m = 7) : e.spent b s + 8 ≤ e.spent b t := by
  have a := P.price ort
  have b' := P.rotate.price ort
  have c := P.rotate.rotate.price ort
  obtain ⟨x,u⟩ := P.ranks act
  obtain ⟨y,v⟩ := P.rotate.ranks act
  obtain ⟨z,w⟩ := P.rotate.rotate.ranks act
  rw [len] at x y z u v w
  have xp : 3 ≤ readRank h p := (Nat.log2_lt (by decide : 7 ≠ 0)).mpr x
  have yp : 3 ≤ readRank h q := (Nat.log2_lt (by decide : 7 ≠ 0)).mpr y
  have zp : 3 ≤ readRank h r := (Nat.log2_lt (by decide : 7 ≠ 0)).mpr z
  have up : 4 ≤ readRank h (p ∪ q) := (Nat.log2_lt (by decide : 14 ≠ 0)).mpr u
  have vp : 4 ≤ readRank h (q ∪ r) := (Nat.log2_lt (by decide : 14 ≠ 0)).mpr v
  have wp : 4 ≤ readRank h (r ∪ p) := (Nat.log2_lt (by decide : 14 ≠ 0)).mpr w
  by_contra! small
  have := P.fresh.separated act P.ab
    (by rw [P.a,len,show readRank h p = 3 by omega]; decide)
    (by rw [P.b,len,show readRank h q = 3 by omega]; decide)
  omega

end Pattern

end Change

namespace Test
open Change

abbrev Guard := ℕ → ℕ → ℕ → ℕ → ℕ → Bool

def lateCost (t : Test) (k r u p v : ℕ) :=
  if u = 14 ∧ v = 7 then max (p+8) (r+t.fee k v) else t.newCost k r u p v

def late (t : Test) (g : Guard) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, q, r, u, p, _, n =>
    !(t.cheap 0 q r) || g 0 q r u p || decide (q < n) || t.exit q r
  | k+1, q, r, u, p, m, n =>
    !(t.cheap (k+1) q r) || g (k+1) q r u p ||
      (List.range (t.positions+1-q-m)).all fun i =>
        let v := m + i
        t.late g k (q+v) (t.lateCost k r u p v) v r ((v+1)/2) (required k q v n)

theorem late_step {t : Test} {g : Guard} {k q r u p m n : ℕ}
    (ck : t.late g (k+1) q r u p m n = true)
    (good : t.cheap (k+1) q r = true) (ng : g (k+1) q r u p ≠ true)
    (v : ℕ) (lo : m ≤ v) (hi : q+v ≤ t.positions) :
    t.late g k (q+v) (t.lateCost k r u p v) v r ((v+1)/2) (required k q v n) = true := by
  rw [late,good,Bool.not_true,Bool.false_or,Bool.eq_false_iff.mpr ng,Bool.false_or,
    List.all_eq_true] at ck
  have use := ck (v-m) (List.mem_range.mpr (by omega))
  rw [Nat.add_sub_of_le lo] at use
  exact use

end Test
end

-- TableLate
/-! Allow the last two rows to discard an impossible prefix,
recording detection of all selected columns. -/
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)}
  {u v : V} {H G : Space}  {s p q t : Finset I}

variable {h : H →ₗ[F] (I → F)}

variable {D : Submodule F (I → F)} {i j : I}

namespace Run
open Change
variable {t : Test} (f : Run t h b D) {e : Change h} {d : I → F} {k u p r : ℕ}
include f

theorem late_pay (k : ℕ) (md : d ∈ D) (low : LowerStep e D s (hit s (e.f d)).card)
    (nz : ¬ onSet s (e.f d)) (pay : r ≤ e.spent b s) (prev : History e D b s u p) :
    t.lateCost k r u p (hit s (e.f d)).card ≤ e.spent b (s ∪ hit s (e.f d)) := by
  have mul : t.fee k (hit s (e.f d)).card ≤ readRank h (hit s (e.f d)) :=
    max_le ((Nat.log2_lt (grows.mpr nz).ne').mpr (patch_log f.act md low)) (f.high _ k)
  have use := (Nat.add_le_add pay mul).trans (patch f.ort e md s)
  unfold Test.lateCost
  split
  · rename_i h
    obtain ⟨rfl,a⟩ := h
    obtain ⟨A,_,cost,q,r,t,l⟩ := prev.use md a (by decide) rfl
    exact max_le ((Nat.add_le_add_right cost _).trans (l.fourteen_seven f.act f.ort rfl)) use
  exact f.next_pay k md low nz pay prev

def Blocked (t : Test) (h : H →ₗ[F] (I → F)) (b : M →ₗ[F] (I → F))
    (D : Submodule F (I → F)) (stop : Test.Guard) : Prop :=
  ∀ (e : Change h) (s : Finset I) (k r u p : ℕ),
    finrank F (e.inside D s) + k = t.relations →
    r ≤ e.spent b s → History e D b s u p → Reached e D s → stop k s.card r u p ≠ true

variable {stop : Test.Guard}

theorem late_walk (guard : Blocked t h b D stop) (k : ℕ) (e : Change h) (s : Finset I) (r u p m n : ℕ)
    (count : finrank F (e.inside D s) + k = finrank F D) (pay : r ≤ e.spent b s)
    (prev : History e D b s u p) (need : Need e D s n) (req : LowerStep e D s m)
    (re : Reached e D s)
    (ck : t.late stop k s.card r u p m n = true) : False := by
  induction k generalizing e s r u p m n with
  | zero =>
    have val := f.valid count pay
    have len := need.done count
    have ng := guard _ _ _ _ _ _ (count.trans f.rk) pay prev re
    rw [Test.late,val,Bool.not_true,Bool.false_or,Bool.eq_false_iff.mpr ng,Bool.false_or,decide_eq_false (not_lt.mpr len),Bool.false_or] at ck
    exact f.done e s r pay (count.trans f.rk) ck
  | succ k ih =>
    obtain ⟨g,hg,d,md,nz,low⟩ := pick (e:=e) (s:=s) (D:=D) (by omega)
    have cnt : finrank F (g.inside D s) + (k+1) = finrank F D := by rwa [hg.inside]
    have amount : r ≤ g.spent b s := by rwa [hg.cost]
    let T := hit s (g.f d)
    have next : finrank F (g.inside D (s ∪ T)) + k = finrank F D := by
      have eq := increase md nz low
      unfold T
      omega
    have charge := f.late_pay k md low nz amount (prev.move hg)
    have eq : (s ∪ T).card = s.card + T.card := card_union_of_disjoint (hit_disjoint _ _)
    have high := card_le_univ (s ∪ T)
    rw [f.len,eq] at high
    refine ih g (s ∪ T) _ T.card r ((T.card+1)/2) (required k s.card T.card n)
      next charge (fun _ => ⟨s,d,md,low,rfl,rfl,amount⟩)
      (need.next hg low cnt subset_union_left) (residual md low) (re.next hg md low) ?_
    rw [eq]
    exact Test.late_step ck (f.valid count pay)
      (guard _ _ _ _ _ _ (count.trans f.rk) pay prev re) T.card (req _ hg _ md nz) high

theorem late {m : ℕ} (guard : Blocked t h b D stop) (start : LowerStep (Change.start h) D ∅ m)
    (checked : t.late stop t.relations 0 0 0 0 m 0 = true) : False := by
  apply f.late_walk guard t.relations (Change.start h) ∅ 0 0 0 m 0 _ (Nat.zero_le _)
    (fun m => by omega) (fun _ _ _ _ _ => Nat.zero_le _) start
    (fun i m => (notMem_empty _ m).elim)
    (by rw [card_empty]; exact checked)
  have bot : (Change.start h).inside D ∅ = ⊥ := by
    apply le_bot_iff.mp
    intro x m
    exact show x = 0 from funext fun i => (inside_iff.mp m).2 i (notMem_empty _)
  rw [bot,finrank_bot,zero_add,f.rk]

end Run
end

-- TableLateChecks
/-! The outstanding rows of the final numerical table. -/
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)}
  {u v : V} {H G : Space}  {s p q t : Finset I}

variable {h : H →ₗ[F] (I → F)}

variable {D : Submodule F (I → F)} {i j : I}

def p27 : Test := ⟨27,6,16,1,fun _ _ => 0, fun q r => decide (q ≤ 20 ∧ 11 ≤ r ∨ q ≤ 16 ∧ 10 ≤ r)⟩
def p29 : Test := ⟨29,6,15,0,fun _ _ => 0, fun q r => decide (q ≤ 28 ∧ 14 ≤ r ∨ q ≤ 22 ∧ 13 ≤ r ∨ q ≤ 18 ∧ 12 ≤ r)⟩
def guard27 : Test.Guard := fun k q r _ _ =>
  decide (k = 1 ∧ q = 8 ∧ 7 ≤ r ∨ k = 0 ∧ q = 11 ∧ 9 ≤ r)
def guard29 : Test.Guard := fun k q _ u p =>
  decide (k = 0 ∧ q = 29 ∧ u = 14 ∧ 10 ≤ p)

set_option maxHeartbeats 2200000

theorem check_p27 : p27.late guard27 6 0 0 0 0 3 0 = true := by decide +kernel
theorem check_p29 : p29.late guard29 6 0 0 0 0 7 0 = true := by decide +kernel
end

-- TableTwentySeven
/-! The two guarded boundaries at length twenty-seven and the
case of a seventh relation. -/
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)}
  {u v : V} {H G : Space}  {s p q t : Finset I}

variable {h : H →ₗ[F] (I → F)}

variable {D : Submodule F (I → F)} {i j : I}

namespace Change

variable {e f g : Change h} {d v : I → F} {m : ℕ}

theorem no_six (run : Run p27 h c (rules h c))
    (maxTwo : NoThird h)
    (cap : ∀ (g : Change h) (t : Finset I), t.card ≤ 2 →
      6 + finrank F (g.inside (rules h c) t) ≤ finrank F (rules h c)) : False := by
  have dim : finrank F (rules h c) = 6 := run.rk
  refine run.late (stop:=guard27) ?_ (rule_start _ cap dim) check_p27
  intro e s k r u p num pay _ re g
  change finrank F (e.inside (rules h c) s) + k = 6 at num
  have sep := separated (c:=c) e (fun t l => by have := cap e t l; omega)
  rcases of_decide_eq_true g with ⟨rfl,sz,hi⟩|⟨rfl,sz,hi⟩
  · have := eight_spent run.act sep run.ort sz (by omega)
    omega
  have lim := run.bound e s
  change _ ≤ _ + 1 at lim
  have := eleven_spent run.act sep run.ort sz (by omega) maxTwo re (by omega)
  omega

end Change

variable {ξ : Level} {e : Exact a b c}

namespace Board
variable (f : Board post24 a b c H s)
include f

theorem twentyseven (d : finrank F H = 5) (hi : height H = 4)
    (n : s.card = 27) (copy : Multiplicity a H s 2)
    (cost : Cost H 20) (lo : finrank F (away b s) ≤ 2) : False := by
  let D := rules (front a H s) ((readAt s).comp c)
  have upper : 20 + finrank F D ≤ s.card := f.rules_bound cost
  have lb : finrank F (echoes b H s) ≤ finrank F D := Submodule.finrank_mono f.echo_rules
  have lt := f.dim
  have cap : ∀ (g : Change (front a H s)) (T : Finset s), T.card ≤ 2 →
      6 + finrank F (g.inside D T) ≤ finrank F D :=
    fun g T => f.inside_limit f.echo_rules g T (by decide) copy n
  by_cases dim : finrank F D = 7
  · have run := f.all_rules (t:=m27) cost n D le_rfl dim hi (by decide) (by
      change s.card ≤ 20 + 7 + 0; omega) (fun _ _ => Nat.zero_le _) (by intros; exact Bool.false_ne_true)
    exact Change.seven_rules run cap
  have sz : finrank F D = 6 := by omega
  have run := f.all_rules (t:=p27) cost n D le_rfl sz hi (by decide) (by
    change s.card ≤ 20 + 6 + 1; omega) (fun _ _ => Nat.zero_le _) (by
      intro e S t high _ out
      change decide (S.card ≤ 20 ∧ 11 ≤ t ∨ S.card ≤ 16 ∧ 10 ≤ t) = true at out
      rcases of_decide_eq_true out with ⟨l,big⟩|⟨l,big⟩
      · have := f.tight_four (δ:=0) copy e S (by omega) (by omega) (by omega)
          d.ge (by omega) (.inl l)
        omega
      have := f.ten_left d hi n copy e S (by omega)
      omega)
  exact Change.no_six run (Change.two_copies copy) cap
end Board
end

-- TablePost27
/-! All five-dimensional spaces now require twenty-eight positions. -/
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)}
  {u v : V} {H G : Space}  {s p q t : Finset I}

variable {h : H →ₗ[F] (I → F)}

variable {D : Submodule F (I → F)} {i j : I}

variable {ξ : Level} {e : Exact a b c}

namespace Board
variable (f : Board post24 a b c H s)
include f

theorem no_five (d : finrank F H = 5) (m : 26 ≤ s.card) (hi : s.card ≤ 27) : False := by
  obtain ⟨lb,lc⟩ := neighbour_caps f.eq f.fits
  rw [f.width] at lb
  have n := f.n
  have cap : sᶜ.card ≤ 16 := by rw [card_compl]; omega
  have use := f.data.2.1.layer _ _ (off_fit b s) (.inr (by omega))
  have bound : finrank F (away b s) ≤ 2 := by
    simp only [post24,Level.allows] at use
    omega
  have ht := (rectangle H).trans (Nat.mul_le_mul_right _ f.width.le)
  obtain ⟨k,p,r⟩ := flipped_rate (H:=H) (by omega) f.width (by omega)
  have bill := actual_cost f.eq p f.actual
  rw [f.width] at bill
  unfold Rate at r
  have copy : Multiplicity a H s 2 := f.copies (by
    simp only [post24,Level.allows]; intros; omega)
  by_cases h : height H = 4
  · by_cases sz : s.card = 27
    · exact f.twentyseven d h sz copy (weak p (by omega)) bound
    have z := (rectangle (away c s)).trans
      (Nat.mul_le_mul (show Costing.width (away c s) ≤ 0 by omega) (Eighteen.area _).2)
    have start := f.start (m:=2)
      (by simp only [post24,Level.allows]; intros; omega)
      (by simp only [post24,Level.allows]; intros; omega)
    have run := f.run (t:=m26) p (show s.card = 26 by omega)
      (by change _ + 6 = 8; omega) (by change _ + 16 ≤ 16; omega)
      (by change _ ≤ k+6+16+0; omega)
      (fun _ _ => Nat.zero_le _) (by intros; exact Bool.false_ne_true)
    exact run.refined start check_m26
  have z : finrank F (away c s) ≤ 1 := by
    by_contra! high
    have := thin_two f.data.2.2.plane (off_fit c s) (by omega) high
    omega
  have sz : s.card = 27 := by omega
  have run := f.run (t:=n27) p sz (by change _ + 6 = 8; omega)
    (by change _ + 15 ≤ 16; omega) (by change _ ≤ k+6+16+0; omega)
    (fun _ _ => Nat.zero_le _) (by
      intro e S t high _ out
      change decide (S.card ≤ 20 ∧ 12 ≤ t) = true at out
      obtain ⟨l,t⟩ := of_decide_eq_true out
      have := f.tight_four (δ:=0) copy e S (by omega) (by omega) (by omega)
        d.ge (by omega) (.inl l)
      omega)
  have lim : ∀ (g : Change (front a H s)) (T : Finset s), T.card ≤ 2 →
      6 + finrank F (g.inside (echoes b H s) T) ≤ finrank F (echoes b H s) :=
    fun g T => f.inside_limit le_rfl g T (by decide) copy sz
  exact run.refined (Change.rule_start _ lim run.rk) check_n27

end Board

def post27 : Level := ⟨20,25,28,29,31,33⟩

theorem no27 : Across.Row I post24 5 28 := by
  intro a b c e H s fit w d
  by_contra! small
  obtain ⟨p,sub,f⟩ := e.setup fit w (by omega) (.inl d.ge)
  have l := e.data.1.layer _ _ f.fits (.inl w)
  simp only [Level.allows,post24] at l
  have := card_le_card sub
  exact f.no_five d (by omega) (by omega)
end

-- TableLastFourteen
/-! The six-dimensional final row has distinct labels. Every relation
is therefore supported on at least two positions, and a last patch
of length fourteen would leave a ruling plane on fifteen positions. -/
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)}
  {u v : V} {H G : Space}  {s p q t : Finset I}

variable {h : H →ₗ[F] (I → F)}

variable {D : Submodule F (I → F)} {i j : I}

namespace Change

variable {e f g : Change h} {d v : I → F} {m : ℕ}

theorem start_two (unique : ∀ i j, Same h i j → i = j) (act : Active h)
    (live : ∀ i, ∃ y, c y i ≠ 0)
    (ort : ∀ z (d : D) y, tri (h z) d.val (c y) = 0) :
    LowerStep (start h) D ∅ 2 := by
  intro g _ d md nz
  by_contra! small
  have := grows.mpr nz
  obtain ⟨i,m⟩ := card_eq_one.mp (show (hit ∅ (g.f d)).card = 1 by omega)
  have p := (has.mp (show i ∈ hit ∅ (g.f d) by rw [m]; simp)).2
  obtain ⟨z,az⟩ := act i
  obtain ⟨y,cy⟩ := live i
  obtain ⟨j,eq,non⟩ := g.right _ _ cy
  have q : g.g (c y) i ≠ 0 := unique _ _ eq ▸ non
  have total : tri (h z) (g.f d) (g.g (c y)) = 0 := (g.keep _ _ _).trans (ort _ ⟨d,md⟩ _)
  unfold tri at total
  rw [sum_eq_single i] at total
  · exact (mul_ne_zero (mul_ne_zero az p) q) total
  · intro j _ ne
    have v : g.f d j = 0 := by
      by_contra n
      have r := has.mpr (show j ∉ (∅ : Finset I) ∧ g.f d j ≠ 0 from ⟨notMem_empty _,n⟩)
      rw [m] at r
      exact ne (mem_singleton.mp r)
    rw [v,mul_zero,zero_mul]
  simp

theorem last_fourteen (rep : Formula H h a c)
    (ort : ∀ z (d : D) y, tri (h z) d.val (c y) = 0)
    (num : Fintype.card I = 29) (dim : finrank F H = 6)
    (rank : 15 ≤ finrank F c.range) (len : s.card = 29)
    (his : History e D c s 14 m) (large : 10 ≤ m) :
    ∃ T : Finset I, T.card = 14 ∧ 2 ≤ finrank F (tail h T) ∧ height (tail h T) ≤ 1 := by
  obtain ⟨A,d,md,_,sz,eq,pay⟩ := his (by decide)
  let T := hit A (e.f d)
  have dis : Disjoint A T := hit_disjoint _ _
  have l := card_union_of_disjoint dis
  have sz' : T.card = 14 := sz
  have t : A ∪ T = s := eq
  rw [t] at l
  have sub : T ⊆ Aᶜ := fun i m => mem_compl.mpr fun x => disjoint_left.mp dis x m
  have g := eq_of_subset_of_card_le sub (by rw [card_compl]; omega)
  have u := patch ort e md A
  change _ + readRank h T ≤ e.spent c (A ∪ T) at u
  have := e.spent_room c (A ∪ T)
  have := tail_size h T
  have v := e.spare rep A
  rw [← g] at v
  exact ⟨T,sz',by omega,by omega⟩
end Change
end

-- TableFinalDrop
/-! At six dimensions the leftover positions fail the compression
bound in every surviving branch except the guarded last patch. -/
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)}
  {u v : V} {H G : Space}  {s p q t : Finset I}

variable {h : H →ₗ[F] (I → F)}

variable {D : Submodule F (I → F)} {i j : I}

variable {ξ : Level} {e : Exact a b c}

namespace Board
variable (f : Board post27 a b c H s)
include f

theorem stop29 (d : finrank F H = 6) (n : s.card = 29)
    (hi : 3 ≤ height H) (mult : Multiplicity a H s 1)
    (e : Change (front a H s)) (S : Finset s) (r : ℕ)
    (pay : r ≤ e.spent ((readAt s).comp c) S)
    (alt : (height H = 3 ∧ S.card ≤ 28 ∧ 14 ≤ r) ∨
      S.card ≤ 22 ∧ 13 ≤ r ∨ S.card ≤ 18 ∧ 12 ≤ r) : False := by
  have ht := (Eighteen.area H).2
  rcases alt with ⟨t,l,p⟩|⟨l,p⟩|⟨l,p⟩
  · have := f.tight_general (δ:=0) mult e S (by omega) hi (by omega)
    rw [t,d] at this
    norm_num at this
    omega
  · have := f.tight_four (δ:=4-height H) mult e S (by omega) hi (by omega)
      (by omega) (by omega) (.inr d.ge)
    omega
  obtain ⟨L,P,u,_,_,le,eq,p,q,k,c,_⟩ := f.remaining_data (δ:=5-height H)
    mult e S (by omega) hi (by omega)
  have a : u ≤ 3 := by omega
  have := Nat.pow_le_pow_right (by decide : 0 < 2) a
  omega

theorem guard_last (d : finrank F H = 6) (n : s.card = 29)
    (run : Run p29 (front a H s) ((readAt s).comp c) (echoes b H s)) :
    Run.Blocked p29 (front a H s) ((readAt s).comp c) (echoes b H s) guard29 := by
  intro e S k r u p _ _ prev _ hit
  obtain ⟨_,sz,rfl,len⟩ := of_decide_eq_true hit
  obtain ⟨T,l,da,db⟩ := Change.last_fourteen f.form f.ort
    ((Fintype.card_coe _).trans n) d run.cnt sz prev len
  have bound := thin_two f.data.1.flip.plane (fits_flip (f.tail_fit T)) db
    (by rw [dim_rev]; exact da)
  have sub : original a H s T ⊆ s := by
    intro i m
    obtain ⟨j,_,rfl⟩ := mem_image.mp m
    exact j.property
  rw [card_sdiff_of_subset sub] at bound
  have cap : Multiplicity a H s 1 := f.copies (by
    simp only [post27,Level.allows]; intros; omega)
  have := (original_size T cap).1
  omega
end Board
end

-- TableTwentyNine
/-! The last improvement of the six-dimensional row. -/
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)}
  {u v : V} {H G : Space}  {s p q t : Finset I}

variable {h : H →ₗ[F] (I → F)}

variable {D : Submodule F (I → F)} {i j : I}

variable {ξ : Level} {e : Exact a b c}

namespace Board
variable (f : Board post27 a b c H s)
include f

theorem no_six (d : finrank F H = 6) (m : s.card = 29)
    (ind : IndependentPairs b c) : False := by
  obtain ⟨lb,lc⟩ := neighbour_caps f.eq f.fits
  rw [f.width] at lb
  have n := f.n
  have cap : sᶜ.card ≤ 13 := by rw [card_compl]; omega
  have use := f.data.2.1.layer _ _ (off_fit b s) (.inr (by omega))
  have bound : finrank F (away b s) ≤ 2 := by
    simp only [post27,Level.allows] at use
    omega
  have ht := (rectangle H).trans (Nat.mul_le_mul_right _ f.width.le)
  have h : 3 ≤ height H := by omega
  obtain ⟨k,p,r⟩ := flipped_rate (H:=H) (by omega) f.width (by omega)
  have bill := actual_cost f.eq p f.actual
  rw [f.width] at bill
  unfold Rate at r
  have small : ∀ d l, finrank F H ≤ d+1 → post27.allows d l → s.card ≤ l+1 := by
    simp only [post27,Level.allows]; intros; omega
  have copy : Multiplicity a H s 1 := f.copies small
  have first (dim : finrank F (away b s) = 2) :
      Change.LowerStep (Change.start (front a H s)) (echoes b H s) ∅ 7 :=
    f.start small (by simp only [post27,Level.allows]; intros; omega)
  by_cases high : height H = 4
  · have z := (rectangle (away c s)).trans
      (Nat.mul_le_mul (show Costing.width (away c s) ≤ 0 by omega) (Eighteen.area _).2)
    have exit (e : Change (front a H s)) (S : Finset s) (r : ℕ)
        (pay : r ≤ e.spent ((readAt s).comp c) S) :
        m29.exit S.card r ≠ true :=
      fun out => f.stop29 d m h copy e S r pay (.inr (of_decide_eq_true out))
    by_cases dim : finrank F (away b s) = 2
    · have run := f.run (t:=n29) p m (by rw [dim]; rfl) (by change _ + 16 ≤ 16; omega)
        (by change _ ≤ k+6+16+1; omega) (fun _ _ => Nat.zero_le _)
        (fun e S r pay _ => exit e S r pay)
      exact run.refined (first dim) check_n29
    have run := f.run (t:=m29) p m (by change _ + 7 = 8; omega)
      (by change _ + 16 ≤ 16; omega) (by change _ ≤ k+7+16+0; omega)
      (fun _ _ => Nat.zero_le _) (fun e S r pay _ => exit e S r pay)
    have two := Change.start_two (fun _ _ => f.one small) f.act
      (fun i => ((ind.read s).live i).2) f.ort
    exact run.refined two check_m29
  have z : finrank F (away c s) ≤ 1 := by
    by_contra! high
    have := thin_two f.data.2.2.plane (off_fit c s) (by omega) high
    omega
  have run := f.run (t:=p29) p m (by change _ + 6 = 8; omega)
    (by change _ + 15 ≤ 16; omega) (by change _ ≤ k+6+16+0; omega)
    (fun _ _ => Nat.zero_le _) (by
      intro e S t high _ out
      change decide (S.card ≤ 28 ∧ 14 ≤ t ∨ S.card ≤ 22 ∧ 13 ≤ t ∨ S.card ≤ 18 ∧ 12 ≤ t) = true at out
      apply f.stop29 d m h copy e S t high
      rcases of_decide_eq_true out with l|l
      · exact .inl ⟨by omega,l⟩
      exact .inr l)
  exact run.late (f.guard_last d m run) (first (by omega)) check_p29

end Board

theorem no29 : Across.Row I post27 6 30 := by
  intro a b c e H s fit w d
  by_contra! small
  obtain ⟨p,sub,f⟩ := e.setup fit w (by omega) (.inl (by omega))
  have l := e.data.1.layer _ _ f.fits (.inl w)
  simp only [Level.allows,post27] at l
  have := card_le_card sub
  exact f.no_six d (by omega) e.bc
end

-- TableComplete
/-! The full support table, requiring only the initial bounds on
ruling planes and triples, together with independence of each pair. -/
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)}
  {u v : V} {H G : Space}  {s p q t : Finset I}

variable {h : H →ₗ[F] (I → F)}

variable {D : Submodule F (I → F)} {i j : I}

def finished : Level := ⟨20,25,28,30,31,33⟩

theorem complete (e : Exact a b c) (n : Fintype.card I ≤ 42)
    (ab : IndependentPairs a b) (bc : IndependentPairs b c) (ca : IndependentPairs c a)
    (pa : Start18 a) (pb : Start18 b) (pc : Start18 c) :
    Across finished a b c := by
  have previous : Across post27 a b c :=
    (table24 e n ab bc ca pa pb pc).push no27
      (by simp only [Level.allows,post27,post24]; intros; omega)
  exact previous.push no29 (by simp only [Level.allows,finished,post27]; intros; omega)

omit [Fintype I] in
theorem Data.table (p : Data finished a) : Table a := by
  intro H s fit h
  have lower := p.layer H s fit (.inr h)
  simp only [Level.allows,finished] at lower
  generalize finrank F H = d at lower ⊢
  have bound := lower.1
  interval_cases d <;> simp only [floorD] <;> omega

omit [Fintype I] in
theorem Data.starter (p : Data finished a) : Starter a :=
  ⟨p.plane,p.full,p.table,p.flip.table⟩

theorem starters (e : Exact a b c) (n : Fintype.card I ≤ 42)
    (ab : IndependentPairs a b) (bc : IndependentPairs b c) (ca : IndependentPairs c a)
    (pa : Start18 a) (pb : Start18 b) (pc : Start18 c) :
    Starter a ∧ Starter b ∧ Starter c := by
  obtain ⟨ra,rb,rc⟩ := (complete e n ab bc ca pa pb pc).data
  exact ⟨ra.starter,rb.starter,rc.starter⟩
end

end Audit43.Binary.Eight.Early.TableProof
end

-- RankFromRulings
/-! Only a plane and a triple in one orientation of the middle slot are required. -/
noncomputable section
namespace Audit43.Binary.Eight.Global
open Module Expansion Costing Twenty Nineteen Eighteen TwentyOne TwentyTwo TwentyThree Square Fixed
open scoped Classical
open Geo RowEnd Coverage Light Early

def RulingBounds : Prop :=
  ∀ (I : Type) [Fintype I] (a b c : M →ₗ[F] (I → F)), Exact a b c →
    Fintype.card I ≤ 42 → Shortest (Fintype.card I) →
      ∀ u : V, u ≠ 0 → Lower (b.comp (ruling u)) 2 18 ∧ Lower (b.comp (ruling u)) 3 23

theorem starts_of_rulings (h : RulingBounds) {I : Type} [Fintype I]
    {a b c : M →ₗ[F] (I → F)} (e : Exact a b c)
    (n : Fintype.card I ≤ 42) (least : Shortest (Fintype.card I)) : Start18 b := by
  intro u hu
  refine ⟨h I _ _ _ e n least u hu,?_⟩
  rw [← flip_row]
  exact h I _ _ _ e.reverse n least u hu

theorem supports_of_rulings (h : RulingBounds) : Supports := by
  intro I inst a b c e n least
  have sa := starts_of_rulings h e.cycle.cycle n least
  have sb := starts_of_rulings h e n least
  have sc := starts_of_rulings h e.cycle n least
  have p := shortest_cost least
  have s := TableProof.starters e n (necessary_pairs (entire e) p)
    (necessary_pairs (entire e.cycle) p) (necessary_pairs (entire e.cycle.cycle) p) sa sb sc
  exact ⟨sa,s.1.table⟩

theorem rank43_of_rulings (h : RulingBounds) : Shortest 43 :=
  rank43_of_supports (supports_of_rulings h)

end Audit43.Binary.Eight.Global
end
