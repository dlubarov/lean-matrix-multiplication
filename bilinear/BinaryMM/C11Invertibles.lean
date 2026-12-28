import BinaryMM.C10Rectangles

/-!
# 11. Incidence bounds for invertible matrices
-/

set_option autoImplicit false

noncomputable section
namespace Audit43.Binary.Eight.InvPair
open Module Expansion Costing Twenty Nineteen Eighteen TwentyOne TwentyTwo TwentyThree Square
open scoped Classical
open Block Fixed

-- InvPairFour
/-! A direct obstruction to four invertibles on 22 positions, using the seven weights of a triple. -/
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)}
    {u v t : V} {D E : Finset M} {x y z w : M} {s : Finset I}

variable (g : Window a b c u v t D)
include g

theorem two_heavy (xy : x ≠ y)
    (wx : 18 ≤ weight c x) (wy : 18 ≤ weight c y)
    (sx : onSet s (c x)) (sy : onSet s (c y)) (cap : s.card ≤ 22) :
    weight c x = 18 ∧ weight c y = 18 ∧ weight c (x+y) ≤ 8 := by
  have k := pair_hits sx sy
  have h := weight_low g.setup.low ((Square.add_zero_iff _ _).not.mpr xy)
  exact ⟨by omega,by omega,by omega⟩

theorem no_three_heavy (mx : x ∈ D) (my : y ∈ D) (mz : z ∈ D)
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (sx : onSet s (c x)) (sy : onSet s (c y)) (sz : onSet s (c z)) (cap : s.card ≤ 22)
    (wx : 18 ≤ weight c x) (wy : 18 ≤ weight c y) : weight c z ≤ 17 := by
  by_contra! wz
  have p := (two_heavy g xy wx wy sx sy cap).2.2
  have q := (two_heavy g xz wx wz sx sz cap).2.2
  have r := (two_heavy g yz wy wz sy sz cap).2.2
  have px := (g.tests x mx).1
  have py := (g.tests y my).1
  have pz := (g.tests z mz).1
  have h : x+y+(x+z) = y+z := by
    rw [add_add_add_comm,twice,zero_add]
  apply no_light g.setup ((neighbour b c u v).add_mem px py) ((neighbour b c u v).add_mem px pz)
    ((Square.add_zero_iff _ _).not.mpr xy) ((Square.add_zero_iff _ _).not.mpr xz) _ p q
  · rw [h]; exact r
  rw [h]; exact (Square.add_zero_iff _ _).not.mpr yz

theorem high_member (sub : E ⊆ D) (fit : ∀ x ∈ E, onSet s (c x))
    (cap : s.card ≤ 22) (many : 3 ≤ E.card) : ∃ x ∈ E, 18 ≤ weight c x := by
  obtain ⟨T,le,d⟩ := Finset.exists_subset_card_eq many
  obtain ⟨x,y,z,xy,xz,yz,rfl⟩ := Finset.card_eq_three.mp d
  have ex : x ∈ E := le (by simp)
  have ey : y ∈ E := le (by simp)
  have ez : z ∈ E := le (by simp)
  have b := (fit_triple g (sub ex) (sub ey) (sub ez) xy xz yz
    (fit _ ex) (fit _ ey) (fit _ ez) cap).2.1
  by_contra! no
  have ix := no _ ex
  have iy := no _ ey
  have iz := no _ ez
  omega

theorem bound22 (sub : E ⊆ D) (fit : ∀ x ∈ E, onSet s (c x)) (cap : s.card ≤ 22) :
    E.card ≤ 3 := by
  by_contra! many
  obtain ⟨x,ex,wx⟩ := high_member g sub fit cap (by omega)
  have dx := Finset.card_erase_add_one ex
  have le := Finset.erase_subset x E
  obtain ⟨y,my,wy⟩ := high_member g (le.trans sub) (fun z n => fit z (le n)) cap (by omega)
  have dy := Finset.card_erase_add_one my
  obtain ⟨T,inc,sz⟩ := Finset.exists_subset_card_eq
    (show 2 ≤ ((E.erase x).erase y).card by omega)
  obtain ⟨z,w,zw,rfl⟩ := Finset.card_eq_two.mp sz
  obtain ⟨yx,ey⟩ := Finset.mem_erase.mp my
  obtain ⟨zy,mz⟩ := Finset.mem_erase.mp (inc (show z ∈ ({z,w} : Finset M) by simp))
  obtain ⟨zx,ez⟩ := Finset.mem_erase.mp mz
  obtain ⟨wy',mw⟩ := Finset.mem_erase.mp (inc (show w ∈ ({z,w} : Finset M) by simp))
  obtain ⟨wx',ew⟩ := Finset.mem_erase.mp mw
  have low₁ := no_three_heavy g (sub ex) (sub ey) (sub ez) yx.symm zx.symm zy.symm
    (fit _ ex) (fit _ ey) (fit _ ez) cap wx wy
  have low₂ := no_three_heavy g (sub ex) (sub ey) (sub ew) yx.symm wx'.symm wy'.symm
    (fit _ ex) (fit _ ey) (fit _ ew) cap wx wy
  obtain ⟨i,j,k⟩ := two_heavy g yx.symm wx wy (fit _ ex) (fit _ ey) cap
  obtain ⟨p,_,q⟩ := fit_triple g (sub ez) (sub ew) (sub ex) zw zx wx'
    (fit _ ez) (fit _ ew) (fit _ ex) cap
  obtain ⟨r,_,l⟩ := fit_triple g (sub ez) (sub ew) (sub ey) zw zy wy'
    (fit _ ez) (fit _ ew) (fit _ ey) cap
  have px := (g.tests x (sub ex)).1
  have py := (g.tests y (sub ey)).1
  have pzw := (neighbour b c u v).add_mem (g.tests z (sub ez)).1 (g.tests w (sub ew)).1
  have h : z+w+x+(z+w+y) = x+y := by rw [add_add_add_comm,twice,zero_add]
  apply no_light g.setup ((neighbour b c u v).add_mem pzw px)
    ((neighbour b c u v).add_mem pzw py) p r _ (by omega) (by omega)
  · rw [h]; exact k
  rw [h]; exact (Square.add_zero_iff _ _).not.mpr yx.symm
end

-- InvPairTriangle
/-! A dependent triple of invertible slices needs at least twenty-four positions. -/
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)}
    {u v t : V} {D E : Finset M} {x y z w : M} {s : Finset I}

theorem slice_weight {H : Space} {h : H →ₗ[F] (I → F)}
    (rep : Formula H h a b) (x : H) : 4 * rk x.val ≤ wt h x := by
  let p := ones h Finset.univ x
  have le : away a p ≤ (pack (lineOf x.val)).range := by
    intro A ha
    apply (ann_iff _ _).mpr
    intro j
    ext k
    rw [← probe,rep]
    apply Finset.sum_eq_zero
    intro i m
    rcases binary_scalar (h x i) with e|e
    · rw [e,zero_mul,zero_mul]
    rw [away_iff.mp ha i (Finset.mem_filter.mpr ⟨m,e⟩),mul_zero,zero_mul]
  have d := dim_cut a p
  have e := annihilator x.val
  have z := Submodule.finrank_mono le
  change 4 * rk x.val ≤ p.card
  omega

theorem triangle_cost {H : Space} (mx : x ∈ H) (my : y ∈ H)
    (rx : rk x = 3) (ry : rk y = 3) (rz : rk (x+y) = 3) : Cost H 18 := by
  intro I inst h a b rep
  let p : H := ⟨x,mx⟩
  let q : H := ⟨y,my⟩
  have r : Formula H h a b := rep
  have k := (hit_pair h p q).2
  have i := slice_weight r p
  have j := slice_weight r q
  have l := slice_weight r (p+q)
  rw [show rk p.val = 3 from rx] at i
  rw [show rk q.val = 3 from ry] at j
  rw [show rk (p+q).val = 3 from rz] at l
  omega

variable (g : Window a b c u v t D)
include g

theorem triangle (mx : x ∈ D) (my : y ∈ D) (sx : onSet s (c x)) (sy : onSet s (c y))
    (cap : s.card ≤ 23) : x+y ∉ D := by
  intro e
  obtain ⟨hx,rx,zx⟩ := g.tests x mx
  obtain ⟨hy,ry,zy⟩ := g.tests y my
  let P := lineOf x ⊔ lineOf y
  have ix : x ∈ P := (show lineOf x ≤ P from le_sup_left) (mem_line _)
  have iy : y ∈ P := (show lineOf y ≤ P from le_sup_right) (mem_line _)
  have d := triangle_cost ix iy rx ry (g.tests _ e).2.1
  have ku : P ≤ (rowAction u).ker :=
    sup_le ((Submodule.span_singleton_le_iff_mem _ _).mpr (LinearMap.mem_ker.mpr (g.setup.kills hx)))
      ((Submodule.span_singleton_le_iff_mem _ _).mpr (LinearMap.mem_ker.mpr (g.setup.kills hy)))
  have kt : t ∈ orth P := by
    apply mem_orth.mpr
    intro z hz
    obtain ⟨p,hp,q,hq,rfl⟩ := Submodule.mem_sup.mp hz
    rw [mv_sum,mem_orth.mp ((null_iff x t).mpr zx) _ hp,
      mem_orth.mp ((null_iff y t).mpr zy) _ hq,add_zero]
  have fit : Fits c P s := by
    intro z hz
    obtain ⟨p,hp,q,hq,rfl⟩ := Submodule.mem_sup.mp hz
    exact on_add (fit_line sx _ hp) (fit_line sy _ hq)
  have big := square_support g.setup.exact g.setup.card g.setup.pa g.setup.pb
    g.point g.setup.row kt ku d (by decide) fit
  omega
end

-- InvPairQuartet
/-! The four cross-pair inequalities and the seven weights on a three-space. -/
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)}
    {u v t : V} {D E : Finset M} {x y z w : M} {s : Finset I}

theorem rectangle_id {x y z w : M} (e : x+y=z+w) :
    x+y+z = w ∧ x+z = y+w ∧ x+w = y+z := by
  have i : x+y+z = w := by rw [e,add_comm z w,add_assoc,twice,add_zero]
  have j : y+w = x+z := by rw [← i,add_comm x y,add_assoc y x z,← add_assoc y y,twice,zero_add]
  have k : x+w = y+z := by rw [← i,add_assoc x y z,← add_assoc x x,twice,zero_add]
  exact ⟨i,j.symm,k⟩

variable (g : Window a b c u v t D)
include g

theorem cross_sum (mx : x ∈ D) (my : y ∈ D) (mz : z ∈ D) (mw : w ∈ D)
    (xz : x ≠ z) (xw : x ≠ w) (yz : y ≠ z) (yw : y ≠ w)
    (sx : onSet s (c x)) (sy : onSet s (c y)) (sz : onSet s (c z))
    (e : x+y=z+w) : 88 + weight c (x+y) ≤ 4*s.card := by
  obtain ⟨p,q,r⟩ := rectangle_id e
  have a₁ := pair_total g mx mz xz
  have a₂ := pair_total g my mw yw
  have a₃ := pair_total g mx mw xw
  have a₄ := pair_total g my mz yz
  have h := triple_hits sx sy sz
  rw [p] at h
  rw [← q] at a₂
  rw [r] at a₃
  omega

theorem sidon (mx : x ∈ D) (my : y ∈ D) (mz : z ∈ D) (mw : w ∈ D)
    (sx : onSet s (c x)) (sy : onSet s (c y)) (sz : onSet s (c z)) (sw : onSet s (c w))
    (cap : s.card ≤ 24) (ne : x ≠ y) (e : x+y=z+w) : x = z ∨ x = w := by
  by_contra! bad
  obtain ⟨_,q,r⟩ := rectangle_id e
  have yz : y ≠ z := by
    intro h
    apply bad.2
    exact (Square.add_zero_iff x w).mp (by rw [r,h,twice])
  have yw : y ≠ w := by
    intro h
    apply bad.1
    exact (Square.add_zero_iff x z).mp (by rw [q,h,twice])
  have zw : z ≠ w := fun h => ne ((Square.add_zero_iff _ _).mp (by rw [e,h,twice]))
  have p₁ := cross_sum g mx my mz mw bad.1 bad.2 yz yw sx sy sz e
  have p₂ := cross_sum g mx mz my mw ne bad.2 yz.symm zw sx sz sy q
  have p₃ := cross_sum g mx mw my mz ne bad.1 yw.symm zw.symm sx sw sy r
  have px := (g.tests x mx).1
  have py := (g.tests y my).1
  have pz := (g.tests z mz).1
  have h : x+y+(x+z) = x+w := by rw [add_add_add_comm,twice,zero_add,← r]
  apply no_light g.setup ((neighbour b c u v).add_mem px py) ((neighbour b c u v).add_mem px pz)
    ((Square.add_zero_iff _ _).not.mpr ne) ((Square.add_zero_iff _ _).not.mpr bad.1)
    _ (by omega) (by omega)
  · rw [h]; omega
  rw [h]; exact (Square.add_zero_iff _ _).not.mpr bad.2

theorem no_two_triangles (mx : x ∈ D) (my : y ∈ D) (mz : z ∈ D) (mw : w ∈ D)
    (sx : onSet s (c x)) (sy : onSet s (c y)) (sz : onSet s (c z))
    (cap : s.card ≤ 25) (e : x+y=z+w) (m : x+y ∈ D) : x = z ∨ x = w := by
  by_contra! bad
  obtain ⟨_,q,r⟩ := rectangle_id e
  have yz : y ≠ z := by
    intro h
    apply bad.2
    exact (Square.add_zero_iff x w).mp (by rw [r,h,twice])
  have yw : y ≠ w := by
    intro h
    apply bad.1
    exact (Square.add_zero_iff x z).mp (by rw [q,h,twice])
  have z := cross_sum g mx my mz mw bad.1 bad.2 yz yw sx sy sz e
  have l := (g.pointwise m).1
  omega
end

end Audit43.Binary.Eight.InvPair
end

-- InvPairParity
/-! Count full-rank matrices modulo two by replacing their indicator with the number of annihilating evaluations, including zero. -/
noncomputable section
namespace Audit43.Binary.Eight.InvPair
open Module Expansion Costing Twenty Nineteen Eighteen TwentyOne TwentyTwo TwentyThree Square
open scoped Classical

def marked (H : Space) [Fintype H] := Finset.univ.filter fun x : H => rk x.val = 3

variable {H : Space}

theorem ambient_rank (x : H) : xr x = rk x.val := by
  apply le_antisymm (single_width x)
  change rk x.val ≤ _
  rw [← height_line]
  apply height_le
  intro y m v
  rcases on_line m with rfl|rfl
  · have e : mv 0 v = 0 := by ext; simp [mv]
    rw [e]
    exact Submodule.zero_mem _
  exact ⟨⟨evaluate H v,⟨v,rfl⟩⟩,rfl⟩

theorem rank_le (x : H) : rk x.val ≤ width H := by
  rw [← ambient_rank x]
  exact LinearMap.finrank_range_le _

theorem weighted_sum {X Y : Type} [AddCommGroup X] [Module F X] [FiniteDimensional F X]
    [AddCommGroup Y] [Module F Y] [FiniteDimensional F Y] [Fintype X]
    (E : Submodule F (X →ₗ[F] Y)) [Fintype E] (d : finrank F E = 3) (g : X → F)
    (ok : ∀ e : E, (∑ x : X, if x ∈ e.val.ker then g x else 0) = 0) :
    ∑ x ∈ Finset.univ.filter (fun x : X => finrank F (ev E x).range = 3), g x = 0 := by
  have count (x : X) : (∑ e : E, if x ∈ e.val.ker then g x else 0) =
      if finrank F (ev E x).range = 3 then g x else 0 := by
    have sz : (Finset.univ.filter fun e : E => x ∈ e.val.ker).card =
        2 ^ finrank F (ev E x).ker := by
      rw [← cardF (ev E x).ker,Fintype.card_subtype]
      rfl
    rw [← Finset.sum_filter,Finset.sum_const,sz]
    have t := (ev E x).finrank_range_add_finrank_ker
    rw [d] at t
    by_cases full : finrank F (ev E x).range = 3
    · rw [ite_eq_left full,show finrank F (ev E x).ker = 0 by omega,pow_zero,one_smul]
    rw [ite_eq_right full,nsmul_eq_mul,Nat.cast_pow,show ((2:ℕ):F) = 0 from ZMod.natCast_self 2,
      zero_pow (show finrank F (ev E x).ker ≠ 0 by omega),zero_mul]
  rw [Finset.sum_filter]
  simp_rw [← count]
  rw [Finset.sum_comm]
  exact Finset.sum_eq_zero fun e _ => ok e

variable [Fintype H]

theorem read_parity (w : width H ≤ 3) (g : H → F)
    (ok : ∀ e : (evaluate H).range, (∑ x : H, if x ∈ e.val.ker then g x else 0) = 0) :
    ∑ x ∈ marked H, g x = 0 := by
  by_cases d : width H = 3
  · obtain ⟨inst,_⟩ := binary_size (evaluate H).range
    unfold marked
    simp_rw [← ambient_rank]
    exact weighted_sum (evaluate H).range d g ok
  apply Finset.sum_eq_zero
  intro x m
  have r := (Finset.mem_filter.mp m).2
  have b := rank_le x
  omega

omit [Fintype H] in
theorem evaluation_kernel (h : height H ≤ 3) (e : (evaluate H).range) :
    finrank F H ≤ 3 + finrank F e.val.ker := by
  obtain ⟨v,hv⟩ := e.property
  rw [← e.val.finrank_range_add_finrank_ker]
  apply Nat.add_le_add_right
  rw [← hv]
  exact (image_bound H v).trans h

theorem even_card (w : width H ≤ 3) (h : height H ≤ 3) (d : 4 ≤ finrank F H) :
    2 ∣ (marked H).card := by
  have p := read_parity w (fun _ => 1) (fun e => even_space e.val.ker (by
    have := evaluation_kernel h e; omega))
  rw [Finset.sum_const,nsmul_eq_mul,mul_one] at p
  exact (ZMod.natCast_eq_zero_iff _ 2).mp p

theorem even_hits (w : width H ≤ 3) (h : height H ≤ 3) (d : 5 ≤ finrank F H)
    (l : H →ₗ[F] F) : 2 ∣ ((marked H).filter fun x => l x = 1).card := by
  have p := read_parity w l (fun e => balanced_space e.val.ker (by
    have := evaluation_kernel h e; omega) l)
  apply (ZMod.natCast_eq_zero_iff _ 2).mp
  refine Eq.trans ?_ p
  rw [← Finset.sum_boole]
  exact Finset.sum_congr rfl (fun x _ => by rcases binary_scalar (l x) with e|e <;> simp [e])

theorem bias_step (w : width H ≤ 3) (h : height H ≤ 3) (d : 5 ≤ finrank F H)
    (l : H →ₗ[F] F) : bias (marked H) l % 4 = ((marked H).card : ℤ) % 4 := by
  rw [bias_count]
  have p := even_hits w h d l
  omega

end Audit43.Binary.Eight.InvPair
end

noncomputable section
namespace Audit43.Binary.Eight.InvPair
open Module Expansion Costing Twenty Nineteen Eighteen TwentyOne TwentyTwo TwentyThree Square
open scoped Classical
open Block Fixed

-- InvPairCounts
/-! Counting ordered pairs when their sum determines them up to order. -/
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)}
    {u v t : V} {D E : Finset M} {x y z w : M} {s : Finset I}

theorem pair_bound (S T : Finset M)
    (nz : 0 ∉ T)
    (inside : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → x+y ∈ T)
    (unique : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, ∀ w ∈ S,
      x ≠ y → x+y = z+w → x = z ∨ x = w) :
    S.card * (S.card-1) ≤ 2 * T.card := by
  let hit (x z : M) : ℕ := if x+z ∈ S then 1 else 0
  have one (x) (a : x ∈ S) : (∑ z ∈ T, hit x z) = S.card-1 := by
    have eq : T.filter (fun z => x+z ∈ S) = (S.erase x).image (fun y => x+y) := by
      ext z
      constructor
      · intro m
        obtain ⟨t,q⟩ := Finset.mem_filter.mp m
        have n : z ≠ 0 := fun e => nz (e ▸ t)
        have k : x+z ≠ x := fun e => n (add_left_cancel (e.trans (add_zero x).symm))
        exact Finset.mem_image.mpr ⟨x+z,Finset.mem_erase.mpr ⟨k,q⟩,by rw [← add_assoc,twice,zero_add]⟩
      intro m
      obtain ⟨y,q,rfl⟩ := Finset.mem_image.mp m
      obtain ⟨k,t⟩ := Finset.mem_erase.mp q
      exact Finset.mem_filter.mpr ⟨inside _ a _ t k.symm,by rw [← add_assoc,twice,zero_add]; exact t⟩
    unfold hit
    rw [Finset.sum_boole,eq,Finset.card_image_of_injective _ (fun _ _ e => add_left_cancel e)]
    exact Finset.card_erase_of_mem a
  have two (z) (b : z ∈ T) : (∑ x ∈ S, hit x z) ≤ 2 := by
    let P := S.filter fun x => x+z ∈ S
    unfold hit
    rw [Finset.sum_boole]
    change P.card ≤ 2
    by_cases emp : P.Nonempty
    · obtain ⟨u,w⟩ := emp
      obtain ⟨i,j⟩ := Finset.mem_filter.mp w
      have n : z ≠ 0 := fun e => nz (e ▸ b)
      have sub : P ⊆ {u,u+z} := by
        intro x a
        obtain ⟨s,t⟩ := Finset.mem_filter.mp a
        have k : x ≠ x+z := fun e => n (add_left_cancel (e.symm.trans (add_zero x).symm))
        have e : x+(x+z) = u+(u+z) := by rw [← add_assoc,twice,zero_add,← add_assoc,twice,zero_add]
        simpa only [Finset.mem_insert,Finset.mem_singleton] using unique _ s _ t _ i _ j k e
      have csub := Finset.card_le_card sub
      have := Finset.card_insert_le u ({u+z} : Finset M)
      rw [Finset.card_singleton] at this
      omega
    rw [Finset.not_nonempty_iff_eq_empty.mp emp]; simp
  have t := Finset.sum_le_sum two
  rw [Finset.sum_comm,Finset.sum_congr rfl one,Finset.sum_const,Finset.sum_const,
    smul_eq_mul,smul_eq_mul,mul_comm T.card] at t
  exact t

variable (g : Window a b c u v t D)
include g

variable {H : Space}

theorem count24 (sub : E ⊆ D) (inside : ∀ x ∈ E, x ∈ H)
    (fit : ∀ x ∈ E, onSet s (c x)) (cap : s.card ≤ 24) :
    E.card * (E.card-1) ≤ 2 * (((pts M).filter fun x => x ∈ H).card) := by
  apply pair_bound
  · simp
  · intro x ex y ey ne
    exact Finset.mem_filter.mpr ⟨mem_pts.mpr ((Square.add_zero_iff _ _).not.mpr ne),
      H.add_mem (inside _ ex) (inside _ ey)⟩
  intro x ex y ey z ez w ew ne e
  exact sidon g (sub ex) (sub ey) (sub ez) (sub ew) (fit _ ex) (fit _ ey)
    (fit _ ez) (fit _ ew) cap ne e

theorem count23 (sub : E ⊆ D) (inside : ∀ x ∈ E, x ∈ H)
    (fit : ∀ x ∈ E, onSet s (c x)) (cap : s.card ≤ 23) :
    E.card * (E.card-1) + 2 * E.card ≤ 2 * (((pts M).filter fun x => x ∈ H).card) := by
  let T := (pts M).filter fun x => x ∈ H
  have inc : E ⊆ T := by
    intro x m
    have n : x ≠ 0 := by
      rintro rfl
      have p := (g.pointwise (sub m)).1
      simp [weight,supp,ones] at p
    exact Finset.mem_filter.mpr ⟨mem_pts.mpr n,inside _ m⟩
  have pair : E.card * (E.card-1) ≤ 2 * (T \ E).card := by
    apply pair_bound
    · simp [T]
    · intro x ex y ey ne
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨mem_pts.mpr
        ((Square.add_zero_iff _ _).not.mpr ne),H.add_mem (inside _ ex) (inside _ ey)⟩,
        fun p => triangle g (sub ex) (sub ey) (fit _ ex) (fit _ ey) cap (sub p)⟩
    intro x ex y ey z ez w ew ne e
    exact sidon g (sub ex) (sub ey) (sub ez) (sub ew) (fit _ ex) (fit _ ey)
      (fit _ ez) (fit _ ew) (by omega) ne e
  have sz := Finset.card_sdiff_add_card_eq_card inc
  change _ ≤ 2 * T.card
  omega
end

-- InvPairSmall
/-! Invertible counts through support size 24 in dimensions at most four. -/
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)}
    {u v t : V} {D E : Finset M} {x y z w : M} {s : Finset I}

variable {H : Space} [Fintype H]

def as_set (H : Space) [Fintype H] := (marked H).image H.subtype

theorem as_set_card (H : Space) [Fintype H] : (as_set H).card = (marked H).card :=
  Finset.card_image_of_injective _ H.injective_subtype

theorem mem_as_set : x ∈ as_set H ↔ x ∈ H ∧ rk x = 3 := by
  constructor
  · intro m
    obtain ⟨y,p,rfl⟩ := Finset.mem_image.mp m
    exact ⟨y.property,(Finset.mem_filter.mp p).2⟩
  rintro ⟨p,r⟩
  exact Finset.mem_image.mpr ⟨⟨x,p⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,r⟩,rfl⟩

variable (f : Setup a b c u v) (nt : t ≠ 0) (sub : H ≤ neighbour b c u v)
    (kt : t ∈ orth H)
include f nt sub kt

theorem marked_window : Window a b c u v t (as_set H) := by
  apply window f nt
  intro x m
  obtain ⟨p,r⟩ := mem_as_set.mp m
  exact ⟨sub p,r,mem_orth.mp kt _ p⟩

omit [Fintype H] in
theorem limits : width H ≤ 3 ∧ height H ≤ 3 :=
  ⟨Twenty.narrow nt (mem_orth.mp kt),
    into_three f.row fun _ m => LinearMap.mem_ker.mpr (f.kills (sub m))⟩

theorem small (fit : Fits c H s) (dim : finrank F H ≤ 4) :
    (s.card ≤ 21 → (marked H).card ≤ 1) ∧
    (s.card ≤ 22 → (marked H).card ≤ 3) ∧
    (s.card ≤ 23 → (marked H).card ≤ 4) ∧
    (s.card ≤ 24 → (marked H).card ≤ 6) := by
  have g := marked_window f nt sub kt
  have inner : ∀ x ∈ as_set H, x ∈ H := fun _ m => (mem_as_set.mp m).1
  have ok : ∀ x ∈ as_set H, onSet s (c x) := fun x m => fit x (inner x m)
  have sz := card_in H
  have cap : 2 ^ finrank F H ≤ 16 := Nat.pow_le_pow_right (by decide : 0 < 2) dim
  have eq := as_set_card H
  refine ⟨?_,?_,?_,?_⟩
  · intro n
    rw [← eq]
    apply Finset.card_le_one.mpr
    intro x m y p
    by_contra bad
    have := g.pair x m y p bad s (ok x m) (ok y p)
    omega
  · intro n
    rw [← eq]
    exact bound22 g (Finset.Subset.refl _) ok n
  · intro n
    have h := count23 g (Finset.Subset.refl _) inner ok n
    by_contra! bad
    have six : 6 ≤ (as_set H).card := by
      by_cases d : finrank F H = 4
      · obtain ⟨w,k⟩ := limits f nt sub kt
        have := even_card w k d.ge
        omega
      have := Nat.pow_le_pow_right (by decide : 0 < 2) (show finrank F H ≤ 3 by omega)
      have := Nat.mul_le_mul (show 5 ≤ (as_set H).card by omega)
        (show 4 ≤ (as_set H).card-1 by omega)
      omega
    have := Nat.mul_le_mul six (show 5 ≤ (as_set H).card-1 by omega)
    omega
  intro n
  have h := count24 g (Finset.Subset.refl _) inner ok n
  by_contra! bad
  have := Nat.mul_le_mul (show 7 ≤ (as_set H).card by omega)
    (show 6 ≤ (as_set H).card-1 by omega)
  omega
end

end Audit43.Binary.Eight.InvPair
end

-- InvPairSingular
/-! Two distinct nonzero singular matrices suffice for the bound 12 by parity. -/
noncomputable section
namespace Audit43.Binary.Eight.InvPair
open Module Expansion Costing Twenty Nineteen Eighteen TwentyOne TwentyTwo TwentyThree Square
open scoped Classical

variable {H : Space} [Fintype H]

theorem ker_reduces {X Y : Type} [AddCommGroup X] [Module F X] [FiniteDimensional F X]
    [AddCommGroup Y] [Module F Y] (f : X →ₗ[F] Y) (x : X)
    (n : x ≠ 0) (k : x ∈ f.ker) : finrank F f.range < finrank F X := by
  have pos : finrank F f.ker ≠ 0 := by
    intro z
    rw [Submodule.finrank_eq_zero.mp z] at k
    exact n k
  have := f.finrank_range_add_finrank_ker
  omega

omit [Fintype H] in
theorem low_on_kernel (w : width H ≤ 3) (e : (evaluate H).range) (ne : e ≠ 0)
    (x : H) (m : x ∈ e.val.ker) : rk x.val ≠ 3 := by
  have k : e ∈ (ev (evaluate H).range x).ker := by
    apply LinearMap.mem_ker.mpr
    change e.val x = 0
    exact LinearMap.mem_ker.mp m
  have q := ker_reduces (ev (evaluate H).range x) e ne k
  rw [← ambient_rank]
  change xr x < width H at q
  omega

omit [Fintype H] in
theorem another (w : width H ≤ 3) (h : height H ≤ 3) (d : finrank F H = 4)
    (x : H) (nx : x ≠ 0) :
    ∃ y : H, y ≠ 0 ∧ x ≠ y ∧ rk y.val ≠ 3 ∧ rk (0 : M) ≠ 3 := by
  have nz : ¬ ∀ e ∈ (evaluate H).range, e x = 0 := fun q => nx (separate_eval H x q)
  push Not at nz
  obtain ⟨f,m,p⟩ := nz
  let e : (evaluate H).range := ⟨f,m⟩
  have ne : e ≠ 0 := fun eq => p (congrArg (fun k : (evaluate H).range => k.val x) eq)
  have dim := evaluation_kernel h e
  obtain ⟨y,t,n⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p := e.val.ker) (by
    intro b
    rw [b,finrank_bot] at dim
    omega)
  refine ⟨y,n,?_,low_on_kernel w e ne y t,low_on_kernel w e ne 0 (Submodule.zero_mem _)⟩
  intro eq
  subst y
  exact p (LinearMap.mem_ker.mp t)

theorem small_universal (w : width H ≤ 3) (h : height H ≤ 3) (d : finrank F H ≤ 4) :
    (marked H).card ≤ 12 := by
  have sz := cardF H
  by_cases p : finrank F H = 4
  · obtain ⟨x,m,n⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p:=H) (by
      intro bot; rw [bot,finrank_bot] at p; omega)
    obtain ⟨y,ny,_,ly,lz⟩ := another w h p ⟨x,m⟩ (fun eq => n (congrArg Subtype.val eq))
    obtain ⟨z,nz,yz,lz',_⟩ := another w h p y ny
    have room := Finset.card_le_univ (insert y (insert z (insert 0 (marked H))))
    have a : (0 : H) ∉ marked H := fun t => lz (Finset.mem_filter.mp t).2
    have b : z ∉ marked H := fun t => lz' (Finset.mem_filter.mp t).2
    have c : y ∉ marked H := fun t => ly (Finset.mem_filter.mp t).2
    rw [Finset.card_insert_of_notMem (by simp [yz,ny,c]),
      Finset.card_insert_of_notMem (by simp [nz,b]),Finset.card_insert_of_notMem a] at room
    rw [p] at sz
    have := even_card w h p.ge
    omega
  have := Nat.pow_le_pow_right (by decide : 0 < 2) (show finrank F H ≤ 3 by omega)
  have := Finset.card_le_univ (marked H)
  omega

end Audit43.Binary.Eight.InvPair
end

noncomputable section
namespace Audit43.Binary.Eight.InvPair
open Module Expansion Costing Twenty Nineteen Eighteen TwentyOne TwentyTwo TwentyThree Square
open scoped Classical
open Block Fixed

-- InvPairCosets
/-! Three translates meeting in at most two pairs cannot fit into sixteen points. -/
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)}
    {u v t : V} {D E : Finset M} {x y z w : M} {s : Finset I}

variable {H : Space}

def hull (H : Space) := Finset.univ.filter fun x : M => x ∈ H

theorem hull_card (H : Space) : (hull H).card = 2 ^ finrank F H := by
  obtain ⟨inst,h⟩ := binary_size H
  rw [← h,Fintype.card_subtype]
  rfl

@[simp] theorem mem_hull : x ∈ hull H ↔ x ∈ H := by simp [hull]

def shift (x : M) (D : Finset M) := D.image fun y => x+y

@[simp] theorem shift_card (x : M) (D : Finset M) : (shift x D).card = D.card :=
  Finset.card_image_of_injective _ (fun _ _ e => add_left_cancel e)

@[simp] theorem mem_shift : z ∈ shift x D ↔ x+z ∈ D := by
  constructor
  · intro m
    obtain ⟨y,p,rfl⟩ := Finset.mem_image.mp m
    rw [← add_assoc,twice,zero_add]
    exact p
  intro m
  exact Finset.mem_image.mpr ⟨_,m,by rw [← add_assoc,twice,zero_add]⟩

theorem shift_sub (mx : x ∈ H) (sub : D ⊆ hull H) : shift x D ⊆ hull H := by
  intro z p
  obtain ⟨y,m,rfl⟩ := Finset.mem_image.mp p
  exact mem_hull.mpr (H.add_mem mx (mem_hull.mp (sub m)))

theorem three_sets (A B C T : Finset M)
    (a : A ⊆ T) (b : B ⊆ T) (c : C ⊆ T)
    (ab : (A ∩ B).card ≤ 2) (ac : (A ∩ C).card ≤ 2) (bc : (B ∩ C).card ≤ 2) :
    A.card + B.card + C.card ≤ T.card + 6 := by
  have u := Finset.card_union_add_card_inter A B
  have v := Finset.card_union_add_card_inter (A ∪ B) C
  have z := Finset.card_union_le (A ∩ C) (B ∩ C)
  rw [Finset.union_inter_distrib_right] at v
  have k := Finset.card_le_card (Finset.union_subset (Finset.union_subset a b) c)
  omega

variable (g : Window a b c u v t D)
include g

theorem two_shift (fit : ∀ x ∈ D, onSet s (c x)) (cap : s.card ≤ 25)
    (m : x+y ∈ D) : (shift x D ∩ shift y D).card ≤ 2 := by
  by_cases q : (shift x D ∩ shift y D).Nonempty
  · obtain ⟨z,n⟩ := q
    obtain ⟨p,r⟩ := Finset.mem_inter.mp n
    have i := mem_shift.mp p
    have j := mem_shift.mp r
    have k (z : M) : x+z+(y+z) = x+y := by rw [add_add_add_comm,twice,add_zero]
    have sub : shift x D ∩ shift y D ⊆ {z,x+(y+z)} := by
      intro w mw
      obtain ⟨e,f⟩ := Finset.mem_inter.mp mw
      have t := mem_shift.mp e
      have v := mem_shift.mp f
      rcases no_two_triangles g t v i j (fit _ t) (fit _ v) (fit _ i) cap
          ((k w).trans (k z).symm) (by rw [k]; exact m) with eq|eq
      · exact Finset.mem_insert.mpr (.inl (add_left_cancel eq))
      exact Finset.mem_insert.mpr (.inr (Finset.mem_singleton.mpr
        (by rw [← eq,← add_assoc,twice,zero_add])))
    have l := Finset.card_le_card sub
    have := Finset.card_insert_le z ({x+(y+z)} : Finset M)
    rw [Finset.card_singleton] at this
    omega
  rw [Finset.not_nonempty_iff_eq_empty.mp q]
  simp

theorem one_shift (fit : ∀ x ∈ D, onSet s (c x)) (cap : s.card ≤ 25)
    (m : x ∈ D) : (D ∩ shift x D).card ≤ 2 := by
  have e : shift 0 D = D := by ext; simp
  simpa only [e] using two_shift g fit cap (x:=0) (y:=x) (by simpa using m)

theorem free (fit : ∀ x ∈ D, onSet s (c x)) (cap : s.card ≤ 25)
    (dim : finrank F H ≤ 4) (inner : D ⊆ hull H) (big : 8 ≤ D.card)
    (mx : x ∈ D) (my : y ∈ D) : x+y ∉ D := by
  intro m
  have h := three_sets _ _ _ _ inner (shift_sub (mem_hull.mp (inner mx)) inner)
    (shift_sub (mem_hull.mp (inner my)) inner) (one_shift g fit cap mx)
    (one_shift g fit cap my) (two_shift g fit cap m)
  rw [shift_card,shift_card,hull_card] at h
  have := Nat.pow_le_pow_right (by decide : 0 < 2) dim
  omega
end

-- InvPairMass
/-! An affine half with pair support 22 exhausts the available weight on 25 positions. -/
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)}
    {u v t : V} {D E : Finset M} {x y z w : M} {s : Finset I}

variable {H : Space}

theorem shift_sum (D : Finset M) (x : M) (h : M → ℕ) :
    ∑ y ∈ shift x D, h y = ∑ z ∈ D, h (x+z) :=
  Finset.sum_image (fun _ _ _ _ e => add_left_cancel e)

theorem hull_sum (fit : Fits c H s) (dim : finrank F H ≤ 4) (cap : s.card ≤ 25) :
    ∑ x ∈ hull H, weight c x ≤ 200 := by
  have at_most (i : I) (_ : i ∈ s) : ∑ x ∈ hull H, one (c x i) ≤ 8 := by
    by_cases a : ∃ z ∈ H, c z i = 1
    · obtain ⟨z,m,p⟩ := a
      have eq : shift z (hull H) = hull H :=
        Finset.eq_of_subset_of_card_le (shift_sub m (Finset.Subset.refl _)) (shift_card ..).ge
      have e := shift_sum (hull H) z (fun x => one (c x i))
      rw [eq] at e
      have v : (∑ x ∈ hull H, one (c x i)) + (∑ x ∈ hull H, one (c (z+x) i)) =
          2 ^ finrank F H := by
        rw [← Finset.sum_add_distrib,← hull_card H]
        have h (x : M) : one (c x i) + one (c (z+x) i) = 1 := by
          rw [map_add,Pi.add_apply,p]
          rcases binary_scalar (c x i) with t|t <;> rw [t] <;> decide
        simp_rw [h]
        simp
      have := Nat.pow_le_pow_right (by decide : 0 < 2) dim
      omega
    push Not at a
    rw [Finset.sum_eq_zero (fun x n => by simp [one,a x (mem_hull.mp n)])]
    omega
  have eq := Finset.sum_congr (rfl : hull H = hull H) (fun x n => support_sum (fit x (mem_hull.mp n)))
  have b := Finset.sum_le_sum at_most
  rw [eq,Finset.sum_comm]
  rw [Finset.sum_const,smul_eq_mul] at b
  omega

variable (g : Window a b c u v t D)
include g

theorem separated (fit : Fits c H s) (cap : s.card ≤ 25) (dim : finrank F H ≤ 4)
    (inner : D ⊆ hull H) (big : 8 ≤ D.card) (mx : x ∈ D) :
    D.card = 8 ∧ (∑ y ∈ D, weight c y) + (∑ y ∈ D, weight c (x+y)) ≤ 200 := by
  have dis : Disjoint D (shift x D) := by
    apply Finset.disjoint_left.mpr
    intro z m p
    exact free g (fun x n => fit x (mem_hull.mp (inner n))) cap dim inner big mx m
      (mem_shift.mp p)
  have su := Finset.union_subset inner (shift_sub (mem_hull.mp (inner mx)) inner)
  have k := Finset.card_le_card su
  rw [Finset.card_union_of_disjoint dis,shift_card,hull_card] at k
  have := Nat.pow_le_pow_right (by decide : 0 < 2) dim
  refine ⟨by omega,?_⟩
  have v := Finset.sum_le_sum_of_subset su (f:=weight c)
  rw [Finset.sum_union dis,shift_sum] at v
  exact v.trans (hull_sum fit dim cap)

theorem eighteen (fit : Fits c H s) (cap : s.card ≤ 25) (dim : finrank F H ≤ 4)
    (inner : D ⊆ hull H) (big : 8 ≤ D.card) (mx : x ∈ D) : 18 ≤ weight c x := by
  obtain ⟨sz,h⟩ := separated g fit cap dim inner big mx
  have p (y : M) (m : y ∈ D.erase x) :=
    pair_total g mx (Finset.mem_of_mem_erase m) (Finset.mem_erase.mp m).1.symm
  have q := Finset.sum_le_sum p
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_const,Finset.sum_const,
    Finset.card_erase_of_mem mx,sz,smul_eq_mul,smul_eq_mul] at q
  rw [← Finset.sum_erase_add _ _ mx,← Finset.sum_erase_add _ (fun y => weight c (x+y)) mx] at h
  omega
end

-- InvPairTight
/-! Equality at weight eight for all pair sums would give a forbidden ruling plane. -/
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)}
    {u v t : V} {D E : Finset M} {x y z w : M} {s : Finset I}

variable {H : Space}

variable (g : Window a b c u v t D)
include g

theorem tight (fit : Fits c H s) (cap : s.card ≤ 25) (dim : finrank F H ≤ 4)
    (inner : D ⊆ hull H) (big : 8 ≤ D.card) (mx : x ∈ D) (my : y ∈ D) (ne : x ≠ y) :
    weight c (x+y) = 8 := by
  obtain ⟨sz,h⟩ := separated g fit cap dim inner big mx
  have p (z : M) (m : z ∈ D.erase x) : 8 ≤ weight c (x+z) :=
    weight_low g.setup.low ((Square.add_zero_iff x z).not.mpr (Finset.mem_erase.mp m).1.symm)
  have lo := Finset.sum_le_sum (fun _ m => eighteen g fit cap dim inner big m)
  rw [Finset.sum_const,smul_eq_mul,sz] at lo
  have q := Finset.sum_le_sum_of_subset (Finset.erase_subset x D) (f:=fun z => weight c (x+z))
  have eq := (Finset.sum_eq_sum_iff_of_le p).mp (le_antisymm (Finset.sum_le_sum p) (by
    rw [Finset.sum_const,Finset.card_erase_of_mem mx,sz,smul_eq_mul]
    omega))
  exact (eq y (Finset.mem_erase.mpr ⟨ne.symm,my⟩)).symm

theorem bound25 (fit : Fits c H s) (cap : s.card ≤ 25) (dim : finrank F H ≤ 4)
    (inner : D ⊆ hull H) : D.card ≤ 7 := by
  by_contra! big
  obtain ⟨T,inc,sz⟩ := Finset.exists_subset_card_eq (show 3 ≤ D.card by omega)
  obtain ⟨x,y,z,xy,xz,yz,rfl⟩ := Finset.card_eq_three.mp sz
  have mx := inc (show x ∈ ({x,y,z} : Finset M) by simp)
  have my := inc (show y ∈ ({x,y,z} : Finset M) by simp)
  have mz := inc (show z ∈ ({x,y,z} : Finset M) by simp)
  have p := tight g fit cap dim inner big mx my xy
  have q := tight g fit cap dim inner big mx mz xz
  have r := tight g fit cap dim inner big my mz yz
  have h : x+y+(x+z) = y+z := by rw [add_add_add_comm,twice,zero_add]
  have i := (g.tests x mx).1
  apply no_light g.setup ((neighbour b c u v).add_mem i (g.tests y my).1)
    ((neighbour b c u v).add_mem i (g.tests z mz).1)
    ((Square.add_zero_iff _ _).not.mpr xy) ((Square.add_zero_iff _ _).not.mpr xz)
    _ p.le q.le
  · rw [h]; exact r.le
  rw [h]
  exact (Square.add_zero_iff _ _).not.mpr yz

omit g in
theorem lower_dim (fit : Fits c H s) (cap : s.card ≤ 25) (dim : finrank F H ≤ 3)
    (inner : D ⊆ hull H) (g : Window a b c u v t D) : D.card ≤ 5 := by
  by_contra! bad
  obtain ⟨x,m⟩ := Finset.card_pos.mp (show 0 < D.card by omega)
  have low := one_shift g (fun x p => fit x (mem_hull.mp (inner p))) cap m
  have h := Finset.card_union_add_card_inter D (shift x D)
  have k := Finset.card_le_card
    (Finset.union_subset inner (shift_sub (mem_hull.mp (inner m)) inner))
  rw [shift_card] at h
  rw [hull_card] at k
  have := Nat.pow_le_pow_right (by decide : 0 < 2) dim
  omega

omit g in
theorem small25 [Fintype H] (f : Setup a b c u v) (nt : t ≠ 0) (sub : H ≤ neighbour b c u v)
    (kt : t ∈ orth H) (fit : Fits c H s) (cap : s.card ≤ 25) (dim : finrank F H ≤ 4) :
    (marked H).card ≤ 6 := by
  have q := marked_window f nt sub kt
  have inner : as_set H ⊆ hull H := fun _ m => mem_hull.mpr (mem_as_set.mp m).1
  have eq := as_set_card H
  by_cases d : finrank F H = 4
  · have p := bound25 q fit cap dim inner
    obtain ⟨w,h⟩ := limits f nt sub kt
    have := even_card w h d.ge
    omega
  have := lower_dim fit cap (show finrank F H ≤ 3 by omega) inner q
  omega
end

end Audit43.Binary.Eight.InvPair
end

noncomputable section
namespace Audit43.Binary.Eight.InvPair
open Module Expansion Costing Twenty Nineteen Eighteen TwentyOne TwentyTwo TwentyThree Square
open scoped Classical

-- InvPairFourSpace
/-! The support of any four-space in a square, with two extra positions in a plane block. -/
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)}
    {u v t : V} {H K Z : Space} {s p : Finset I}

omit [Fintype I] in
theorem reverse_four (h : BlockFour a) : BlockFour (a.comp transpose4) := by
  intro L q fit n d
  have w := h (rev L) q (by
    rintro _ ⟨x,hx,rfl⟩
    exact fit _ hx) n (by rw [dim_rev]; exact d)
  unfold height at w
  rw [rev_rev] at w
  exact w.symm

theorem prices (cap : Fintype.card I ≤ 42) (pa : Profile23 a) (block : BlockFour a)
    (n : 20 ≤ p.card) (lo : 2 ≤ width H) :
    (width H ≤ 2 → 5 ≤ charge a H p) ∧ (width H ≤ 3 → 3 ≤ charge a H p) := by
  obtain ⟨L,fit,ht,e⟩ := other_block (p:=p) (s:=pᶜ)
    (fun i hi => Finset.mem_compl.mpr hi) H a
  have sc := Finset.card_compl p
  have two (k : height L ≤ 2) : finrank F L ≤ 3 := by
    by_contra! bad
    have := (block L pᶜ fit (by omega) bad).2
    omega
  have one (k : height L ≤ 1) : finrank F L ≤ 1 := by
    by_contra! bad
    obtain ⟨K,le,d⟩ := take_dim L (show 2 ≤ finrank F L by omega)
    obtain ⟨v,nv,P,sz,z⟩ := row_rep (rev K) ((height_mono le).trans k)
      (by rw [dim_rev,d]; omega)
    rw [dim_rev,d] at sz
    have lim := (flip_profile pa v nv).1.1 P sz pᶜ
      (fun x => fits_flip fit _ (rev_mono le (z x)))
    omega
  have low (k : width H ≤ 2) : 5 ≤ charge a H p := by
    have := two (by omega); omega
  exact ⟨low,fun m => by
    by_cases k : width H = 3
    · have := one (by omega); omega
    have := low (by omega); omega⟩

theorem both_two (d : 4 ≤ finrank F H) (w : width H ≤ 3) (h : height H ≤ 3) :
    2 ≤ width H ∧ 2 ≤ height H := by
  have r := rectangle H
  have := r.trans (Nat.mul_le_mul_right _ w)
  have := r.trans (Nat.mul_le_mul_left _ h)
  omega

variable (f : Setup a b c u v) (nt : t ≠ 0) (sub : H ≤ neighbour b c u v)
    (kt : t ∈ orth H)
include f nt sub kt

theorem four_space (fit : Fits c H s) (d : 4 ≤ finrank F H) :
    22 ≤ s.card ∧ (s.card ≤ 23 → 3 ≤ width H ∧ 3 ≤ height H) := by
  obtain ⟨w,h⟩ := limits f nt sub kt
  have ku : H ≤ (rowAction u).ker := fun _ m => LinearMap.mem_ker.mpr (f.kills (sub m))
  obtain ⟨pa,pb,pc⟩ :=
    automatic_four f.exact f.card (nineteen f.pa) (nineteen f.pb) (nineteen f.pc)
  have low (p) (ok : Fits c H p) : 22 ≤ p.card := by
    by_contra! bad
    have q := (pc H p ok (by omega) d).1
    have := square_support f.exact f.card f.pa f.pb nt f.row kt ku
      (width_three d q) le_rfl ok
    omega
  refine ⟨low s fit,?_⟩
  intro cap
  obtain ⟨p,hp,ps⟩ := trim fit
  have size := (Finset.card_le_card ps).trans cap
  have n := low p (fun x m => on_actual hp ⟨x,m⟩)
  obtain ⟨l,r⟩ := both_two d w h
  have left := prices f.card f.pa pa (p:=p) (by omega) l
  have right := prices f.card (flip_profile f.pb) (reverse_four pb) (p:=p)
    (by omega) (show 2 ≤ width (rev H) from r)
  have a₀ := left.2 w
  have b₀ := right.2 h
  have a₁ := left.1
  have b₁ := right.1
  change height H ≤ 2 → _ at b₁
  by_cases e : 3 ≤ width H
  · have := pay_pair f.exact hp (width_three d e)
    omega
  by_cases e' : 3 ≤ height H
  · have := pay_pair f.exact hp (height_three d e')
    omega
  have r := rectangle H
  rw [show width H = 2 by omega,show height H = 2 by omega] at r
  have := pay_pair f.exact hp (price_four (le_antisymm r d))
  omega
end

-- InvPairReduction
/-! Reduction of the entire square at once and support control for every hyperplane. -/
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)}
    {u v t : V} {H K Z : Space} {s p : Finset I}

theorem local_width {h : H →ₗ[F] (I → F)} (rep : Formula H h a b)
    (w : width H = 3) (cap : Fintype.card I ≤ 19) (le : K ≤ H) (cost : Cost K 16) :
    3 ≤ width K := by
  let q := h.comp (Submodule.inclusion le)
  let p := Finset.univ.filter fun i => ∃ z, q z i ≠ 0
  have hp : IsSupport q p := fun i => by simp [p]
  have := local_pays rep le hp cost
  omega

theorem cut_orth (le : K ≤ H) (kt : t ∈ orth H) : t ∈ orth K :=
  mem_orth.mpr (fun _ m => mem_orth.mp kt _ (le m))

variable (f : Setup a b c u v) (nt : t ≠ 0) (sub : H ≤ neighbour b c u v)
    (kt : t ∈ orth H)
include f nt sub kt

theorem reduce (hp : IsSupport (c.domRestrict H) p) (n : 20 ≤ p.card) :
    ∃ (q : Finset p) (a' b' : M →ₗ[F] (q → F)),
      q.card + 6 ≤ p.card ∧ Formula H (surviving c H p q) a' b' := by
  let h := (readAt p).comp (c.domRestrict H)
  let l := (readAt p).comp a
  let r := (readAt p).comp b
  let j := l.comp (imageRuling t)
  let k := r.comp (ruling u)
  have e (z : H) (x y : M) : tri (h z) (l x) (r y) = trABC x y z.val :=
    (restricted_identity f.exact H p hp z x y).symm
  have zero (z : H) (x : V) (y : M) : tri (h z) (j x) (r y) = 0 :=
    (e z _ _).trans (common_kills t x y z.val (mem_orth.mp kt _ z.property))
  obtain ⟨q,l',r',size,del⟩ := two_sided_elimination h l r j k
    (fun i => (hp i).mp i.property) zero
    (fun z x y => (e z _ _).trans (Audit43.kills x u y ⟨z.val,
      LinearMap.mem_ker.mpr (f.kills (sub z.property))⟩))
    (fun z x y => zero z x (ruling u y))
  rw [Fintype.card_coe] at size
  have jl : 3 ≤ finrank F j.range := (pivot_counts (f.pa t nt).2 f.card p).2 n
  have kr : 3 ≤ finrank F k.range := (pivot_counts (f.pb u f.row).1 f.card p).2 n
  refine ⟨q,(readAt q).comp l',(readAt q).comp r',by omega,?_⟩
  intro z x y
  rw [← e,del]
  exact Finset.sum_subtype q (fun _ => Iff.rfl) (fun i => h z i * l' x i * r' y i)

theorem full_base {q : Finset p} {a' b' : M →ₗ[F] (q → F)}
    (hp : IsSupport (c.domRestrict H) p) (n : p.card ≤ 25)
    (d : 5 ≤ finrank F H) (w : width H = 3) (h : height H = 3)
    (cap : q.card ≤ 19) (rep : Formula H (surviving c H p q) a' b') :
    Base H := by
  refine ⟨d,h,?_⟩
  intro K le k
  have c₀ : Fintype.card q ≤ 19 := by rw [Fintype.card_coe]; exact cap
  by_cases big : 3 ≤ width K ∨ 3 ≤ height K
  · have cost : Cost K 16 := big.elim (width_three k) (height_three k)
    have rev : Cost (rev K) 16 := cost_rev (by rw [rev_rev]; exact cost)
    exact ⟨local_width rep w c₀ le cost,local_width (opposite rep) h c₀ (rev_mono le) rev⟩
  push Not at big
  let g := (surviving c H p q).comp (Submodule.inclusion le)
  let m := Finset.univ.filter fun i => ∃ z, g z i ≠ 0
  have hm : IsSupport g m := fun i => by simp [m]
  obtain ⟨r,fit,lim⟩ := lost_positions hp le m (hits le rfl hm)
  have block := (four_space f nt (le.trans sub) (cut_orth le kt) fit k).2
  have rect := (rectangle K).trans
    (Nat.mul_le_mul (show width K ≤ 2 by omega) (show height K ≤ 2 by omega))
  have price := support_cost rep le hm (price_four (le_antisymm rect k))
  rw [Fintype.card_coe] at price
  omega
end

-- InvPairMinimum
/-! The support bound for dimension at least five, and the dimension-free profile through 24. -/
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)}
    {u v t : V} {H K Z : Space} {s p : Finset I}

omit [Fintype I] in
theorem retain23 {q : Finset p} (pc : Profile23 c) (hp : IsSupport (c.domRestrict H) p)
    {d : ℕ} (size : p.card + d ≤ q.card + 23) : PlaneBound (surviving c H p q) d := by
  intro K le k s supp
  obtain ⟨r,fit,lim⟩ := lost_positions hp le s supp
  obtain ⟨v,P,nv,dim,e|e⟩ := k
  · have b := (pc v nv).1.1 P dim r (fun z => fit _ (e.symm ▸
      (LinearMap.mem_range_self ((ruling v).domRestrict P) z)))
    omega
  have b := (pc v nv).2.1 P dim r (fun z => fit _ (e.symm ▸
    (LinearMap.mem_range_self ((imageRuling v).domRestrict P) z)))
  omega

variable (f : Setup a b c u v) (nt : t ≠ 0) (sub : H ≤ neighbour b c u v)
    (kt : t ∈ orth H)
include f nt sub kt

theorem nineteen_left {q : Finset p} {a' b' : M →ₗ[F] (q → F)}
    (hp : IsSupport (c.domRestrict H) p) (n : p.card ≤ 25)
    (d : 5 ≤ finrank F H) (w : width H = 3) (h : height H = 3)
    (rep : Formula H (surviving c H p q) a' b') : 19 ≤ q.card := by
  by_contra! bad
  have base := full_base f nt sub kt hp n d w h (by omega) rep
  by_cases tiny : q.card ≤ 17
  · exact short_square rep base w (by rw [Fintype.card_coe]; exact tiny)
  apply Square.no_distinct
  apply distinct_square
  exact ⟨q,inferInstance,H,_,_,_,base,w,by rw [Fintype.card_coe]; omega,rep,
    retain23 f.pc hp (by omega)⟩

theorem five_space (fit : Fits c H s) (d : 5 ≤ finrank F H) :
    25 ≤ s.card := by
  by_contra! bad
  obtain ⟨p,hp,ps⟩ := trim fit
  have n := Finset.card_le_card ps
  have ok : Fits c H p := fun x m => on_actual hp ⟨x,m⟩
  have low := (four_space f nt sub kt ok (by omega)).1
  obtain ⟨K,le,k,r,fr,sz⟩ := drop_label (n:=4) ok d (by omega)
  obtain ⟨l,z⟩ := (four_space f nt (le.trans sub) (cut_orth le kt) fr k).2 (by omega)
  obtain ⟨w,h⟩ := limits f nt sub kt
  obtain ⟨q,a',b',cap,rep⟩ := reduce f nt sub kt hp (by omega)
  have := nineteen_left f nt sub kt hp (by omega) d (le_antisymm w (l.trans (width_mono le)))
    (le_antisymm h (z.trans (height_mono le))) rep
  omega

theorem large_space (fit : Fits c H s) (d : 5 ≤ finrank F H) :
    finrank F H + 20 ≤ s.card := by
  suffices aux : ∀ n, ∀ K : Space, K ≤ H → ∀ p, Fits c K p →
      n+5 ≤ finrank F K → n+25 ≤ p.card by
    have := aux (finrank F H - 5) H le_rfl s fit (by omega)
    omega
  intro n
  induction n with
  | zero =>
    intro K le p ok k
    exact five_space f nt (le.trans sub) (cut_orth le kt) ok k
  | succ n ih =>
    intro K le p ok k
    have low := five_space f nt (le.trans sub) (cut_orth le kt) ok (by omega)
    obtain ⟨Z,l,z,r,fr,sz⟩ := drop_label (n:=n+5) ok (by omega) (by omega)
    have := ih Z (l.trans le) r fr z
    omega

theorem profile24 [Fintype H] (fit : Fits c H s) :
    (s.card ≤ 21 → (marked H).card ≤ 1) ∧
    (s.card ≤ 22 → (marked H).card ≤ 3) ∧
    (s.card ≤ 23 → (marked H).card ≤ 4) ∧
    (s.card ≤ 24 → (marked H).card ≤ 6) := by
  by_cases dim : finrank F H ≤ 4
  · exact small f nt sub kt fit dim
  have := five_space f nt sub kt fit (by omega)
  omega
end

-- InvPairThree
/-! At equality for a three-space, every term annihilates the irrelevant input on either side. -/
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)}
    {u v t : V} {H K Z : Space} {s p : Finset I}

theorem price_three (d : finrank F H = 3) : Cost H 12 := by
  by_cases w : 3 ≤ width H
  · exact weak (flat H) (by omega)
  by_cases h : 3 ≤ height H
  · apply cost_rev
    exact weak (flat (rev H)) (by change 12 ≤ 4 * height H; omega)
  have r := (rectangle H).trans (Nat.mul_le_mul_left _ (show height H ≤ 2 by omega))
  have z := surplus H (by omega)
  rwa [show width H = 2 by omega] at z

variable {h : Z →ₗ[F] (I → F)}

theorem vanishes (rep : Formula Z h a b) (d : finrank F Z = 3)
    (cap : Fintype.card I ≤ 12) (act : ∀ i : I, ∃ z : Z, h z i ≠ 0)
    (hu : u ∈ orth (rev Z)) (y : V) (i : I) : b (ruling u y) i = 0 := by
  have all : IsSupport (h.comp (Submodule.inclusion (le_refl Z))) Finset.univ :=
    fun i => ⟨fun _ => act i,fun _ => Finset.mem_univ _⟩
  have e := local_pays rep (le_refl _) all (price_three d)
  have z : (readAt Finset.univ).comp (Costing.gap Z b) = 0 :=
    LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp (by omega))
  let q := fun j => y j • (⟨u,hu⟩ : orth (rev Z))
  have r : ruling u y = transpose4 (pack (rev Z) q) := by ext; rfl
  rw [r]
  exact congrFun (DFunLike.congr_fun z q) ⟨i,Finset.mem_univ _⟩

theorem base_flip (b : Base Z) (w : width Z = 3) : Base (rev Z) := by
  refine ⟨by rw [dim_rev]; exact b.dim,by unfold height; rw [rev_rev,w],?_⟩
  intro L le d
  have p := b.four (rev L) (by simpa only [rev_rev] using rev_mono le) (by rw [dim_rev]; exact d)
  unfold height at p
  rw [rev_rev] at p
  exact p.symm

theorem height_live (rep : Formula Z h a b) (base : Base Z)
    (n : Fintype.card I ≤ 19) (le : K ≤ Z) (d : finrank F K = 3)
    (hp : IsSupport (h.comp (Submodule.inclusion le)) p) (cap : p.card ≤ 12) :
    3 ≤ height K := by
  by_contra! lt
  obtain ⟨u,hu,nu⟩ : ∃ u ∈ orth (rev K), u ∉ orth (rev Z) := by
    by_contra! no
    have x := Submodule.finrank_mono (show orth (rev K) ≤ orth (rev Z) from no)
    have e := dims (rev K)
    have g := dims (rev Z)
    have ht := base.ht
    unfold height at *
    omega
  let R := (evaluate (rev Z) u).range
  have high : 2 ≤ finrank F R := by
    by_contra! small
    have k := slice_rank (rev Z) u
    rw [dim_rev] at k
    change finrank F R + _ = _ at k
    have m := base.dim
    have y := (base.four (rev (slice (rev Z) u))
      (by simpa only [rev_rev] using rev_mono (slice_le (rev Z) u))
      (by rw [dim_rev]; omega)).2
    have w := slice_width nu
    have ht := base.ht
    unfold height at *
    rw [rev_rev] at y
    omega
  have re (r : R) : ∃ z : Z, rowAction u z.val = r.val := by
    obtain ⟨x,e⟩ := r.property
    refine ⟨turn Z x,?_⟩
    rw [← e]
    ext j
    change ∑ k, u k * x.val j k = ∑ k, x.val j k * u k
    simp only [mul_comm]
  have localK : Formula K (h.comp (Submodule.inclusion le)) a b :=
    fun z => rep (Submodule.inclusion le z)
  have sh := short_identity localK hp
  have act (i : p) : ∃ z : K, ((readAt p).comp (h.comp (Submodule.inclusion le))) z i ≠ 0 :=
    (hp i).mp i.property
  have fee := price_three d p _ _ _ sh
  rw [Fintype.card_coe] at fee
  have dead (y : (⊤ : Submodule F V)) (i) (m : i ∈ p) : b (ruling u y.val) i = 0 :=
    vanishes sh d (by rw [Fintype.card_coe]; exact cap) act hu y.val ⟨i,m⟩
  have t := rectangle_misses rep R re ⊤ dead
  rw [finrank_top,vdim] at t
  have six := (Nat.add_le_add (Nat.mul_le_mul_left 4 high) (le_refl p.card)).trans t
  omega

theorem live (rep : Formula Z h a b) (base : Base Z) (w : width Z = 3)
    (n : Fintype.card I ≤ 19) (le : K ≤ Z) (d : finrank F K = 3)
    (hp : IsSupport (h.comp (Submodule.inclusion le)) p) (cap : p.card ≤ 12) :
    3 ≤ width K ∧ 3 ≤ height K := by
  refine ⟨?_,height_live rep base n le d hp cap⟩
  have sup : IsSupport ((h.comp (turn Z).toLinearMap).comp (Submodule.inclusion (rev_mono le))) p := by
    intro i
    constructor
    · intro m
      obtain ⟨x,n⟩ := (hp i).mp m
      exact ⟨(turn K).symm x,n⟩
    rintro ⟨x,n⟩
    exact (hp i).mpr ⟨turn K x,n⟩
  have t := height_live (opposite rep) (base_flip base w) n (rev_mono le)
    (by rw [dim_rev,d]) sup cap
  unfold height at t
  rwa [rev_rev] at t
end

-- InvPairActive
/-! In a 12-term formula of full width and height, a test hitting all labels has rank three. -/
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)}
    {u v t : V} {H K Z : Space} {s p : Finset I}

variable {h : H →ₗ[F] (I → F)}

theorem onto (rep : Formula H h a b) (w : 3 ≤ width H) (n : Fintype.card I ≤ 12) :
    Function.Surjective a := by
  have small : width (⊥ : Space) = 0 := by
    have e : orth (⊥ : Space) = ⊤ := top_unique (fun x _ => mem_orth.mpr (by
      intro z m
      rw [show z = 0 from m]
      ext; simp [mv]))
    have d := dims (⊥ : Space)
    rw [e,finrank_top,vdim] at d
    omega
  have d := Costing.directions (K:=⊥) rep
  have low := Submodule.finrank_mono (show (a.comp (pack ⊥)).range ≤ a.range from
    by rintro _ ⟨x,rfl⟩; exact ⟨_,rfl⟩)
  have high := Submodule.finrank_le a.range
  apply LinearMap.range_eq_top.mp
  apply Submodule.eq_top_of_finrank_eq
  rw [finrank_pi]
  rw [finrank_pi] at high
  omega

theorem all_hit (rep : Formula H h a b) (w : 3 ≤ width H) (ht : 3 ≤ height H)
    (n : Fintype.card I ≤ 12) (x : H) (live : ∀ i, h x i ≠ 0) :
    3 ≤ rk x.val := by
  have sur : Function.Surjective (b.comp transpose4) := onto (opposite rep) ht n
  have z : a.comp (pack (lineOf x.val)) = 0 := by
    apply LinearMap.ext
    intro t
    funext i
    obtain ⟨B,e⟩ := sur (fun j => if j = i then 1 else 0)
    have eq := vanish (lineOf x.val) ⟨x.val,mem_line _⟩ t (transpose4 B)
    change trABC _ _ x.val = 0 at eq
    rw [rep] at eq
    change b (transpose4 B) = _ at e
    rw [e] at eq
    simpa [tri,live i] using eq
  have d := Costing.directions (K:=lineOf x.val) rep
  rw [z,LinearMap.range_zero,finrank_bot] at d
  change 3 ≤ width (lineOf x.val)
  omega

def Broad (h : H →ₗ[F] (I → F)) : Prop :=
  ∀ K : Space, ∀ le : K ≤ H, finrank F K = 3 →
    ∀ p : Finset I, IsSupport (h.comp (Submodule.inclusion le)) p →
    p.card ≤ 12 → 3 ≤ width K ∧ 3 ≤ height K

theorem no_small (rep : Formula H h a b) (broad : Broad h)
    (w : width H = 3) (ht : height H = 3) (cap : Fintype.card I ≤ 16) :
    NoSmallTriple H := by
  intro K le d lo
  by_contra! bad
  let k := h.comp (Submodule.inclusion le)
  let p := Finset.univ.filter fun i => ∃ z, k z i ≠ 0
  have hp : IsSupport k p := fun i => by simp [p]
  have t := support_cost rep le hp (price_three d)
  have := (broad _ le d _ hp (by omega)).1
  omega

theorem lift_broad {g : Z →ₗ[F] (I → F)} (rep : Formula Z g a b) (base : Base Z)
    (w : width Z = 3) (n : Fintype.card I ≤ 19) (le : H ≤ Z)
    (hp : IsSupport (g.comp (Submodule.inclusion le)) p) :
    Broad ((readAt p).comp (g.comp (Submodule.inclusion le))) := by
  intro K inc d t ht cap
  let r := t.image Subtype.val
  have hr : IsSupport (g.comp (Submodule.inclusion (inc.trans le))) r := by
    intro i
    constructor
    · intro m
      obtain ⟨j,p,rfl⟩ := Finset.mem_image.mp m
      exact (ht j).mp p
    rintro ⟨x,m⟩
    have mem : i ∈ p := (hp i).mpr ⟨Submodule.inclusion inc x,m⟩
    exact Finset.mem_image.mpr ⟨⟨i,mem⟩,(ht _).mpr ⟨x,m⟩,rfl⟩
  exact live rep base w n _ d hr (Finset.card_image_le.trans cap)
end

-- InvPairSplit
/-! Delete any one of the four groups of a split formula. The remaining three basis tests sum to an invertible. -/
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)}
    {u v t : V} {H K Z : Space} {s p : Finset I}

variable {h : H →ₗ[F] (I → F)}

theorem active_kernel (rep : Formula H h a b) (broad : Broad h)
    (n : Fintype.card I ≤ 16) (d : finrank F H = 4)
    (x : H) (l : H →ₗ[F] F) (nl : l ≠ 0) (lx : l x = 0)
    (m : p.card = 4) (same : ∀ i ∈ p, (LinearMap.proj i).comp h = l)
    (active : ∀ i ∉ p, h x i ≠ 0) : 3 ≤ rk x.val := by
  let K := l.ker.map H.subtype
  have le : K ≤ H := H.map_subtype_le _
  have dk : finrank F K = 3 := by
    have := Dual.finrank_ker_add_one_of_ne_zero nl
    unfold K
    rw [Submodule.finrank_map_subtype_eq]
    omega
  let z : K := ⟨x.val,⟨x,LinearMap.mem_ker.mpr lx,rfl⟩⟩
  let r := h.comp (Submodule.inclusion le)
  have hp : IsSupport r pᶜ := by
    intro i
    constructor
    · exact fun q => ⟨z,active i (Finset.mem_compl.mp q)⟩
    rintro ⟨⟨_,y,k,rfl⟩,v⟩
    exact Finset.mem_compl.mpr (fun q => v
      ((DFunLike.congr_fun (same i q) y).trans (LinearMap.mem_ker.mp k)))
  have cap : pᶜ.card ≤ 12 := by rw [Finset.card_compl]; omega
  have q : Formula K r a b := fun z => rep (Submodule.inclusion le z)
  obtain ⟨w,t⟩ := broad K le dk pᶜ hp cap
  exact all_hit (short_identity q hp) w t (by rw [Fintype.card_coe]; exact cap) z
    (fun i => active i.val (Finset.mem_compl.mp i.property))

theorem split_many [Fintype H] (rep : Formula H h a b) (broad : Broad h)
    (n : Fintype.card I ≤ 16) (cube : Cube H) : 4 ≤ (marked H).card := by
  obtain ⟨_,J,inst,g,_,_,_,_,S,size,part,hit⟩ :=
    splitting rep (by rw [cube.w]; omega) (by rw [cube.dim,cube.w]; decide) cube.free
      (no_small rep broad cube.w cube.ht n)
  have at_one (j : J) (i : I) (m : i ∈ S j) (k : J) :
      h (g k) i = if k = j then 1 else 0 := by
    split
    · next e => subst k; exact (binary_scalar _).resolve_left ((hit j i).mp m)
    next ne =>
      obtain ⟨z,_,q⟩ := part i
      exact of_not_not fun p => ne ((q k ((hit k i).mpr p)).trans (q j m).symm)
  have eq (i : I) : h (∑ k, g k) i = 1 := by
    obtain ⟨j,m,_⟩ := part i
    rw [map_sum,Finset.sum_apply]
    simp_rw [at_one j i m]
    simp
  let z := fun j => (∑ k, g k) + g j
  have rank (j : J) : rk (z j).val = 3 := by
    obtain ⟨i,m⟩ := Finset.card_pos.mp (show 0 < (S j).card by rw [size]; decide)
    let l := (LinearMap.proj i).comp h
    have nl : l ≠ 0 := fun e => (hit j i).mp m (DFunLike.congr_fun e (g j))
    have low : 3 ≤ rk (z j).val := by
      apply active_kernel rep broad n cube.dim (z j) l nl _ (size j)
      · intro d p
        apply g.ext
        intro k
        exact (at_one j d p k).trans (at_one j i m k).symm
      · intro d p
        change h ((∑ k, g k) + g j) d ≠ 0
        rw [map_add,Pi.add_apply,eq,of_not_not (fun e => p ((hit j d).mpr e)),add_zero]
        exact one_ne_zero
      change h ((∑ k, g k) + g j) i = 0
      rw [map_add,Pi.add_apply,eq,at_one j i m j,ite_eq_left rfl,twice]
    exact le_antisymm ((rank_le (z j)).trans_eq cube.w) low
  have sub : Finset.univ.image z ⊆ marked H := by
    intro x m
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp m
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,rank _⟩
  have inj : Function.Injective z := fun _ _ e => g.injective (add_left_cancel e)
  have bound := Finset.card_le_card sub
  rwa [Finset.card_image_of_injective _ inj,Finset.card_univ,← finrank_eq_card_basis g,
    cube.dim] at bound
end

-- InvPairPivots
/-! Choose both sets of pivots inside a prescribed active support, then lift their corrections to the entire formula. -/
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)}
    {u v t : V} {H K Z : Space} {s p : Finset I}

omit [Fintype I] in
theorem solve_lift (b : M →ₗ[F] (I → F)) (x : V →ₗ[F] (I → F))
    (s : Finset I) (bij : Function.Bijective ((readAt s).comp x.range.subtype)) :
    ∃ d : M →ₗ[F] V, ∀ v i, i ∈ s → b v i = x (d v) i := by
  obtain ⟨d,e⟩ := solve_on b x.range.subtype s bij
  obtain ⟨r,hr⟩ := LinearMap.exists_rightInverse_of_surjective x.rangeRestrict
    (LinearMap.range_eq_top.mpr (by rintro ⟨_,y,rfl⟩; exact ⟨y,rfl⟩))
  refine ⟨r.comp d,?_⟩
  intro v i m
  have l : x (r (d v)) = (d v).val := congrArg Subtype.val (DFunLike.congr_fun hr (d v))
  rw [LinearMap.comp_apply,l]
  exact e v i m

theorem choose_six (x y : V →ₗ[F] (I → F)) (h : H →ₗ[F] (I → F))
    (active : ∀ i, ∃ z, h z i ≠ 0)
    (cross : ∀ z p q, tri (h z) (x p) (y q) = 0)
    (l : 3 ≤ finrank F x.range) (r : 3 ≤ finrank F y.range) (a b : M →ₗ[F] (I → F)) :
    ∃ (p : Finset I) (d e : M →ₗ[F] V), 6 ≤ p.card ∧
      ∀ i ∈ p, (∀ A, a A i = x (d A) i) ∨ (∀ B, b B i = y (e B) i) := by
  obtain ⟨s,-,cs,bs⟩ :=
    information x.range.subtype _ (all_detect x.range.injective_subtype)
  have core : ∀ z (p : x.range) (q : y.range), tri (h z) p.val q.val = 0 := by
    rintro z ⟨_,p,rfl⟩ ⟨_,q,rfl⟩
    exact cross z p q
  obtain ⟨t,ht,ct,bt⟩ := information y.range.subtype _
    (residual_detects h x.range.subtype y.range.subtype active core
      y.range.injective_subtype s bs.2)
  obtain ⟨dx,hdx⟩ := solve_lift a x s bs
  obtain ⟨dy,hdy⟩ := solve_lift b y t bt
  have dis : Disjoint s t :=
    Finset.disjoint_left.mpr fun _ hi hj => Finset.mem_compl.mp (ht hj) hi
  refine ⟨s ∪ t,dx,dy,by rw [Finset.card_union_of_disjoint dis]; omega,?_⟩
  intro i m
  rcases Finset.mem_union.mp m with e|e
  · exact .inl (fun A => hdx A i e)
  exact .inr (fun B => hdy B i e)

variable (f : Setup a b c u v) (nt : t ≠ 0) (sub : Z ≤ neighbour b c u v)
    (kt : t ∈ orth Z)
include f nt sub kt

theorem prescribed (le : H ≤ Z) (hp : IsSupport (c.domRestrict H) p) (n : 20 ≤ p.card)
    (ps : p ⊆ s) (fit : Fits c Z s) :
    ∃ (q : Finset I) (a' b' : M →ₗ[F] (q → F)),
      q.card + 6 ≤ s.card ∧ (q ∩ p).card + 6 ≤ p.card ∧
      Formula Z ((readAt q).comp (c.domRestrict Z)) a' b' := by
  let l := (readAt p).comp a
  let r := (readAt p).comp b
  let h := (readAt p).comp (c.domRestrict H)
  let x := l.comp (imageRuling t)
  let y := r.comp (ruling u)
  have xl : 3 ≤ finrank F x.range := (pivot_counts (f.pa t nt).2 f.card p).2 n
  have yl : 3 ≤ finrank F y.range := (pivot_counts (f.pb u f.row).1 f.card p).2 n
  have cross (z : H) (j k : V) : tri (h z) (x j) (y k) = 0 :=
    (restricted_identity f.exact H p hp z (imageRuling t j) (ruling u k)).symm.trans
      (common_kills t j _ z.val (mem_orth.mp kt _ (le z.property)))
  obtain ⟨w,d,e,sz,zero⟩ := choose_six x y h (fun i => (hp i).mp i.property) cross xl yl l r
  let P := w.image Subtype.val
  have inP : P ⊆ p := by intro i m; obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp m; exact j.property
  let q := s \ P
  have card : P.card = w.card := Finset.card_image_of_injective _ Subtype.val_injective
  have small := Finset.card_sdiff_add_card_eq_card inP
  have high := Finset.card_sdiff_add_card_eq_card (inP.trans ps)
  have low := Finset.card_le_card (show q ∩ p ⊆ p \ P from fun i m =>
    Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp m).2,
      (Finset.mem_sdiff.mp (Finset.mem_inter.mp m).1).2⟩)
  let a' := a - a.comp ((imageRuling t).comp d)
  let b' := b - b.comp ((ruling u).comp e)
  refine ⟨q,(readAt q).comp a',(readAt q).comp b',by unfold q; omega,by omega,?_⟩
  intro z A B
  have eq : trABC A B z.val = tri (c z.val) (a' A) (b' B) := by
    have whole (A B : M) : trABC A B z.val = tri (c z.val) (a A) (b B) :=
      (trace_cycle z.val A B).symm.trans (f.exact.cycle.cycle _ _ _)
    have hz (j : V) (B : M) : tri (c z.val) (a (imageRuling t j)) (b B) = 0 :=
      (whole _ _).symm.trans (common_kills t j B z.val (mem_orth.mp kt _ z.property))
    have hr (A : M) (k : V) : tri (c z.val) (a A) (b (ruling u k)) = 0 :=
      (whole _ _).symm.trans (Audit43.kills A u k ⟨z.val,
        LinearMap.mem_ker.mpr (f.kills (sub z.property))⟩)
    rw [whole]
    change tri (c z.val) _ _ = tri (c z.val)
      (a A - a (imageRuling t (d A))) (b B - b (ruling u (e B)))
    unfold tri at hz hr ⊢
    simp only [Pi.sub_apply,mul_sub,sub_mul,Finset.sum_sub_distrib,hz,hr,sub_zero]
  rw [eq]
  unfold tri
  refine Eq.trans ?_ (Finset.sum_subtype q (fun _ => Iff.rfl) (fun i => c z.val i * a' A i * b' B i))
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro i _ ni
  by_cases m : i ∈ s
  · have mem : i ∈ P := of_not_not (fun k => ni (Finset.mem_sdiff.mpr ⟨m,k⟩))
    obtain ⟨j,mj,rfl⟩ := Finset.mem_image.mp mem
    rcases zero j mj with u₁|u₂
    · have z₁ : a' A j.val = 0 := sub_eq_zero.mpr (u₁ A)
      simp [z₁]
    have z₂ : b' B j.val = 0 := sub_eq_zero.mpr (u₂ B)
    simp [z₂]
  simp [fit _ z.property i m]
end

-- InvPairNo22
/-! A five-space on at most 25 positions has no four-space on 22. A single pivot choice suffices. -/
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)}
    {u v t : V} {H K Z : Space} {s p : Finset I}

omit [Fintype I] in
theorem no_ruling (pc : Profile23 c) (fit : Fits c H s) (cap : s.card ≤ 22) : NoRuling H := by
  intro K le rp
  obtain ⟨x,P,nx,d,e|e⟩ := rp
  · have := (pc x nx).1.1 P d s (fun z => fit _ (le (e.symm ▸
      (LinearMap.mem_range_self ((ruling x).domRestrict P) z))))
    omega
  have := (pc x nx).2.1 P d s (fun z => fit _ (le (e.symm ▸
    (LinearMap.mem_range_self ((imageRuling x).domRestrict P) z))))
  omega

omit [Fintype I] in
theorem restricted [Fintype H] {q : Finset I} {a' b' : M →ₗ[F] (q → F)}
    (rep : Formula Z ((readAt q).comp (c.domRestrict Z)) a' b') (base : Base Z) (w : width Z = 3)
    (cap : q.card ≤ 19) (le : H ≤ Z) (cube : Cube H) (fit : Fits c H p)
    (small : (q ∩ p).card ≤ 16) : 4 ≤ (marked H).card := by
  let g := (readAt q).comp (c.domRestrict Z)
  let h := g.comp (Submodule.inclusion le)
  let r := Finset.univ.filter fun i => ∃ z, h z i ≠ 0
  have hr : IsSupport h r := fun i => by simp [r]
  have sub : r.image Subtype.val ⊆ q ∩ p := by
    intro i m
    obtain ⟨j,n,rfl⟩ := Finset.mem_image.mp m
    obtain ⟨z,k⟩ := (hr j).mp n
    exact Finset.mem_inter.mpr ⟨j.property,of_not_not (fun e => k (fit _ z.property _ e))⟩
  have dr := (Finset.card_le_card sub).trans small
  rw [Finset.card_image_of_injective _ Subtype.val_injective] at dr
  have loc : Formula H h a' b' := fun z => rep (Submodule.inclusion le z)
  exact split_many (short_identity loc hr)
    (lift_broad rep base w (by rw [Fintype.card_coe]; exact cap) le hr)
    (by rw [Fintype.card_coe]; exact dr) cube

theorem no22 (f : Setup a b c u v) (nt : t ≠ 0) (sub : Z ≤ neighbour b c u v)
    (kt : t ∈ orth Z) (fit : Fits c Z s) (d : 5 ≤ finrank F Z) (cap : s.card ≤ 25)
    (le : H ≤ Z) (dim : finrank F H = 4) (fh : Fits c H p) : 23 ≤ p.card := by
  by_contra! bad
  obtain ⟨inst,_⟩ := binary_size H
  obtain ⟨l,k⟩ := limits f nt sub kt
  have sub' := le.trans sub
  have kt' := cut_orth le kt
  obtain ⟨j,y⟩ := (four_space f nt sub' kt' fh dim.ge).2 (by omega)
  have w := le_antisymm l (j.trans (width_mono le))
  have h := le_antisymm k (y.trans (height_mono le))
  have cube : Cube H :=
    ⟨dim,le_antisymm ((width_mono le).trans l) j,
      le_antisymm ((height_mono le).trans k) y,no_ruling f.pc fh (by omega)⟩
  have low := (profile24 f nt sub' kt' fh).2.1 (by omega)
  have base : Base Z := by
    obtain ⟨r,hr,rs⟩ := trim fit
    have lim := (Finset.card_le_card rs).trans cap
    have ok : Fits c Z r := fun x m => on_actual hr ⟨x,m⟩
    have more := five_space f nt sub kt ok d
    obtain ⟨q,a',b',n,rep⟩ := reduce f nt sub kt hr (by omega)
    exact full_base f nt sub kt hr lim d w h (by omega) rep
  obtain ⟨r,hr,rp⟩ := trim fh
  have lim := Finset.card_le_card rp
  have ok : Fits c H r := fun x m => on_actual hr ⟨x,m⟩
  have n := (four_space f nt sub' kt' ok dim.ge).1
  have rs : r ⊆ s := by
    intro i m
    obtain ⟨z,q⟩ := (hr i).mp m
    exact of_not_not (fun e => q (fit _ (le z.property) i e))
  obtain ⟨q,a',b',size,small,rep⟩ := prescribed f nt sub kt le hr (by omega) rs fit
  have := restricted rep base w (by omega) le cube ok (by omega)
  omega
end

end Audit43.Binary.Eight.InvPair
end

noncomputable section
namespace Audit43.Binary.Eight.InvPair
open Module Expansion Costing Twenty Nineteen Eighteen TwentyOne TwentyTwo TwentyThree Square
open scoped Classical
open Block Fixed

-- InvPairBiased
/-! Actual multiplicities, hyperplane support, and moments on a subspace of the square. -/
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)}
    {u v t w : V} {H K Z : Space} {s p : Finset I}

abbrev label (c : M →ₗ[F] (I → F)) (H : Space) (i : I) :=
  (LinearMap.proj i).comp (c.domRestrict H)

abbrev copies (c : M →ₗ[F] (I → F)) (H : Space) (p : Finset I) :=
  mult p (label c H)

abbrev cut (l : H →ₗ[F] F) := l.ker.map H.subtype

theorem cut_le (l : H →ₗ[F] F) : cut l ≤ H := H.map_subtype_le _

theorem cut_size {l : H →ₗ[F] F} (n : l ≠ 0) : finrank F (cut l) + 1 = finrank F H := by
  rw [cut,Submodule.finrank_map_subtype_eq]
  exact Dual.finrank_ker_add_one_of_ne_zero n

omit [Fintype I] in
theorem reduced_fit (fit : Fits c H p) (l : H →ₗ[F] F) :
    ∃ r : Finset I, Fits c (cut l) r ∧ (r.card : ℤ) + copies c H p l = p.card := by
  let r := p.filter fun i => ¬label c H i = l
  refine ⟨r,?_,?_⟩
  · rintro _ ⟨x,m,rfl⟩ i n
    by_cases u : i ∈ p
    · have e : label c H i = l := of_not_not (fun k => n (Finset.mem_filter.mpr ⟨u,k⟩))
      exact (DFunLike.congr_fun e x).trans (LinearMap.mem_ker.mp m)
    exact fit _ x.property i u
  unfold copies mult r
  rw [Finset.sum_boole]
  have := Finset.card_filter_add_card_filter_not (s:=p) (fun i => label c H i = l)
  omega

variable [Fintype H]

def Paid (c : M →ₗ[F] (I → F)) (H : Space) [Fintype H] :=
  18 * ((marked H).card : ℤ) - 14 ≤ ∑ x ∈ marked H, (weight c x.val : ℤ)

theorem paid (f : Setup a b c u v) (nt : t ≠ 0) (sub : H ≤ neighbour b c u v)
    (kt : t ∈ orth H) (nw : w ≠ 0) (common : ∀ x ∈ H, rk x = 3 → w ∈ partners a c t x) :
    Paid c H := by
  have g := marked_window f nt sub kt
  have l := g.fourteen nw (Finset.Subset.refl _) (fun x m =>
    common x (mem_as_set.mp m).1 (mem_as_set.mp m).2)
  rw [as_set_card,as_set,Finset.sum_image H.injective_subtype.injOn] at l
  exact l

omit [Fintype H] in
theorem paid_sub (f : Setup a b c u v) (nt : t ≠ 0) (sub : H ≤ neighbour b c u v)
    (kt : t ∈ orth H) (nw : w ≠ 0) (common : ∀ x ∈ H, rk x = 3 → w ∈ partners a c t x)
    [Fintype K] (le : K ≤ H) : Paid c K :=
  paid f nt (le.trans sub) (cut_orth le kt) nw (fun x p => common x (le p))

theorem outside : (0 : H) ∉ marked H := by
  intro m
  have h := (Finset.mem_filter.mp m).2
  have e : ev (evaluate H).range (0:H) = 0 := by
    apply LinearMap.ext
    intro x
    change x.val 0 = 0
    exact map_zero _
  rw [← ambient_rank,xr,e,LinearMap.range_zero,finrank_bot] at h
  omega

theorem bias_cut (l : H →ₗ[F] F) [Fintype (cut l)] :
    bias (marked H) l = 2 * ((marked (cut l)).card : ℤ) - (marked H).card := by
  let S := (marked H).filter fun x => ¬l x = 1
  have eq : S.image H.subtype = as_set (cut l) := by
    ext x
    rw [mem_as_set]
    constructor
    · intro m
      obtain ⟨y,p,rfl⟩ := Finset.mem_image.mp m
      obtain ⟨a,b⟩ := Finset.mem_filter.mp p
      exact ⟨⟨y,LinearMap.mem_ker.mpr ((binary_scalar _).resolve_right b),rfl⟩,
        (Finset.mem_filter.mp a).2⟩
    rintro ⟨⟨y,m,rfl⟩,r⟩
    refine Finset.mem_image.mpr ⟨y,Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,r⟩,?_⟩,rfl⟩
    rw [LinearMap.mem_ker.mp m]; exact zero_ne_one
  have sz := congrArg Finset.card eq
  rw [Finset.card_image_of_injective _ H.injective_subtype,as_set_card] at sz
  have := Finset.card_filter_add_card_filter_not (s:=marked H) (fun x => l x = 1)
  unfold S at sz
  rw [bias_count]
  omega

theorem actual [Fintype (H →ₗ[F] F)] (loss : Paid c H) (hp : IsSupport (c.domRestrict H) p)
    {n : ℕ} (cap : p.card ≤ n) :
    Moments (Finset.univ.erase 0) (marked H).card (2^finrank F H)
      (bias (marked H)) (copies c H p) ∧
    Limit (Finset.univ.erase 0) (marked H).card n (bias (marked H)) (copies c H p) := by
  have d : Fintype.card (H →ₗ[F] F) = 2 ^ finrank F H := by
    rw [cardF,finrank_linearMap_self]
  have active (i) (m : i ∈ p) : label c H i ≠ 0 := by
    obtain ⟨x,n⟩ := (hp i).mp m
    exact fun eq => n (DFunLike.congr_fun eq x)
  have eq (x : H) (_ : x ∈ marked H) : Block.hits p (label c H) x = (weight c x.val : ℤ) := by
    rw [support_sum (show onSet p (c x.val) from on_actual hp x),Nat.cast_sum]
    rfl
  have h := reduced (marked H) p (label c H) outside active
    (show (p.card : ℤ) ≤ (n : ℤ) by omega) (by rw [Finset.sum_congr rfl eq]; exact loss) d
  rw [Nat.cast_pow,Nat.cast_ofNat] at h
  exact h
end

-- InvPairTangents
/-! The signed contribution of a fourth copy is controlled by the 22-position bound on its kernel. -/
section
variable {L : Type} {B : Finset L} {r : ℤ} {b m : L → ℤ}

theorem five26' (facts : Moments B r 32 b m) (budget : Limit B r 26 b m)
    (copies : ∀ i ∈ B, m i ≤ 4) (four : ∀ i ∈ B, m i = 4 → b i ≤ 6-r)
    (step : ∀ i ∈ B, b i % 4 = r % 4) (even : r % 2 = 0) : r ≤ 12 := by
  by_contra! high
  rcases (show r % 4 = 0 ∨ r % 4 = 2 by omega) with z|z
  · have t := compare facts budget 3 12 8 0 0 (by decide) (by decide) (by
      intro i h
      by_cases k : m i = 4
      · have := four i h k
        have := tangent (b i) (-8)
        rw [k]
        omega
      have lo := facts.ok i h
      have := copies i h
      have := four_zero (b i) (m i) 3 lo (by omega) ((step i h).trans z)
      omega)
    have := tangent r 16
    omega
  have t := compare facts budget 3 0 8 12 16 (by decide) (by decide) (by
    intro i h
    by_cases k : m i = 4
    · have := four i h k
      have := step i h
      have := tangent (b i) (-10)
      rw [k]
      omega
    have lo := facts.ok i h
    have := copies i h
    have := four_two (b i) (m i) 3 lo (by omega) ((step i h).trans z)
    omega)
  have := tangent r 14
  omega

theorem five27' (facts : Moments B r 32 b m) (budget : Limit B r 27 b m)
    (copies : ∀ i ∈ B, m i ≤ 5) (five : ∀ i ∈ B, m i = 5 → b i ≤ 6-r) : r ≤ 23 := by
  by_contra! high
  have g := compare facts budget 1 0 2 0 4 (by decide) (by decide) (by
    intro i h
    have a := facts.ok i h
    have z := copies i h
    by_cases k : m i = 5
    · have := five i h k
      have := tangent (b i) (-10)
      rw [k]
      omega
    have x := tangent (b i) (-m i)
    have t := mul_le_mul_of_nonneg_left (show m i ≤ 4 by omega) a
    rw [neg_mul_neg,mul_neg,neg_mul,mul_assoc] at x
    omega)
  have := tangent r 24
  omega

theorem seven27' (facts : Moments B r 128 b m) (budget : Limit B r 27 b m)
    (copies : ∀ i ∈ B, m i ≤ 1) (step : ∀ i ∈ B, b i % 4 = r % 4)
    (even : r % 2 = 0) : r ≤ 31 := by
  by_cases z : r % 4 = 0
  · exact seven27 facts budget copies (fun i h => (step i h).trans z)
  have g := compare facts budget 1 4 24 (-4) 96 (by decide) (by decide) (by
    intro i h
    have opt : m i = 0 ∨ m i = 1 := by have := facts.ok i h; have := copies i h; omega
    have := tangent (b i) 2
    have := tangent (b i) (-10)
    rcases opt with k|k <;> rw [k] <;> omega)
  have := tangent r 34
  omega
end

-- InvPairFive
/-! Dimension five, using the stronger hyperplane support only for the 25-position case. -/
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)}
    {u v t w : V} {H K Z : Space} {s p : Finset I}

variable [Fintype H]

theorem even_mod (w : width H ≤ 3) (h : height H ≤ 3) (d : 4 ≤ finrank F H) :
    ((marked H).card : ℤ) % 2 = 0 := by
  have := even_card w h d
  omega

variable (f : Setup a b c u v) (nt : t ≠ 0) (sub : H ≤ neighbour b c u v)
    (kt : t ∈ orth H) (loss : Paid c H)
include f nt sub kt loss

theorem dim5_25 (fit : Fits c H s) (d : finrank F H = 5) (cap : s.card ≤ 25) :
    (marked H).card ≤ 6 := by
  obtain ⟨inst,_⟩ := binary_size (H →ₗ[F] F)
  obtain ⟨p,hp,ps⟩ := trim fit
  have lim := (Finset.card_le_card ps).trans cap
  have ok : Fits c H p := fun x m => on_actual hp ⟨x,m⟩
  obtain ⟨w,h⟩ := limits f nt sub kt
  obtain ⟨facts,budget⟩ := actual loss hp lim
  rw [d,show (2:ℤ)^5 = 32 by decide] at facts
  have hi (l : H →ₗ[F] F) (m : l ∈ Finset.univ.erase 0) : copies c H p l ≤ 2 := by
    have k := cut_size (Finset.mem_erase.mp m).1
    obtain ⟨r,fr,sz⟩ := reduced_fit ok l
    have := no22 f nt sub kt fit d.ge cap (cut_le l) (by omega) fr
    omega
  have := five25 facts budget hi (fun l _ => bias_step w h d.ge l)
    (even_mod w h (by omega))
  omega

theorem dim5_up {n : ℕ} (fit : Fits c H s) (d : finrank F H = 5)
    (cap : s.card ≤ n) (opt : n = 26 ∨ n = 27) :
    (n = 26 → (marked H).card ≤ 12) ∧ (n = 27 → (marked H).card ≤ 22) := by
  obtain ⟨inst,_⟩ := binary_size (H →ₗ[F] F)
  obtain ⟨p,hp,ps⟩ := trim fit
  have lim := (Finset.card_le_card ps).trans cap
  have ok : Fits c H p := fun x m => on_actual hp ⟨x,m⟩
  obtain ⟨w,h⟩ := limits f nt sub kt
  obtain ⟨facts,budget⟩ := actual loss hp lim
  rw [d,show (2:ℤ)^5 = 32 by decide] at facts
  have step := bias_step w h d.ge
  have even := even_mod w h (by omega)
  have hi (l : H →ₗ[F] F) (m : l ∈ Finset.univ.erase 0) :
      copies c H p l ≤ (n : ℤ)-22 ∧
      (copies c H p l = (n : ℤ)-22 →
        bias (marked H) l ≤ 6-((marked H).card : ℤ)) := by
    have k := cut_size (Finset.mem_erase.mp m).1
    obtain ⟨r,fr,sz⟩ := reduced_fit ok l
    have inc := (cut_le l).trans sub
    have kill := cut_orth (cut_le l) kt
    have low := (four_space f nt inc kill fr (by omega)).1
    refine ⟨by omega,?_⟩
    intro eq
    obtain ⟨it,_⟩ := binary_size (cut l)
    have := (profile24 f nt inc kill fr).2.1 (by omega)
    rw [bias_cut l]
    omega
  rcases opt with rfl|rfl
  · have := five26' facts budget (fun i m => (hi i m).1) (fun i m => (hi i m).2)
      (fun i _ => step i) even
    omega
  have := five27' facts budget (fun i m => (hi i m).1) (fun i m => (hi i m).2)
  omega
end

-- InvPairLarge
/-! Applications of the moment bounds in dimensions six and seven. -/
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)}
    {u v t w : V} {H K Z : Space} {s p : Finset I}

theorem mult_bound (f : Setup a b c u v) (nt : t ≠ 0) (sub : H ≤ neighbour b c u v)
    (kt : t ∈ orth H) (fit : Fits c H p) (d : 6 ≤ finrank F H)
    (l : H →ₗ[F] F) (n : l ≠ 0) : copies c H p l + finrank F H + 19 ≤ (p.card : ℤ) := by
  have k := cut_size n
  obtain ⟨r,fr,sz⟩ := reduced_fit fit l
  have := large_space f nt ((cut_le l).trans sub) (cut_orth (cut_le l) kt) fr (by omega)
  omega

variable [Fintype H]
variable (f : Setup a b c u v) (nt : t ≠ 0) (sub : H ≤ neighbour b c u v)
    (kt : t ∈ orth H) (nw : w ≠ 0) (common : ∀ x ∈ H, rk x = 3 → w ∈ partners a c t x)
include f nt sub kt nw common

theorem dim6_26 (fit : Fits c H s) (d : finrank F H = 6) (cap : s.card ≤ 26) :
    (marked H).card ≤ 12 := by
  obtain ⟨inst,_⟩ := binary_size (H →ₗ[F] F)
  obtain ⟨p,hp,ps⟩ := trim fit
  have lim := (Finset.card_le_card ps).trans cap
  have ok : Fits c H p := fun x m => on_actual hp ⟨x,m⟩
  obtain ⟨w,h⟩ := limits f nt sub kt
  obtain ⟨facts,budget⟩ := actual (paid f nt sub kt nw common) hp lim
  rw [d,show (2:ℤ)^6 = 64 by decide] at facts
  have hi (l : H →ₗ[F] F) (m : l ∈ Finset.univ.erase 0) : copies c H p l ≤ 1 := by
    have := mult_bound f nt sub kt ok d.ge l (Finset.mem_erase.mp m).1
    omega
  have := six26 facts budget hi (even_mod w h (by omega))
  omega

theorem dim6_27 (fit : Fits c H s) (d : finrank F H = 6) (cap : s.card ≤ 27) :
    (marked H).card ≤ 22 := by
  obtain ⟨inst,_⟩ := binary_size (H →ₗ[F] F)
  obtain ⟨p,hp,ps⟩ := trim fit
  have lim := (Finset.card_le_card ps).trans cap
  have ok : Fits c H p := fun x m => on_actual hp ⟨x,m⟩
  obtain ⟨w,h⟩ := limits f nt sub kt
  obtain ⟨facts,budget⟩ := actual (paid f nt sub kt nw common) hp lim
  rw [d,show (2:ℤ)^6 = 64 by decide] at facts
  have hi (l : H →ₗ[F] F) (m : l ∈ Finset.univ.erase 0) : copies c H p l ≤ 2 := by
    have := mult_bound f nt sub kt ok d.ge l (Finset.mem_erase.mp m).1
    omega
  have last (l : H →ₗ[F] F) (m : l ∈ Finset.univ.erase 0) (e : copies c H p l = 2) :
      bias (marked H) l ≤ 12-((marked H).card : ℤ) := by
    obtain ⟨it,_⟩ := binary_size (cut l)
    have k := cut_size (Finset.mem_erase.mp m).1
    obtain ⟨r,fr,sz⟩ := reduced_fit ok l
    have pay := paid_sub f nt sub kt nw common (cut_le l)
    have := dim5_25 f nt ((cut_le l).trans sub) (cut_orth (cut_le l) kt) pay fr
      (by omega) (by omega)
    rw [bias_cut l]
    omega
  have := six27 facts budget hi last
  have := even_mod w h (by omega)
  omega

theorem dim7_27 (fit : Fits c H s) (d : finrank F H = 7) (cap : s.card ≤ 27) :
    (marked H).card ≤ 31 := by
  obtain ⟨inst,_⟩ := binary_size (H →ₗ[F] F)
  obtain ⟨p,hp,ps⟩ := trim fit
  have lim := (Finset.card_le_card ps).trans cap
  have ok : Fits c H p := fun x m => on_actual hp ⟨x,m⟩
  obtain ⟨w,h⟩ := limits f nt sub kt
  obtain ⟨facts,budget⟩ := actual (paid f nt sub kt nw common) hp lim
  rw [d,show (2:ℤ)^7 = 128 by decide] at facts
  have hi (l : H →ₗ[F] F) (m : l ∈ Finset.univ.erase 0) : copies c H p l ≤ 1 := by
    have := mult_bound f nt sub kt ok (by omega) l (Finset.mem_erase.mp m).1
    omega
  have := seven27' facts budget hi (fun i _ => bias_step w h (by omega) i) (even_mod w h (by omega))
  omega
end

-- InvPairProfile
/-! Profile at 25 to 27 positions for every common-kernel space invisible to a fixed opposite direction. -/
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)}
    {u v t w : V} {H K Z : Space} {s p : Finset I}

variable [Fintype H]
variable (f : Setup a b c u v) (nt : t ≠ 0) (sub : H ≤ neighbour b c u v)
    (kt : t ∈ orth H) (nw : w ≠ 0) (common : ∀ x ∈ H, rk x = 3 → w ∈ partners a c t x)
include f nt sub kt nw common

theorem profile (fit : Fits c H s) :
    (s.card ≤ 25 → (marked H).card ≤ 6) ∧
    (s.card ≤ 26 → (marked H).card ≤ 12) ∧
    (s.card ≤ 27 → (marked H).card ≤ 22 ∨
      (finrank F H = 7 ∧ (marked H).card ≤ 31)) := by
  have loss := paid f nt sub kt nw common
  obtain ⟨h,k⟩ := limits f nt sub kt
  by_cases small : finrank F H ≤ 4
  · have := small_universal h k small
    exact ⟨fun cap => small25 f nt sub kt fit cap small,fun _ => this,fun _ => .inl (by omega)⟩
  have lim := large_space f nt sub kt fit (by omega)
  by_cases five : finrank F H = 5
  · exact ⟨dim5_25 f nt sub kt loss fit five,
      fun cap => (dim5_up f nt sub kt loss fit five cap (.inl rfl)).1 rfl,
      fun cap => .inl ((dim5_up f nt sub kt loss fit five cap (.inr rfl)).2 rfl)⟩
  by_cases six : finrank F H = 6
  · exact ⟨by omega,dim6_26 f nt sub kt nw common fit six,
      fun cap => .inl (dim6_27 f nt sub kt nw common fit six cap)⟩
  refine ⟨by omega,by omega,?_⟩
  intro cap
  have d : finrank F H = 7 := by omega
  exact .inr ⟨d,dim7_27 f nt sub kt nw common fit d cap⟩
end

end Audit43.Binary.Eight.InvPair
end

noncomputable section
namespace Audit43.Binary.Eight.Block
open Module Expansion Costing Twenty Nineteen Eighteen TwentyOne TwentyTwo TwentyThree Square Fixed
open scoped Classical
open Geo

-- SweepSpace
/-! The invertibles of the actual intersection are precisely the disjoint tests counted at a direction. -/
section
variable {X Y : Type} [AddCommGroup X] [Module F X] [AddCommGroup Y] [Module F Y]
    [FiniteDimensional F X] [FiniteDimensional F Y]

variable {I : Type} [Fintype I] {c : M →ₗ[F] (I → F)}
    {j : MatL (MatL X Y) M} {s : Finset I}

variable [Fintype (MatL X Y)] {a b : M →ₗ[F] (I → F)} {u v t w : V}

abbrev swept (j : MatL (MatL X Y) M) (a b c : M →ₗ[F] (I → F)) (u v t w : V) :=
  sectionOf j c (mark a b u v t w)

theorem back_mark {x : M} (m : x ∈ neighbour b c u v)
    (z : x ∈ away c (mark a b u v t w)) : w ∈ partners a c t x := by
  apply LinearMap.mem_ker.mpr
  funext i
  have e : c x i.val = 1 := (Finset.mem_filter.mp i.property).2
  have f : i.val ∈ free b u v := by
    apply Finset.mem_compl.mpr
    intro n
    exact one_ne_zero (e.symm.trans (away_iff.mp m _ n))
  change rowA a t w i.val = 0
  apply (binary_scalar _).resolve_right
  intro hit
  exact one_ne_zero (e.symm.trans (away_iff.mp z _ (Finset.mem_filter.mpr ⟨f,hit⟩)))

namespace Model
variable (g : Model j c (free b u v)) (W : Window a b c u v t (invertibles j))
include g W

omit W [Fintype (MatL X Y)] [FiniteDimensional F X] [FiniteDimensional F Y] in
theorem in_free : j.range ≤ neighbour b c u v := by
  rintro _ ⟨x,rfl⟩
  exact away_iff.mpr fun i m => g.fit x i (Finset.notMem_compl.mpr m)

omit W [FiniteDimensional F X] [FiniteDimensional F Y] in
theorem band_eq (w : V) :
    mates a c t (invertibles j) w = band j c (mark a b u v t w) := by
  ext x
  simp only [mates,band,Finset.mem_filter]
  refine ⟨fun ⟨m,q⟩ => ⟨m,away_iff.mpr (fun i e => off_mark e q)⟩,fun ⟨m,q⟩ => ⟨m,?_⟩⟩
  obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp m
  exact back_mark (g.in_free ⟨y,rfl⟩) q

omit W [FiniteDimensional F X] [FiniteDimensional F Y] in
theorem actual_count (w : V) [Fintype (swept j a b c u v t w)] :
    counts a c t (invertibles j) w = (InvPair.marked (swept j a b c u v t w)).card := by
  suffices e : mates a c t (invertibles j) w = InvPair.as_set (swept j a b c u v t w) by
    rw [counts,e,InvPair.as_set_card]
  rw [g.band_eq]
  ext x
  rw [InvPair.mem_as_set,band,Finset.mem_filter]
  constructor
  · rintro ⟨m,p⟩
    obtain ⟨y,d,rfl⟩ := Finset.mem_image.mp m
    exact ⟨⟨⟨y,rfl⟩,p⟩,(g.rank y).trans (Finset.mem_filter.mp d).2⟩
  rintro ⟨⟨⟨y,rfl⟩,e⟩,r⟩
  exact ⟨Finset.mem_image.mpr ⟨y,Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    (g.rank y).symm.trans r⟩,rfl⟩,e⟩

end Model
end

-- SweepCaps
/-! All five upper bounds and the extra implication at seven, from a genuine square. -/
section
variable {X Y : Type} [AddCommGroup X] [Module F X] [AddCommGroup Y] [Module F Y]
    [FiniteDimensional F X] [FiniteDimensional F Y]

variable {I : Type} [Fintype I] {c : M →ₗ[F] (I → F)}
    {j : MatL (MatL X Y) M} {s : Finset I}

variable [Fintype (MatL X Y)] {a b : M →ₗ[F] (I → F)} {u v t w : V}

namespace Model
variable (g : Model j c (free b u v)) (W : Window a b c u v t (invertibles j))
include g W
variable (kt : t ∈ orth j.range)
include kt

omit [FiniteDimensional F X] [FiniteDimensional F Y] in
theorem sweep_profile (nw : w ≠ 0) :
    let m := projected a b u v t w
    let k := counts a c t (invertibles j) w
    (8 ≤ m → k ≤ 12) ∧ (9 ≤ m → k ≤ 6) ∧ (11 ≤ m → k ≤ 4) ∧ (12 ≤ m → k ≤ 3) ∧
    (m = 7 → k ≤ 22 ∨ (finrank F (swept j a b c u v t w) = 7 ∧ k ≤ 31)) := by
  let H := swept j a b c u v t w
  obtain ⟨_,_⟩ := binary_size H
  have sub : H ≤ neighbour b c u v := fun _ m => g.in_free m.1
  have inner := InvPair.cut_orth (show H ≤ j.range from inf_le_left) kt
  have all (x) (m : x ∈ H) (_ : rk x = 3) : w ∈ partners a c t x :=
    back_mark (sub m) m.2
  have fit : Fits c H (rest a b u v t w) := by
    intro x m i n
    by_cases e : i ∈ free b u v
    · exact away_iff.mp m.2 _ (of_not_not fun k => n (Finset.mem_sdiff.mpr ⟨e,k⟩))
    exact away_iff.mp (sub m) _ (by simpa using e)
  have len : (rest a b u v t w).card + projected a b u v t w ≤ 34 := by
    have p : mark a b u v t w ⊆ free b u v := Finset.filter_subset _ _
    have size := Finset.card_le_card p
    rw [rest,Finset.card_sdiff_of_subset p,projected]
    have l := g.len
    omega
  obtain ⟨_,h₁,h₂,_⟩ := InvPair.profile24 W.setup W.point sub inner fit
  obtain ⟨h₃,h₄,h₅⟩ := InvPair.profile W.setup W.point sub inner nw all fit
  dsimp only
  rw [g.actual_count]
  unfold H at *
  omega

omit kt in
theorem seven_bonus (seven : projected a b u v t w = 7)
    (dim : finrank F (swept j a b c u v t w) = 7)
    (small : counts a c t (invertibles j) w ≤ 31) :
    counts a c t (invertibles j) w ≤ 24 ∧ 92 ≤ ∑ z ∈ dirs V, counts a c t (invertibles j) z := by
  have h : (band j c (mark a b u v t w)).card ≤ 31 := by
    rw [counts,g.band_eq] at small
    exact_mod_cast small
  constructor
  · rw [counts,g.band_eq,g.exact_at_seven dim h]
    decide
  by_contra! p
  have hi := g.total_incidence W
  have lo := g.pos
  have zero := g.ninety W
  have inc : mark a b u v t w ⊆ free b u v := Finset.filter_subset _ _
  exact g.seven_penalty dim h inc (by unfold projected at seven; omega) (by omega) (by omega)

theorem no_square (low : MinimumEight a) : False := by
  apply g.projected_exclusion W low
  · intro z m
    obtain ⟨p,q,r,s,_⟩ := g.sweep_profile W kt (mem_dirs.mp m)
    exact ⟨p,q,r,s⟩
  intro z m sz
  rcases (g.sweep_profile W kt (mem_dirs.mp m)).2.2.2.2 sz with lo|⟨d,h⟩
  · exact Or.inl lo
  exact Or.inr (g.seven_bonus W sz d h)

end Model
end

end Audit43.Binary.Eight.Block
end

noncomputable section
namespace Audit43.Binary.Eight.RowEnd
open Module Expansion Costing Twenty Nineteen Eighteen TwentyOne TwentyTwo TwentyThree Square Fixed
open scoped Classical

-- RowEndGap
/-! Exact vanishing on the independent pairs forces each of three margins to be constant modulo eight. -/
section
variable {D : Type} [AddCommGroup D] [Module F D]
variable {B : ℤ} {g h k : D → ℤ}

/-- The three margins in (135), after multiplying by four and reducing modulo 32. -/
def Margins (B : ℤ) (g h k : D → ℤ) : Prop :=
  ∀ x y z, x+y+z = 0 → ∃ n : ℤ, 4*(g x+h y+k z) = B+32*n

omit [Module F D] in
theorem Margins.rotate (e : Margins B g h k) : Margins B h k g := by
  intro x y z u
  obtain ⟨n,t⟩ := e z x y (by rw [add_assoc,add_comm]; exact u)
  exact ⟨n,by omega⟩

variable [Fintype D]

/-- A translation changes a margin by a constant residue modulo eight.
If nonzero the residue would have to be four, forcing absolute sum at least sixteen. -/
theorem residue (e : Margins B g h k) (d : Fintype.card D = 8)
    (l : ∑ x, |g x| ≤ 12) (a x : D) : 8 ∣ g (a+x) - g x := by
  have rel (y : D) : ∃ n : ℤ, g (a+y) - g y = h a - h 0 + 8*n := by
    obtain ⟨u,p⟩ := e y a (a+y) (by rw [add_comm y a,twice])
    obtain ⟨v,q⟩ := e (a+y) 0 (a+y) (by rw [add_zero,twice])
    exact ⟨v-u,by omega⟩
  obtain ⟨s,S⟩ := rel x
  by_contra bad
  obtain ⟨t,T⟩ := rel (a+x)
  rw [← add_assoc,twice,zero_add] at T
  have high (y : D) (_ : y ∈ Finset.univ) : 4 ≤ |g (a+y)| + |g y| := by
    obtain ⟨u,r⟩ := rel y
    have h1 := le_abs_self (g y)
    have h2 := neg_le_abs (g y)
    have h3 := le_abs_self (g (a+y))
    have h4 := neg_le_abs (g (a+y))
    omega
  have H := Finset.sum_le_sum high
  have z : ∑ y, |g (a+y)| = ∑ y, |g y| :=
    Equiv.sum_comp (Equiv.addLeft a) (fun y => |g y|)
  rw [Finset.sum_add_distrib,z,Finset.sum_const,Finset.card_univ,d,nsmul_eq_mul] at H
  norm_num at H
  omega
end

-- RowEndMargins
/-! At least two of the three margins are constant. This avoids classifying the eight-entry lists. -/
section
variable {D : Type} [Fintype D]

/-- Only two facts about each margin are needed. -/
structure Budget (B : ℤ) (g : D → ℤ) : Prop where
  total : ∑ x, g x = B
  cap : ∑ x, |g x| ≤ 12

variable {g h k : D → ℤ} {B : ℤ}

theorem Budget.small (p : Budget B g) (d : Fintype.card D = 8) :
    ∃ a, -1 ≤ g a ∧ g a ≤ 1 := by
  by_contra! bad
  have hi (x : D) (_ : x ∈ Finset.univ) : 2 ≤ |g x| := by
    have := bad x
    have u := le_abs_self (g x)
    have v := neg_le_abs (g x)
    omega
  have s := Finset.sum_le_sum hi
  rw [Finset.sum_const,Finset.card_univ,d,nsmul_eq_mul] at s
  have t := p.cap
  norm_num at s
  omega

theorem Budget.entry (p : Budget B g) (x : D) :
    |g x| + |B-g x| ≤ 12 := by
  let S := Finset.univ.erase x
  have total : ∑ y ∈ S, g y = B-g x := by
    rw [← p.total]
    exact eq_sub_of_add_eq (Finset.sum_erase_add _ g (Finset.mem_univ x))
  have t := Finset.abs_sum_le_sum_abs g S
  rw [total] at t
  have p' : (∑ y ∈ S, |g y|)+|g x| ≤ 12 := by
    unfold S
    rw [Finset.sum_erase_add _ _ (Finset.mem_univ _)]
    exact p.cap
  omega

variable [AddCommGroup D] [Module F D]

/-- A nonconstant margin has all entries divisible by eight, and total of magnitude eight. -/
theorem nonconstant (d : Fintype.card D = 8) (p : Budget B g)
    (e : Margins B g h k) (n : ¬ ∀ x, g x = g 0) :
    (∀ x, 8 ∣ g x) ∧ (B = 8 ∨ B = -8) := by
  obtain ⟨a,lo,hi⟩ := p.small d
  have r (x : D) : 8 ∣ g x - g a := by
    have := residue e d p.cap (x+a) a
    rwa [add_assoc,twice,add_zero] at this
  have z : g a = 0 := by
    by_contra bad
    apply n
    have one (y : D) : 1 ≤ |g y| := by
      have := r y
      have j := le_abs_self (g y)
      have v := neg_le_abs (g y)
      omega
    have all (x : D) : g x = g a := by
      have T := Finset.sum_le_sum (s := Finset.univ.erase x) (fun y _ => one y)
      rw [Finset.sum_const,Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,d,
        nsmul_eq_mul] at T
      change 7 ≤ (∑ y ∈ Finset.univ.erase x, |g y|) at T
      have P := p.cap
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ x)] at P
      have a1 := r x
      have a2 := le_abs_self (g x)
      have a3 := neg_le_abs (g x)
      omega
    exact fun x => (all x).trans (all 0).symm
  have m (x : D) : 8 ∣ g x := by simpa only [z,sub_zero] using r x
  refine ⟨m,?_⟩
  have s : 8 ∣ B := by rw [← p.total]; exact Finset.dvd_sum (fun x _ => m x)
  obtain ⟨x,hx⟩ : ∃ x, g x ≠ 0 := by
    by_contra! all
    exact n (fun y => (all y).trans (all 0).symm)
  have t := p.entry x
  have v := m x
  have v1 := le_abs_self (g x)
  have v2 := neg_le_abs (g x)
  have w1 := le_abs_self (B-g x)
  have w2 := neg_le_abs (B-g x)
  omega

/-- If two margins are nonconstant, the third margin can have no small entry. -/
theorem two_margins (d : Fintype.card D = 8) (p : Budget B g)
    (q : Budget B h) (r : Budget B k) (e : Margins B g h k)
    (n : ¬ ∀ x, g x = g 0) : ∀ x, h x = h 0 := by
  by_contra m
  obtain ⟨u,size⟩ := nonconstant d p e n
  have v := (nonconstant d q e.rotate m).1
  obtain ⟨a,lo,hi⟩ := r.small d
  obtain ⟨l,s⟩ := e a 0 a (by rw [add_zero,twice])
  have s1 := u a
  have s2 := v 0
  omega
end

-- RowEndLine
/-! A line of seven nonconstant coefficients from the exact equality case. -/
section
variable {D : Type} [AddCommGroup D] [Module F D] [Fintype D]

/-- If the restricted transform vanishes, one of the three lines through the
origin in coefficient space has value one everywhere. -/
theorem line_values {g h k : D → ℤ} {B : ℤ} {A : D × D → ℤ}
    (d : Fintype.card D = 8) (p : Budget B g) (q : Budget B h) (r : Budget B k)
    (c : A (0,0) = 1)
    (eqn : ∀ x y, 64*A (x,y)-8*(g x+h y+k (x+y))+2*B = 0) :
    (∀ x, A (x,0) = 1) ∨ (∀ y, A (0,y) = 1) ∨ (∀ z, A (z,z) = 1) := by
  have e : Margins B g h k := by
    intro x y z h
    rw [(add_zero_iff _ _).mp h |>.symm]
    have := eqn x y
    exact ⟨A (x,y),by omega⟩
  have zero := eqn 0 0
  rw [zero_add] at zero
  by_cases u : ∀ z, k z = k 0
  · by_cases v : ∀ x, g x = g 0
    · left
      intro x
      have := eqn x 0
      rw [v x,u] at this
      omega
    right; left
    have w := two_margins d p q r e v
    intro y
    have := eqn 0 y
    rw [w y,u] at this
    omega
  right; right
  have v := two_margins d r p q e.rotate.rotate u
  have w : ∀ y, h y = h 0 := by
    by_contra j
    exact u (two_margins d q r p e.rotate j)
  intro z
  have := eqn z z
  rw [twice,v z,w z] at this
  omega

variable {L : Type} [Fintype L]

/-- Sum over one fiber, to be used for both marginalization and the
compression of a list of signed characters into its coefficient array. -/
def fiber (u : L → D) (A : L → ℤ) (x : D) : ℤ :=
  ∑ l, if u l = x then A l else 0

omit [Module F D] [AddCommGroup D] in
theorem fiber_total (u : L → D) (A : L → ℤ) :
    ∑ x, fiber u A x = ∑ l, A l := by
  unfold fiber
  rw [Finset.sum_comm]
  simp

omit [Module F D] [AddCommGroup D] in
theorem norm_bound (u : L → D) (A : L → ℤ) :
    ∑ x, |fiber u A x| ≤ ∑ l, |A l| := by
  rw [← fiber_total u (fun l => |A l|)]
  apply Finset.sum_le_sum
  intro x _
  unfold fiber
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
  exact Finset.sum_le_sum (fun l _ => by split <;> simp)

omit [Module F D] [AddCommGroup D] in
theorem fiber_budget (u : L → D) (A : L → ℤ) (n : ∑ l, |A l| ≤ 12) :
    Budget (∑ l, A l) (fiber u A) :=
  ⟨fiber_total _ _, (norm_bound _ _).trans n⟩
end

-- RowEndPairs
/-! Orthogonality on the complement of the two axes and diagonal. -/
section
variable {X : Type} [AddCommGroup X] [Module F X] [Fintype X]

def pairs (X : Type) [Zero X] [Fintype X] : Finset (X × X) :=
  Finset.univ.filter fun z => z.1 ≠ 0 ∧ z.2 ≠ 0 ∧ z.1 ≠ z.2

omit [Module F X] in
theorem pair_sum (u : X × X → ℤ) :
    (∑ z ∈ pairs X, u z) =
      (∑ x, ∑ y, u (x,y)) - (∑ x, u (x,0)) - (∑ y, u (0,y)) -
      (∑ x, u (x,x)) + 2 * u (0,0) := by
  unfold pairs
  rw [Finset.sum_filter,Fintype.sum_prod_type]
  have e (x : X) : (∑ y, if x ≠ 0 ∧ y ≠ 0 ∧ x ≠ y then u (x,y) else 0) =
      (∑ y, u (x,y)) - u (x,0) - u (x,x) -
      (if x = 0 then (∑ y, u (0,y)) -2*u (0,0) else 0) := by
    by_cases h : x = 0
    · subst x; simp; ring
    have atY (y : X) : (if x ≠ 0 ∧ y ≠ 0 ∧ x ≠ y then u (x,y) else 0) =
        u (x,y) - (if y = 0 then u (x,0) else 0) -
        (if y = x then u (x,x) else 0) := by
      by_cases a : y = 0
      · subst y; simp [Ne.symm h]
      by_cases b : y = x
      · subst y; simp [h]
      simp [a,h,b,Ne.symm b]
    simp_rw [atY,Finset.sum_sub_distrib]
    simp [h]
  change (∑ x, ∑ y, if x ≠ 0 ∧ y ≠ 0 ∧ x ≠ y then u (x,y) else 0) = _
  simp_rw [e, Finset.sum_sub_distrib]
  simp
  ring

abbrev Mask (X : Type) [AddCommGroup X] [Module F X] := Frequencies X × Frequencies X

def chi (l : Mask X) (z : X × X) : ℤ := sign (l.1 z.1 + l.2 z.2)

omit [Fintype X] in
theorem chi_mul (l m : Mask X) (z : X × X) : chi l z * chi m z = chi (l+m) z := by
  simp only [chi,Prod.fst_add,Prod.snd_add,LinearMap.add_apply,← sign_add]
  congr 1
  abel

theorem mask_sum (size : Fintype.card X = 8) (l : Mask X) :
    (∑ z ∈ pairs X, chi l z) =
      (if l = 0 then 64 else 0) -
      (if l.1 = 0 then 8 else 0) - (if l.2 = 0 then 8 else 0) -
      (if l.1 + l.2 = 0 then 8 else 0) + 2 := by
  have full : (∑ x, ∑ y, chi l (x,y)) = if l = 0 then 64 else 0 := by
    unfold chi
    simp only [sign_add,← Finset.mul_sum,← Finset.sum_mul,lin_sum,size]
    rcases l with ⟨s,t⟩
    by_cases h : s = 0 <;> by_cases q : t = 0 <;> simp [h,q,Prod.mk_eq_zero]
  have diag : ∑ x, chi l (x,x) = ∑ x, sign ((l.1+l.2) x) := rfl
  rw [pair_sum,full,diag,lin_sum,size]
  have v : sign 0 = 1 := by decide
  simp only [chi,map_zero,add_zero,zero_add,v,lin_sum,size]
  norm_num
end

-- RowEndTransform
/-! The three margins subtract precisely the omitted subspaces in the character transform. -/
section
variable {X : Type} [AddCommGroup X] [Module F X] [Fintype X] [Fintype (Frequencies X)]

def signal (A : Mask X → ℤ) (z : X × X) : ℤ :=
  ∑ l, A l * chi l z

def across (l : Mask X) : Frequencies X := l.1 + l.2

omit [Fintype (Frequencies X)] in
theorem orthogonality (size : Fintype.card X = 8) (l m : Mask X) :
    (∑ z ∈ pairs X, chi l z * chi m z) =
      (if l = m then 64 else 0) -
      (if l.1 = m.1 then 8 else 0) - (if l.2 = m.2 then 8 else 0) -
      (if across l = across m then 8 else 0) + 2 := by
  simp_rw [chi_mul,mask_sum size]
  have eq : (l+m).1 + (l+m).2 = across l + across m := by
    simp only [across,Prod.fst_add,Prod.snd_add]
    abel
  rw [eq]
  simp only [Prod.fst_add,Prod.snd_add,add_zero_iff]

/-- Projection onto the independent pairs in the character basis, equation (134). -/
theorem transform (size : Fintype.card X = 8) (A : Mask X → ℤ) (m : Mask X) :
    (∑ z ∈ pairs X, signal A z * chi m z) =
      64*A m - 8*(fiber Prod.fst A m.1 + fiber Prod.snd A m.2 +
        fiber across A (across m)) + 2*(∑ l, A l) := by
  simp only [signal,Finset.sum_mul,mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum,orthogonality size]
  have piece (x : ℤ) (p : Prop) [Decidable p] :
      x * (if p then 8 else 0) = 8 * (if p then x else 0) := by
    split <;> ring
  simp only [mul_add,mul_sub,piece,Finset.sum_sub_distrib,Finset.sum_add_distrib]
  have center : ∑ l, A l * (if l = m then 64 else 0) = 64*A m := by
    simp [mul_ite,mul_comm]
  rw [center,← Finset.sum_mul]
  simp only [fiber,← Finset.mul_sum]
  ring
end

end Audit43.Binary.Eight.RowEnd
end
