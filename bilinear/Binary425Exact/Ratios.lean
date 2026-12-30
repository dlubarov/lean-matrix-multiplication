import Binary425Exact.Pencils

/-!
# Any two attainable scalars have a ratio of linear polynomials

Suppose the two binary planes dH and cH do not meet. For each of the
sixteen binary vectors choose two lifts, one for each scalar. Their
cross-multiplied differences are sixteen distinct points of a line.
Every visible coordinate therefore takes all sixteen values in dH+cH.
Coordinate ratios preserve this finite set and must be binary. This
forces the first lift to vanish whenever its visible coordinate does,
contradicting the independence of the two choices in that coordinate.
-/

set_option autoImplicit false
noncomputable section
namespace Ratios425
open Binary425 Pencils425 PolynomialLine425 ResidualWords425 Module
open scoped Classical

theorem onto (u v : Bits → R) (mu : ∀ x, u x ∈ H) (mv : ∀ x, v x ∈ H)
    (inj : Function.Injective fun x => (u x,v x)) :
    ∀ s ∈ H, ∀ t ∈ H, ∃ x, u x = s ∧ v x = t := by
  let := Module.finite_of_finite F (M:=↥H)
  let := Fintype.ofFinite ↥H
  have size : Fintype.card ↥H ≤ 4 := by
    let g : F × F → ↥H := fun p => ⟨_,CubicWords425.pencil p.1 p.2⟩
    have sur : Function.Surjective g := by
      intro p
      obtain ⟨a,b,e⟩ := bit p.property
      exact ⟨(a,b),Subtype.ext e.symm⟩
    exact (Fintype.card_le_of_surjective g sur).trans (by simp [F,ZMod.card])
  let f : Bits → ↥H × ↥H := fun x => (⟨u x,mu x⟩,⟨v x,mv x⟩)
  have fi : Function.Injective f := fun x y e =>
    inj (congrArg (fun z : ↥H × ↥H => (z.1.val,z.2.val)) e)
  have eq : Fintype.card Bits = Fintype.card (↥H × ↥H) := by
    refine le_antisymm (Fintype.card_le_of_injective f fi) ?_
    rw [Fintype.card_prod]
    exact (Nat.mul_le_mul size size).trans (by simp [Bits,F,ZMod.card])
  intro s hs t ht
  obtain ⟨x,e⟩ := ((Fintype.bijective_iff_injective_and_card f).mpr ⟨fi,eq⟩).2 (⟨s,hs⟩,⟨t,ht⟩)
  exact ⟨x,congrArg (fun z : ↥H × ↥H => z.1.val) e,congrArg (fun z : ↥H × ↥H => z.2.val) e⟩

def Ratio (c d : R) : Prop := ∃ u ∈ H, ∃ v ∈ H, u ≠ 0 ∧ d * u = c * v

variable {G : Array45} {c d : R}

theorem ratio (hc : Target G c) (hd : Target G d) (nz : c ≠ 0) : Ratio c d := by
  by_contra no
  have uniq {x y : R} (hx : x ∈ H) (hy : y ∈ H) (e : d*x - c*y = 0) : x = 0 := by
    by_contra n
    exact no ⟨x,hx,y,hy,n,sub_eq_zero.mp e⟩
  choose A mA eA using hc.lift
  choose B mB eB using hd.lift
  let D := fun u => d • A u - c • B u
  have line (u) : D u ∈ (act G).ker := by
    rw [LinearMap.mem_ker]
    simp only [D,map_sub,map_smul,eA,eB,smul_comm d c,sub_self]
  have ai : Function.Injective A := by
    intro u v e
    have f := congrArg (act G) e
    rw [eA,eA] at f
    exact bit_inj (smul_right_injective Four nz f)
  have di : Function.Injective D := by
    intro u v e
    apply ai
    funext k
    apply sub_eq_zero.mp
    apply uniq (H.sub_mem (mA u k) (mA v k)) (H.sub_mem (mB u k) (mB v k))
    have f := congrFun e k
    simp only [D,Pi.sub_apply,Pi.smul_apply,smul_eq_mul] at f
    linear_combination f
  obtain ⟨u,nu⟩ := exists_ne (0 : Bits)
  obtain ⟨k,nk⟩ := Function.ne_iff.mp (di.ne nu)
  obtain ⟨z,nz'⟩ : ∃ z, D z k ≠ 0 := by
    by_contra! e
    exact nk ((e u).trans (e 0).symm)
  have proj := projection (hc.kernel nz) k ⟨D z,line z,nz'⟩
  have pick := onto (fun u => A u k) (fun u => B u k) (fun u => mA u k) (fun u => mB u k)
    (fun x y e => di (proj _ _ (line x) (line y)
      (congrArg (fun w : R × R => d * w.1 - c * w.2) e)))
  have prop (i) : ∃ r : R, (r = 0 ∨ r = 1) ∧ ∀ u, D u i = r * D u k := by
    let r := D z i / D z k
    have eq (u) : D u i = r * D u k := by
      have p := proj _ _ ((act G).ker.smul_mem (D z k) (line u))
        ((act G).ker.smul_mem (D u k) (line z)) (mul_comm _ _)
      have q : D z k * D u i = D u k * D z i := congrFun p i
      dsimp [r]
      field_simp
      simpa only [mul_comm] using q
    refine ⟨r,scalar (Set.range fun u => D u k) (Set.finite_range _) (D z k) ⟨z,rfl⟩ nz' r ?_,eq⟩
    rintro _ ⟨x,rfl⟩
    obtain ⟨y,f,g⟩ := pick _ (mA x i) _ (mB x i)
    refine ⟨y,?_⟩
    rw [← eq]
    simp only [D,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,f,g]
  have van (u) (e : A u k = 0) : A u = 0 := by
    funext i
    obtain ⟨r,hr,f⟩ := prop i
    have q := f u
    simp only [D,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,e,mul_zero] at q
    rcases hr with rfl|rfl
    · rw [zero_mul] at q
      exact uniq (mA u i) (mB u i) q
    · rw [one_mul] at q
      exact uniq (mA u i) (H.sub_mem (mB u i) (mB u k)) (by linear_combination q)
  obtain ⟨x,hx,zx⟩ := pick 0 H.zero_mem 0 H.zero_mem
  obtain ⟨y,hy,zy⟩ := pick 0 H.zero_mem 1 Pencils425.one
  have same := ai ((van x hx).trans (van y hy).symm)
  exact zero_ne_one (zx.symm.trans (same.symm ▸ zy))

end Ratios425
end
