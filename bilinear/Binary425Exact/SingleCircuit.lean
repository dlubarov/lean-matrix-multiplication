import Binary425Exact.Adapted

/-!
# A pivot-row obstruction on a single circuit

Suppose the weighted sums have the triangular form
Bₓ = Y ⊗ r, Bᵧ = Y ⊗ s + Z ⊗ r. Choose p with Yₚ = 1.
Writing α = xₚ and β = yₚ, every entry is then an affine function
of (α,β) on the circuit. The minors with first index p are linear
in these two bits, since α² = α and the two αβ terms cancel.
A nonempty selection by such a minor has at most two left labels.
Its right sum cannot be zero.
-/

set_option autoImplicit false
noncomputable section
namespace SingleCircuit425
open Binary425 BinaryGrowth425 CrossRows425 Labels425 Moments425 CircuitRank425 Module Finset
open CommonPlane425 hiding F
open scoped Classical

variable {J : Type} {a : J → Left} {b : J → Right} {S U : Finset J}

theorem not_line (ok : Good a b S) (c : circuit (T a b) S)
    (u : Row) (h : ∀ l i, ∃ z : F, weighted a b S l i = z • u) : False := by
  have sub : V a b S ≤ F ∙ u := V_le.mpr fun k i => by
    obtain ⟨z,e⟩ := h k i
    exact Submodule.mem_span_singleton.mpr ⟨z,e.symm⟩
  have le := (lower ok (Subset.refl _) c).trans (Submodule.finrank_mono sub)
  have hi := finrank_span_le_card (R:=F) ({u} : Set Row)
  simp only [Set.toFinset_singleton,card_singleton] at hi
  exact Nat.not_le_of_gt le hi

def code (a : J → Left) (p : Fin 4) (j : J) := (A a 0 p j,A a 1 p j)

def Affine (a : J → Left) (S : Finset J) (p : Fin 4) (Y Z : Fin 4 → F) :=
  ∀ i, ∃ u v : F, ∀ j ∈ S,
    A a 0 i j + Y i * A a 0 p j = u ∧
    A a 1 i j + Y i * A a 1 p j + Z i * A a 0 p j = v

theorem affine (c : circuit (T a b) S) (Y Z : Fin 4 → F) (r s : Row)
    (hx : ∀ i, weighted a b S 0 i = Y i • r)
    (hy : ∀ i, weighted a b S 1 i = Y i • s + Z i • r)
    (p : Fin 4) (hp : Y p = 1) :
    Affine a S p Y (fun i => Z i + Y i * Z p) := by
  obtain ⟨l,hl⟩ := c.1.1
  intro i
  let X j := A a 0 i j + Y i * A a 0 p j
  let W j := A a 1 i j + Y i * A a 1 p j + (Z i + Y i * Z p) * A a 0 p j
  have zx : ∑ j ∈ S, X j • T a b j = 0 := by
    simp only [X,add_smul,mul_smul,sum_add_distrib,← Finset.smul_sum]
    change weighted a b S 0 i + Y i • weighted a b S 0 p = 0
    rw [hx,hx,hp,one_smul,twice]
  have zw : ∑ j ∈ S, W j • T a b j = 0 := by
    simp only [W,add_smul,mul_smul,sum_add_distrib,← Finset.smul_sum]
    change weighted a b S 1 i + Y i • weighted a b S 1 p +
      (Z i • weighted a b S 0 p + Y i • Z p • weighted a b S 0 p) = 0
    rw [hy,hy,hx,hp,one_smul,one_smul,smul_add,add_add_add_comm]
    rw [add_assoc (Y i • s) (Z i • r),twice,add_zero,add_assoc (Y i • s) (Y i • Z p • r),twice,add_zero,twice]
  exact ⟨X l,W l,fun j hj => ⟨constant c X zx j hj l hl,constant c W zw j hj l hl⟩⟩

theorem code_inj {p : Fin 4} {Y Z} (aff : Affine a S p Y Z) :
    ∀ j ∈ S, ∀ k ∈ S, code a p j = code a p k → a j = a k := by
  intro j hj k hk e
  obtain ⟨f,g⟩ := Prod.mk.inj e
  apply CircuitRank425.ext
  intro l i
  obtain ⟨u,v,h⟩ := aff i
  obtain ⟨e₁,e₂⟩ := h j hj
  rw [f] at e₁
  rw [f,g] at e₂
  fin_cases l
  · exact add_right_cancel (e₁.trans (h k hk).1.symm)
  exact add_right_cancel (add_right_cancel (e₂.trans (h k hk).2.symm))

theorem minor_formula : ∀ x y t z α β : F,
    α * y - x * β = α * (y + t * β + z * α + z) - (x + t * α) * β := by decide

theorem two_codes : ∀ u v : F, ∃ l m : F × F, ∀ α β : F,
    α * v - u * β = 1 → (α,β) = l ∨ (α,β) = m := by decide

theorem part_few {p : Fin 4} {Y Z} (aff : Affine a S p Y Z) (i : Fin 4) :
    few a (part a S p i) := by
  obtain ⟨u,v,h⟩ := aff i
  obtain ⟨l,m,hm⟩ := two_codes u (v + Z i)
  apply Adapted425.few_of_labels (code a p) l m
    (fun j hj k hk => code_inj aff j (mem_filter.mp hj).1 k (mem_filter.mp hk).1)
  intro j hj
  obtain ⟨js,det⟩ := mem_filter.mp hj
  obtain ⟨xx,yy⟩ := h j js
  apply hm
  rw [← xx,← yy,← minor_formula]
  exact det

theorem exclude (ok : Good a b S) (c : circuit (T a b) S)
    (Y Z : Fin 4 → F) (r s : Row)
    (hx : ∀ i, weighted a b S 0 i = Y i • r)
    (hy : ∀ i, weighted a b S 1 i = Y i • s + Z i • r) : False := by
  have nz : ∃ i, weighted a b S 0 i ≠ 0 := by
    by_contra! zero
    by_cases z : ∀ i, Y i = 0
    · apply not_line ok c r
      intro l i
      fin_cases l
      · exact ⟨0,by simpa using zero i⟩
      exact ⟨Z i,by simpa [z] using hy i⟩
    push Not at z
    obtain ⟨i,hi⟩ := z
    have er : r = 0 := by
      have e := (hx i).symm.trans (zero i)
      rwa [(TwoLabels425.binary _).resolve_left hi,one_smul] at e
    apply not_line ok c s
    intro l j
    fin_cases l
    · exact ⟨0,by simpa using zero j⟩
    exact ⟨Y j,by simpa [er] using hy j⟩
  obtain ⟨p,np⟩ := nz
  have hp : Y p = 1 := (TwoLabels425.binary _).resolve_left fun z =>
    np (by rw [hx,z,zero_smul])
  have aff := affine c Y Z r s hx hy p hp
  have pick : ∃ j ∈ S, A a 0 p j ≠ 0 := by
    by_contra! zero
    exact np (sum_eq_zero fun j hj => by rw [zero j hj,zero_smul])
  obtain ⟨j,hj,nj⟩ := pick
  obtain ⟨k,l,m⟩ := Elimination425.pivot _ (ok.full j hj)
  have hit : ∃ i, minor (a j) p i = 1 := by
    by_contra! no
    have z (i) : minor (a j) p i = 0 := (TwoLabels425.binary _).resolve_right (no i)
    have z' : minor (a j) k p = 0 := by
      rw [minor,← neg_sub,← minor,z,neg_zero]
    apply nj
    change x (a j) 0 p = 0
    rw [Adapted425.reconstruct _ _ _ m,z,z',zero_mul,zero_mul,zero_add]
  obtain ⟨i,hi⟩ := hit
  apply ok.total_ne (S:=part a S p i) (filter_subset _ _) ⟨j,mem_filter.mpr ⟨hj,hi⟩⟩ (part_few aff i)
  have z := part_eq (D:=∅) (c.1.2.trans (sum_empty).symm) p i
  simpa [part,total] using z

end SingleCircuit425
end
