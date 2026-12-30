import Binary425Exact.ConstantCase

/-!
# Injectivity at zero on the full positions

Use the matrix with columns given by the alternating rows, together
with the four left pencil coordinates times each of g₀ and g₁. A
binary relation at zero would have both X moments zero. If there is
only one nonzero relation it is a circuit, and the pivot argument
suffices. With more relations the common-plane argument applies.
-/

set_option autoImplicit false
noncomputable section
namespace Separation425
open Binary425 BinaryGrowth425 Labels425 Moments425 Finset
open CommonPlane425 hiding F
open Polynomial Matrix
open scoped Classical

variable {J : Type} {a : J → Left} {b : J → Right} {U S : Finset J}
variable {g h : J → F} {r s v w : CrossRows425.Row}

theorem separate (e : Equations a b g h r s v w) (ok : Good a b U)
    (su : S ⊆ U) (rel : dep (T a b) S)
    (x : ∀ i, moment a g S 0 i = 0) (x' : ∀ i, moment a h S 0 i = 0) : False := by
  by_cases many : two (T a b) U
  · rcases e.degree with rfl|rfl
    · exact ConstantCase425.at_most_one e ok many
    · exact Adapted425.linear e ok many su rel x x'
  have c : circuit (T a b) S := ⟨rel,fun D ds d => by
    by_contra ne
    exact many ⟨D,S,ds.trans su,su,d,rel,ne⟩⟩
  apply SingleCircuit425.exclude (ok.sub su) c (moment a g S 1) (moment a h S 1) r s
  · intro i
    simp only [e.first S rel.2,x,x',zero_smul,zero_add]
  · intro i
    simp only [e.second S rel.2,x,x',zero_smul,add_zero]

abbrev Index := CrossRows425.Index ⊕ (Bool × Fin 4)

def pencil (a : J → Left) (b : J → Right) (g h : J → F) (j : J) : Index → F[X]
  | .inl c => C (T a b j c)
  | .inr (k,i) => lin (A a 0 i j) (A a 1 i j) * C (if k then h j else g j)

def M (a : J → Left) (b : J → Right) (g h : J → F) (U : Finset J) : Matrix U Index F[X] :=
  Matrix.of fun j c => pencil a b g h j.val c

def selected (U : Finset J) (u : U → F) : Finset J :=
  (univ.filter fun j => u j = 1).image Subtype.val

theorem sum_selected {u : U → F} (q : J → F) :
    ∑ j ∈ selected U u, q j = ∑ j : U, u j * q j.val := by
  rw [selected,sum_image Subtype.val_injective.injOn,Finset.sum_filter]
  apply sum_congr rfl
  intro j _
  rcases TwoLabels425.binary (u j) with e|e <;> simp [e]

theorem inj (e : Equations a b g h r s v w) (ok : Good a b U) :
    Function.Injective (fun x => x ᵥ* (M a b g h U).map constantCoeff) := by
  suffices ker : ∀ z, z ᵥ* (M a b g h U).map constantCoeff = 0 → z = 0 by
    intro x y eq
    exact sub_eq_zero.mp (ker (x-y) (by rw [sub_vecMul]; exact sub_eq_zero.mpr eq))
  intro z zero
  by_contra nz
  have sub : selected U z ⊆ U := by
    intro j hj
    obtain ⟨l,_,rfl⟩ := mem_image.mp hj
    exact l.property
  obtain ⟨j,hj⟩ := Function.ne_iff.mp nz
  have ne : (selected U z).Nonempty :=
    ⟨j.val,mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,(TwoLabels425.binary _).resolve_left hj⟩,rfl⟩⟩
  have at_col (c : Index) : ∑ j : U, z j * constantCoeff (pencil a b g h j.val c) = 0 :=
    congrFun zero c
  apply separate e ok sub ⟨ne,?_⟩
  · intro i
    rw [moment,sum_selected]
    simpa [pencil,lin] using at_col (.inr (false,i))
  · intro i
    rw [moment,sum_selected]
    simpa [pencil,lin] using at_col (.inr (true,i))
  · funext c
    rw [Finset.sum_apply,sum_selected]
    simpa [pencil] using at_col (.inl c)

end Separation425
end
