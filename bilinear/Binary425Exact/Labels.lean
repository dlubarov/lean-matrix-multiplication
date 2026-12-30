import Binary425Exact.Small
import Binary425Exact.CommonPlane
import Binary425Exact.TwoLabels

/-!
# Separating the right sums of groups of positions

On positions with full left factor, take two nonempty disjoint groups
each having a single left label. Their right sums must be different.
For equal labels this is independence of the original products. For
different labels cleanliness and the common-right-factor exclusion
give the contradiction. This also rules out two labels on a dependency.
-/

set_option autoImplicit false
noncomputable section
namespace Labels425
open Projection425 Minimal425 CrossRows425 Elimination425 EqualRows425
open CommonPlane425 hiding F
open Finset
open scoped Classical

variable {J : Type} {a : J → Input} {b : J → Other} {U S D : Finset J}

def T (a : J → Input) (b : J → Other) (j : J) : Row := row (a j) (b j)
def total (b : J → Other) (S : Finset J) := ∑ j ∈ S, b j
def mono (a : J → Input) (S : Finset J) := ∃ u, ∀ j ∈ S, a j = u
def few (a : J → Input) (S : Finset J) := ∃ u v, ∀ j ∈ S, a j = u ∨ a j = v

structure Good (a : J → Input) (b : J → Other) (U : Finset J) : Prop where
  full : ∀ j ∈ U, Full (a j)
  nz : ∀ S, S ⊆ U → S.Nonempty → mono a S → total b S ≠ 0
  sep : ∀ S D, S ⊆ U → D ⊆ U → S.Nonempty → D.Nonempty → Disjoint S D →
    mono a S → mono a D → total b S ≠ total b D

section Formula
variable [Fintype J] {p : J → Z}

def flag (S : Finset J) (j : J) : F := if j ∈ S then 1 else 0

omit [Fintype J] in
theorem flag_ne (ne : S.Nonempty) : flag S ≠ 0 := by
  obtain ⟨j,hj⟩ := ne
  intro e
  simpa [flag,hj] using congrFun e j

theorem reads {u : Input} (fixed : ∀ j ∈ S, a j = u) (b : J → Other) :
    ∀ X Y, u X * total b S Y = ∑ j, flag S j * (a j X * b j Y) := by
  have e : combineRight b (flag S) = total b S := by
    simp [combineRight,total,flag,ite_smul]
  rw [← e]
  apply (on_label _ _ _).2
  exact fun j nz => fixed j (by by_contra n; simp [flag,n] at nz)

theorem good (form : Formula a b p) (len : Fintype.card J = 32)
    (clean : Clean a b) (pair : NoPair a b) (full : ∀ j ∈ U, Full (a j)) :
    Good a b U := by
  have nz (S : Finset J) (_ : S ⊆ U) (ne : S.Nonempty) (m : mono a S) : total b S ≠ 0 := by
    obtain ⟨u,hu⟩ := m
    intro z
    apply flag_ne ne
    apply irredundant a b p form len
    intro X Y
    rw [← reads hu,z,LinearMap.zero_apply,mul_zero]
  refine ⟨full,nz,?_⟩
  rintro S D su du ns nd sd ⟨u,hu⟩ ⟨v,hv⟩ eq
  have ne : flag S + flag D ≠ 0 := by
    obtain ⟨j,hj⟩ := ns
    intro e
    simpa [flag,hj,disjoint_left.mp sd hj] using congrFun e j
  have tot (X Y) : (u+v) X * total b S Y =
      ∑ j, (flag S + flag D) j * (a j X * b j Y) := by
    simp only [LinearMap.add_apply,Pi.add_apply,add_mul,sum_add_distrib,← reads hu,← reads hv,eq]
  have both := clean _ _ _ ne (fun j n => full j (by
    by_contra hj
    simp [flag,show j ∉ S from fun h => hj (su h),show j ∉ D from fun h => hj (du h)] at n)) tot
  obtain ⟨i,hi⟩ := ns
  obtain ⟨j,hj⟩ := nd
  apply pair u v (total b S) (nz S su ⟨i,hi⟩ ⟨u,hu⟩) (hu i hi ▸ full i (su hi))
    (hv j hj ▸ full j (du hj)) both ⟨_,reads hu b⟩
  rw [eq]
  exact ⟨_,reads hv b⟩

end Formula

theorem Good.sub (h : Good a b U) (su : S ⊆ U) : Good a b S :=
  ⟨fun j hj => h.full j (su hj),fun _ x => h.nz _ (x.trans su),
    fun _ _ x y => h.sep _ _ (x.trans su) (y.trans su)⟩

theorem Good.total_ne (h : Good a b U) (su : S ⊆ U) (ne : S.Nonempty)
    (small : few a S) : total b S ≠ 0 := by
  obtain ⟨u,v,labels⟩ := small
  let A := S.filter (fun j => a j = u)
  let B := S.filter (fun j => ¬ a j = u)
  have left : mono a A := ⟨u,fun _ m => (mem_filter.mp m).2⟩
  have right : mono a B := ⟨v,fun j m =>
    (labels j (mem_filter.mp m).1).resolve_left (mem_filter.mp m).2⟩
  have au := (filter_subset (fun j => a j = u) S).trans su
  have bu := (filter_subset (fun j => ¬ a j = u) S).trans su
  have e : total b A + total b B = total b S := sum_filter_add_sum_filter_not _ _ _
  have ab : Disjoint A B := disjoint_left.mpr fun _ i j => (mem_filter.mp j).2 (mem_filter.mp i).2
  by_cases na : A.Nonempty
  · by_cases nb : B.Nonempty
    · intro z
      exact h.sep A B au bu na nb ab left right
        (add_right_cancel ((e.trans z).trans (twice (total b B)).symm))
    · rw [← e,not_nonempty_iff_eq_empty.mp nb,show total b ∅ = 0 by simp [total],add_zero]
      exact h.nz _ au na left
  · apply h.nz _ su ne
    refine ⟨v,fun j hj => (labels j hj).resolve_left fun hj' => na ⟨j,mem_filter.mpr ⟨hj,hj'⟩⟩⟩

def part (a : J → Input) (S : Finset J) (i k : Fin 4) :=
  S.filter fun j => minor (a j) i k = 1

theorem read (a : J → Input) (b : J → Other) (S : Finset J) (i k l m) :
    total b (part a S i k) (Matrix.single l m 1) = (∑ j ∈ S, T a b j) (i,k,l,m) := by
  simp only [total,part,sum_filter,LinearMap.sum_apply]
  rw [Finset.sum_apply]
  apply sum_congr rfl
  intro j _
  change (if minor (a j) i k = 1 then b j else 0) _ = minor (a j) i k * y (b j) l m
  rcases TwoLabels425.binary (minor (a j) i k) with z|z <;> simp [z,y]

theorem part_eq (e : ∑ j ∈ S, T a b j = ∑ j ∈ D, T a b j) (i k : Fin 4) :
    total b (part a S i k) = total b (part a D i k) := by
  apply sub_eq_zero.mp
  apply LinearMap.ext
  apply linear_zero
  intro l m
  rw [LinearMap.sub_apply,read,read,e,sub_self]

theorem Good.many (h : Good a b U) (su : S ⊆ U) (rel : dep (T a b) S) :
    ¬ few a S := by
  obtain ⟨j,hj⟩ := rel.1
  obtain ⟨i,k,m⟩ := pivot _ (h.full j (su hj))
  have z := part_eq (D:=∅) (rel.2.trans (sum_empty).symm) i k
  intro small
  obtain ⟨u,v,l⟩ := small
  apply h.total_ne (S:=part a S i k) ((filter_subset _ S).trans su) ⟨j,mem_filter.mpr ⟨hj,m⟩⟩
    ⟨u,v,fun s hs => l s (mem_filter.mp hs).1⟩
  simpa [total,part] using z

end Labels425
end
