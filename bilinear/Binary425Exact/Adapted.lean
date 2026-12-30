import Binary425Exact.CommonLabels

/-!
# The two-label contradiction in coordinates on the common plane

Read the same two rows on the plane at every position, interchanging
them or adding one to the other to kill the first Y moment. The minor
stays one. The four resulting entries distinguish all left labels.
-/

set_option autoImplicit false
noncomputable section
namespace Adapted425
open Binary425 BinaryGrowth425 CrossRows425 Labels425 Moments425 CircuitRank425 Module Finset
open CommonPlane425 hiding F
open scoped Classical

variable {J : Type} {a : J → Left} {b : J → Right} {U S : Finset J}

theorem reconstruct (u : Left) (i k : Fin 4) (m : minor u i k = 1) (l : Fin 2) (r : Fin 4) :
    x u l r = minor u r k * x u l i + minor u i r * x u l k := by
  calc
    _ = x u l r * minor u i k := by rw [m,mul_one]
    _ = _ := by fin_cases l <;> unfold minor <;> simp only [Fin.zero_eta,Fin.mk_one] <;> ring

theorem orient (ok : Good a b S) (ne : S.Nonempty)
    (plane : ∀ i ∈ S, ∀ j ∈ S, minor (a i) = minor (a j))
    (Y : Fin 4 → F) :
    ∃ i k z, (∀ j ∈ S, minor (a j) i k = 1) ∧ Y i + z * Y k = 0 := by
  obtain ⟨j,hj⟩ := ne
  obtain ⟨i,k,m⟩ := Elimination425.pivot _ (ok.full j hj)
  have d (l) (hl : l ∈ S) : minor (a l) i k = 1 := by rw [plane l hl j hj,m]
  by_cases y : Y k = 0
  · refine ⟨k,i,0,?_,by simp [y]⟩
    intro l hl
    rw [← d l hl,minor,minor,ZModModule.sub_eq_add,ZModModule.sub_eq_add,add_comm]
  exact ⟨i,k,Y i,d,by rw [(TwoLabels425.binary _).resolve_left y,mul_one,twice]⟩

def adjusted (a : J → Left) (i k : Fin 4) (z : F) (l : Fin 2) (j : J) :=
  A a l i j + z * A a l k j

def label (a : J → Left) (i k : Fin 4) (z : F) (j : J) : TwoLabels425.Label :=
  (adjusted a i k z 0 j,A a 0 k j,adjusted a i k z 1 j,A a 1 k j)

theorem inject {i k : Fin 4} {z : F} {j l : J} (d : minor (a j) i k = 1)
    (plane : minor (a j) = minor (a l)) (e : label a i k z j = label a i k z l) :
    a j = a l := by
  simp only [label,Prod.mk.injEq,adjusted] at e
  have hk (r : Fin 2) : A a r k j = A a r k l := by
    fin_cases r
    · exact e.2.1
    exact e.2.2.2
  have hi (r : Fin 2) : A a r i j = A a r i l := by
    apply add_right_cancel (b:=z * A a r k j)
    conv => rhs; rw [hk]
    fin_cases r
    · exact e.1
    exact e.2.2.1
  apply CircuitRank425.ext
  intro r m
  have d' : minor (a l) i k = 1 := by rw [← plane,d]
  rw [reconstruct _ _ _ d,reconstruct (a l) _ _ d',plane]
  exact congrArg₂ (· + ·) (congrArg (_ * ·) (hi r)) (congrArg (_ * ·) (hk r))

theorem few_of_labels {L : Type} (f : J → L) (l m : L)
    (inj : ∀ j ∈ S, ∀ k ∈ S, f j = f k → a j = a k)
    (two : ∀ j ∈ S, f j = l ∨ f j = m) : few a S := by
  have pick (s : L) : ∃ u, ∀ j ∈ S, f j = s → a j = u := by
    by_cases h : ∃ j ∈ S, f j = s
    · obtain ⟨j,hj,e⟩ := h
      exact ⟨a j,fun k hk h => inj k hk j hj (h.trans e.symm)⟩
    exact ⟨0,fun k hk h' => False.elim (h ⟨k,hk,h'⟩)⟩
  obtain ⟨u,hu⟩ := pick l
  obtain ⟨v,hv⟩ := pick m
  exact ⟨u,v,fun j hj => (two j hj).imp (hu j hj) (hv j hj)⟩

theorem sum_adjusted (a : J → Left) (b : J → Right) (S : Finset J) (i k z l) :
    ∑ j ∈ S, adjusted a i k z l j • T a b j =
      weighted a b S l i + z • weighted a b S l k := by
  simp only [adjusted,weighted,add_smul,mul_smul,sum_add_distrib,Finset.smul_sum]

theorem split (ok : Good a b S) (rel : dep (T a b) S)
    (plane : ∀ i ∈ S, ∀ j ∈ S, minor (a i) = minor (a j))
    (Y Z : Fin 4 → F) (r s : Row)
    (hx : ∀ i, weighted a b S 0 i = Y i • r)
    (hy : ∀ i, weighted a b S 1 i = Y i • s + Z i • r) : False := by
  obtain ⟨i,k,z,d,e⟩ := orient ok rel.1 plane Y
  have ha : ∑ j ∈ S, adjusted a i k z 0 j • T a b j = 0 := by
    rw [sum_adjusted,hx,hx,← mul_smul,← add_smul,e,zero_smul]
  have hc : ∑ j ∈ S, adjusted a i k z 1 j • T a b j = (Z i + z * Z k) • r := by
    rw [sum_adjusted,hy,hy,smul_add,add_add_add_comm,← mul_smul,← add_smul,e,zero_smul,
      zero_add,← mul_smul,← add_smul]
  apply rel.1.ne_empty
  apply TwoLabels425.split S (T a b) (adjusted a i k z 0) (A a 0 k)
    (adjusted a i k z 1) (A a 1 k) _ _ rel.2 ha r _ _ (hx k) hc
  · intro j hj
    unfold adjusted
    change (x (a j) 0 i + z * x (a j) 0 k) * x (a j) 1 k -
      x (a j) 0 k * (x (a j) 1 i + z * x (a j) 1 k) = 1
    rw [← d j hj,minor]
    ring
  · intro D ds dz l m f
    by_contra ne
    apply ok.many ds ⟨ne_empty_iff_nonempty.mp ne,dz⟩
    exact few_of_labels (label a i k z) l m
      (fun j hj u hu => inject (d j (ds hj)) (plane j (ds hj) u (ds hu))) f

theorem linear {g h : J → F} {r s v : Row} (eq : Equations a b g h r s v 0)
    (ok : Good a b U) (many : two (T a b) U)
    (su : S ⊆ U) (rel : dep (T a b) S)
    (x : ∀ i, moment a g S 0 i = 0) (x' : ∀ i, moment a h S 0 i = 0) : False := by
  obtain ⟨_,d,bd⟩ := CommonLabels425.linear eq
  have plane := CommonLabels425.common ok many d bd su rel
  apply split (ok.sub su) rel plane (moment a g S 1) (moment a h S 1) r s
  · intro i
    simp only [eq.first S rel.2,x,x',zero_smul,zero_add]
  · intro i
    simp only [eq.second S rel.2,x,x',zero_smul,add_zero]

end Adapted425
end
