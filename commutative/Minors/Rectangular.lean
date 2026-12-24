module

public import Minors.Circuits

/-! Rectangular matrix products with arbitrary inner dimension. The
directions of the restriction are indexed by all but the first inner slot. -/
@[expose] public section

namespace Minors
open Module MvPolynomial
noncomputable section

abbrev Vars (I J : Type) (k : ℕ) := (I × Fin k) ⊕ (Fin k × J)

def entries (I J : Type) (k : ℕ) (K : Type) [CommRing K] (e : I × J) :
    MvPolynomial (Vars I J k) K :=
  ∑ a, X (.inl (e.1,a)) * X (.inr (a,e.2))

namespace Rectangular
variable {I J F : Type} [Field F] {q : ℕ}

abbrev Vertex (I J : Type) (q : ℕ) := I ⊕ (Fin q × J)

def entry (k : ℕ) (e : I × J) (v : Vars I J k → F) :=
  ∑ a : Fin k, v (.inl (e.1,a)) * v (.inr (a,e.2))

lemma independent [Fintype I] [Fintype J] :
    LinearIndependent F (fun e => diff (entry (I:=I) (J:=J) (F:=F) (q+1) e)) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro a h e
  let v : Vars I J (q+1) → F :=
    Sum.elim (fun p => if p.1 = e.1 then 1 else 0)
      (fun p => if p.1 = 0 ∧ p.2 = e.2 then 1 else 0)
  let x : Vars I J (q+1) → F := Sum.elim (fun p => v (.inl p)) (fun _ => 0)
  let y : Vars I J (q+1) → F := Sum.elim (fun _ => 0) (fun p => v (.inr p))
  have val (d : I × J) : diff (entry (q+1) d) (x,y) = if d = e then 1 else 0 := by
    by_cases h : d.1 = e.1 <;> simp [diff,x,y,entry,v,Prod.ext_iff,h,ite_and]
  simpa [Finset.sum_apply,Pi.smul_apply,val] using congrFun h (x,y)

/-- At the base point, the only active variables are column 0 of A and
the last q rows of B. -/
def base : (Vertex I J q → F) →ₗ[F] (Vars I J (q+1) → F) :=
  LinearMap.pi (Sum.elim
    (fun p => Fin.cases (LinearMap.proj (.inl p.1)) (fun _ => 0) p.2)
    (fun p => Fin.cases 0 (fun a => LinearMap.proj (.inr (a,p.2))) p.1))

/-- Direction a adds the first column of A to column a+1 and subtracts
row a+1 of B from its first row. -/
def direction (a : Fin q) : (Vertex I J q → F) →ₗ[F] (Vars I J (q+1) → F) :=
  LinearMap.pi (Sum.elim
    (fun p => Fin.cases 0
      (fun b => if b = a then LinearMap.proj (.inl p.1) else 0) p.2)
    (fun p => Fin.cases (-LinearMap.proj (.inr (a,p.2))) (fun _ => 0) p.1))

variable (t : Fin q → F) (w : Vertex I J q → F)

lemma a_zero (i : I) :
    pencil base direction t w (.inl (i,0)) = w (.inl i) := by
  simp [pencil,base,direction,LinearMap.sum_apply,Finset.sum_apply]

lemma eval_ite (P : Prop) [Decidable P] (f : Dual F (Vertex I J q → F)) :
    (if P then f else 0) w = if P then f w else 0 := by
  by_cases h : P <;> simp [h]

lemma a_succ (i : I) (a : Fin q) :
    pencil base direction t w (.inl (i,a.succ)) = t a * w (.inl i) := by
  simp [pencil,base,direction,LinearMap.sum_apply,Finset.sum_apply,eval_ite,mul_ite]

lemma b_zero (j : J) :
    pencil base direction t w (.inr (0,j)) = -∑ a, t a * w (.inr (a,j)) := by
  simp [pencil,base,direction,LinearMap.sum_apply,Finset.sum_apply]

lemma b_succ (j : J) (a : Fin q) :
    pencil base direction t w (.inr (a.succ,j)) = w (.inr (a,j)) := by
  simp [pencil,base,direction,LinearMap.sum_apply,Finset.sum_apply]

lemma vanishes (e : I × J) : entry (q+1) e (pencil base direction t w) = 0 := by
  simp only [entry,Fin.sum_univ_succ,a_zero,b_zero,a_succ,b_succ,mul_neg,Finset.mul_sum]
  rw [neg_add_eq_zero]
  apply Finset.sum_congr rfl
  intro a _
  ring

lemma varies (e : I × J) (a : Fin q) (z : Vertex I J q → F) :
    entry (q+1) e (pencil base direction t w + direction a z) -
    entry (q+1) e (pencil base direction t w) - entry (q+1) e (direction a z) =
    (-edgeForm (bipartite I (Fin q × J)) z (e.1,(a,e.2))) w := by
  have polar (u v : Vars I J (q+1) → F) :
      entry (q+1) e (u+v) - entry (q+1) e u - entry (q+1) e v =
        ∑ b : Fin (q+1), (u (.inl (e.1,b)) * v (.inr (b,e.2)) +
          v (.inl (e.1,b)) * u (.inr (b,e.2))) := by
    simp only [entry,← Finset.sum_sub_distrib,Pi.add_apply]
    apply Finset.sum_congr rfl
    intro b _
    ring
  rw [polar,Fin.sum_univ_succ]
  simp only [a_zero,b_zero,a_succ,b_succ]
  simp [direction,eval_ite,ite_mul,edgeForm,bipartite,pattern]
  ring

variable [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]

/-- The joint span contains all the edge forms of K_{m, q n}. -/
lemma lower_infinite [Infinite F] [NeZero q] {ι : Type} [Fintype ι]
    (f g : ι → Dual F (Vars I J (q+1) → F)) (c : I × J → ι → F)
    (rep : ∀ e u v, ∑ i, c e i * quad (f i) (g i) (u,v) = diff (entry (q+1) e) (u,v)) :
    Fintype.card I * Fintype.card J + q * Fintype.card J + Fintype.card I - 1 ≤
      Fintype.card ι := by
  classical
  obtain ⟨z,t,H,extra,bound,mem⟩ := restriction_bound
    (F:=F) (V:=Vertex I J q → F) (U:=Vars I J (q+1) → F) (D:=Fin q) (J:=I × J)
    (fun i : Vertex I J q => LinearMap.proj i) base direction (fun e => diff (entry (q+1) e))
    independent f g c rep
    (by intro e t x y; simp only [diff,← map_add,vanishes,sub_zero])
    (by
      intro e t a x
      unfold diff
      dsimp only
      rw [varies t x e a x]
      simp [edgeForm,bipartite,pattern]; ring)
  let R := bipRoots I (Fin q × J)
  have edges (e : I × (Fin q × J)) : edgeForm (bipartite I (Fin q × J)) z e ∈ H := by
    obtain ⟨i,a,j⟩ := e
    apply neg_mem_iff.mp
    exact mem (i,j) a (-edgeForm (bipartite I (Fin q × J)) z (i,(a,j))) (fun w => varies t w (i,j) a z)
  have forest := forest_le R z (coords_ne extra) H edges
  have one : Fintype.card (Node R) = 1 := by
    rw [← Nat.card_eq_fintype_card]
    exact one_root _ _
  rw [one,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin] at forest
  rw [Fintype.card_prod] at bound
  rw [Nat.sub_le_iff_le_add, Nat.add_assoc, Nat.add_comm (q * Fintype.card J)]
  exact (Nat.add_le_add_left forest _).trans (by
    rw [← Nat.add_assoc]
    exact Nat.add_le_add_right bound _)

theorem scheme (K : Type) [CommRing K] [Nontrivial K] [NeZero q] {p : ℕ}
    (h : HasScheme (entries I J (q+1) K) p) :
    Fintype.card I * Fintype.card J + q * Fintype.card J + Fintype.card I - 1 ≤ p := by
  obtain ⟨F,_,_,⟨_⟩⟩ := infinite_field K
  obtain ⟨ι,hi,le,f,g,c,rep⟩ := realize (F:=F) (fun s => LinearMap.proj s) h
  rw [Nat.card_eq_fintype_card] at le
  refine (lower_infinite f g c ?_).trans le
  intro e
  apply polarize_rep
  intro u
  rw [rep]
  simp [entries,entry]

end Rectangular

/-- Lower bound with the first outer dimension contributing the single
column of free variables. Taking m <= n gives the orientation in the paper. -/
theorem arbitrary_inner_dimension (K : Type) [CommRing K] [Nontrivial K] (m k n p : ℕ)
    (hm : 0 < m) (hk : 2 ≤ k) (hn : 0 < n)
    (h : HasScheme (entries (Fin m) (Fin n) k K) p) :
    m * n + (k-1) * n + m - 1 ≤ p := by
  let : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  let : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  cases k with
  | zero => omega
  | succ q =>
    let : NeZero q := ⟨by omega⟩
    simpa using Rectangular.scheme K h

theorem circuit_arbitrary_inner (K : Type) [CommRing K] [Nontrivial K] (m k n p : ℕ)
    (hm : 0 < m) (hk : 2 ≤ k) (hn : 0 < n)
    (h : HasCircuit (entries (Fin m) (Fin n) k K) p) :
    m * n + (k-1) * n + m - 1 ≤ p := by
  apply arbitrary_inner_dimension K m k n p hm hk hn
  exact (circuit_iff_scheme p (by intro e; simp only [entries,map_sum,part_X_mul])).mp h
