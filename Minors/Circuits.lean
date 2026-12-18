module

public import Minors.Matrix

/-! Division-free circuits. A register space represents all free linear
combinations of constants, inputs and products computed so far. -/

@[expose] public section
namespace Minors
open Module Submodule MvPolynomial
noncomputable section
variable {K σ E : Type} [CommRing K]

inductive Registers (K σ : Type) [CommRing K] :
    ℕ → Submodule K (MvPolynomial σ K) → Prop where
  | start : Registers K σ 0 (Lin K σ ⊔ K ∙ 1)
  | mul {n S} {p q : MvPolynomial σ K} : Registers K σ n S → p ∈ S → q ∈ S →
      Registers K σ (n+1) (S ⊔ K ∙ (p*q))

def HasCircuit (out : E → MvPolynomial σ K) (n : ℕ) : Prop :=
  ∃ d ≤ n, ∃ S, Registers K σ d S ∧ ∀ e, out e ∈ S

/-- The homogeneous component of degree d, by scaling every input by T. -/
def part (d : ℕ) : MvPolynomial σ K →ₗ[K] MvPolynomial σ K :=
  ((Polynomial.lcoeff _ d).restrictScalars K).comp
    (aeval (fun s => Polynomial.C (X s) * Polynomial.X)).toLinearMap

lemma part_X (i : σ) (d : ℕ) : part d (X i : MvPolynomial σ K) =
    if d = 1 then X i else 0 := by
  simp [part,Polynomial.coeff_X]

lemma part_one (d : ℕ) : part d (1 : MvPolynomial σ K) =
    if d = 0 then 1 else 0 := by
  simp [part,Polynomial.coeff_one]

lemma part_mul (p q : MvPolynomial σ K) (d : ℕ) :
    part d (p*q) = ∑ k ∈ Finset.range (d+1), part k p * part (d-k) q := by
  simp only [part,LinearMap.comp_apply,LinearMap.restrictScalars_apply,AlgHom.toLinearMap_apply,
    map_mul,Polynomial.lcoeff_apply,Polynomial.coeff_mul]
  simpa only [part,LinearMap.comp_apply,LinearMap.restrictScalars_apply,AlgHom.toLinearMap_apply,
    Polynomial.lcoeff_apply] using Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => part i p * part j q) d

lemma part_mul_two (p q : MvPolynomial σ K) :
    part 2 (p*q) = part 0 p * part 2 q + part 1 p * part 1 q + part 2 p * part 0 q := by
  simp [part_mul,Finset.sum_range_succ]

lemma part_X_mul (i j : σ) : part 2 (X i * X j : MvPolynomial σ K) = X i * X j := by
  simp [part_mul_two,part_X]


lemma step {p q : MvPolynomial σ K} {S T : Submodule K (MvPolynomial σ K)}
    {d : ℕ} (hs : ∀ a ∈ S, part d a ∈ T) (hp : part d p ∈ T)
    (hq : q ∈ S ⊔ K ∙ p) : part d q ∈ T := by
  obtain ⟨a,ha,b,hb,rfl⟩ := mem_sup.mp hq
  obtain ⟨c,rfl⟩ := mem_span_singleton.mp hb
  rw [map_add,map_smul]
  exact T.add_mem (hs a ha) (T.smul_mem c hp)

lemma initial {p : MvPolynomial σ K} {T : Submodule K (MvPolynomial σ K)} {d : ℕ}
    (hx : ∀ i : σ, part d (X i) ∈ T) (h1 : part d 1 ∈ T)
    (hp : p ∈ Lin K σ ⊔ K ∙ 1) : part d p ∈ T := by
  refine step ?_ h1 hp
  have le : Lin K σ ≤ T.comap (part d) := span_le.mpr (by
    rintro _ ⟨i,rfl⟩
    exact hx i)
  exact fun _ h => le h

lemma low_parts {n : ℕ} {S : Submodule K (MvPolynomial σ K)} (h : Registers K σ n S) :
    (∀ p ∈ S, part 0 p ∈ K ∙ (1 : MvPolynomial σ K)) ∧
    (∀ p ∈ S, part 1 p ∈ Lin K σ) := by
  induction h with
  | start =>
    constructor
    · exact fun _ => initial (by simp [part_X]) (by simp [part_one])
    · exact fun _ => initial (by simpa [part_X] using (fun i : σ => X_mem (K:=K) i))
        (by simp [part_one])
  | @mul n S p q h hp hq ih =>
    obtain ⟨a,ha⟩ := mem_span_singleton.mp (ih.1 p hp)
    obtain ⟨b,hb⟩ := mem_span_singleton.mp (ih.1 q hq)
    constructor
    · refine fun _ => step ih.1 ?_
      rw [part_mul]
      simp [← ha,← hb]
      exact mem_span_singleton.mpr ⟨b*a,mul_smul _ _ _⟩
    · refine fun _ => step ih.2 ?_
      simp only [part_mul,Finset.sum_range_succ,Finset.range_zero,Finset.sum_empty,zero_add,
        Nat.sub_zero,Nat.sub_self,← ha,← hb,smul_mul_assoc,mul_smul_comm,one_mul,mul_one]
      exact (Lin K σ).add_mem ((Lin K σ).smul_mem a (ih.2 q hq))
        ((Lin K σ).smul_mem b (ih.2 p hp))


lemma extract {n : ℕ} {S : Submodule K (MvPolynomial σ K)} (h : Registers K σ n S) :
    ∃ (ι : Type) (_ : Finite ι), Nat.card ι = n ∧
      ∃ f g : ι → MvPolynomial σ K, (∀ i, f i ∈ Lin K σ) ∧
        (∀ i, g i ∈ Lin K σ) ∧ ∀ p ∈ S, part 2 p ∈ span K (Set.range fun i => f i * g i) := by
  classical
  induction h with
  | start =>
    refine ⟨Empty,inferInstance,by simp,Empty.elim,Empty.elim,
      fun i => i.elim,fun i => i.elim,fun _ => initial ?_ ?_⟩ <;> simp [part_X,part_one]
  | @mul n S p q h hp hq ih =>
    obtain ⟨ι,hi,card,f,g,hf,hg,mem⟩ := ih
    let := Fintype.ofFinite ι
    let F := fun i : Option ι => Option.elim i (part 1 p) f
    let G := fun i : Option ι => Option.elim i (part 1 q) g
    obtain ⟨zero,one⟩ := low_parts h
    refine ⟨Option ι,inferInstance,?_,F,G,?_,?_,?_⟩
    · rw [← card,Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,Fintype.card_option]
    · rintro (_|i)
      · exact one p hp
      · exact hf i
    · rintro (_|i)
      · exact one q hq
      · exact hg i
    · let T := span K (Set.range fun i => F i * G i)
      have gen (i) : F i * G i ∈ T := subset_span (Set.mem_range_self i)
      have le : span K (Set.range fun i => f i * g i) ≤ T := by
        apply span_le.mpr
        rintro _ ⟨i,rfl⟩
        exact gen (some i)
      refine fun _ => step (fun x hx => le (mem x hx)) ?_
      obtain ⟨a,ha⟩ := mem_span_singleton.mp (zero p hp)
      obtain ⟨b,hb⟩ := mem_span_singleton.mp (zero q hq)
      rw [part_mul_two,← ha,← hb,smul_mul_assoc,mul_smul_comm,one_mul,mul_one]
      exact T.add_mem (T.add_mem (T.smul_mem a (le (mem q hq))) (gen none))
        (T.smul_mem b (le (mem p hp)))

lemma run_products {ι : Type} {f g : ι → MvPolynomial σ K}
    (hf : ∀ i, f i ∈ Lin K σ) (hg : ∀ i, g i ∈ Lin K σ) (s : Finset ι) :
    ∃ S, Registers K σ s.card S ∧ Lin K σ ≤ S ∧ ∀ i ∈ s, f i * g i ∈ S := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨_,Registers.start,le_sup_left,by simp⟩
  | @insert i s hi ih =>
    obtain ⟨S,h,le,mem⟩ := ih
    rw [Finset.card_insert_of_notMem hi]
    refine ⟨_,h.mul (le (hf i)) (le (hg i)),le.trans le_sup_left,?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl|hj
    · exact mem_sup_right (mem_span_singleton_self _)
    · exact mem_sup_left (mem _ hj)

theorem circuit_iff_scheme {out : E → MvPolynomial σ K} (n : ℕ)
    (hom : ∀ e, part 2 (out e) = out e) : HasCircuit out n ↔ HasScheme out n := by
  constructor
  · rintro ⟨d,le,S,h,mem⟩
    obtain ⟨ι,hi,card,f,g,hf,hg,rep⟩ := extract h
    exact ⟨ι,hi,card.le.trans le,f,g,hf,hg,fun e => hom e ▸ rep _ (mem e)⟩
  · rintro ⟨ι,hi,le,f,g,hf,hg,rep⟩
    let := Fintype.ofFinite ι
    obtain ⟨S,h,_,mem⟩ := run_products hf hg Finset.univ
    refine ⟨_,by simpa [Nat.card_eq_fintype_card] using le,S,h,?_⟩
    have inc : span K (Set.range fun i => f i * g i) ≤ S := by
      apply span_le.mpr
      rintro _ ⟨i,rfl⟩
      exact mem i (Finset.mem_univ i)
    exact fun e => inc (rep e)

theorem circuit_matrix (K : Type) [CommRing K] [Nontrivial K] (m n p : ℕ) (hm : 0 < m) (hn : 0 < n) :
    HasCircuit (matrixOutputs (Fin m) (Fin n) K) p ↔ m * n + m + n - 1 ≤ p := by
  rw [circuit_iff_scheme,inner_dimension_two K m n p hm hn]
  intro e
  simp only [matrixOutputs,map_add,part_X_mul]

theorem circuit_minors {A : Type} [Fintype A] [Fintype E] (G : Graph A E)
    (K : Type) [CommRing K] [Nontrivial K] (n : ℕ) : HasCircuit (graphOutputs G K) n ↔
      Fintype.card E + (Fintype.card A - Nat.card (Component G)) ≤ n := by
  rw [circuit_iff_scheme,minors_iff]
  intro e
  simp only [graphOutputs,map_sub,part_X_mul]
