module

public import Minors.Tangent

@[expose] public section

namespace Minors
open Module Submodule
noncomputable section

/-- One orientation per edge of a finite simple graph. The two last
conditions imply that there are no repeated edges or loops. -/
structure Graph (A E : Type) where
  src : E → A
  dst : E → A
  unique : ∀ e d, src e = src d → dst e = dst d → e = d
  oriented : ∀ e d, src e = dst d → dst e ≠ src d

variable {A E : Type}

/-- A choice of representative for each connected component, including
isolated vertices. Every edge-invariant predicate propagates to the root. -/
structure Roots (G : Graph A E) where
  root : A → A
  edge : ∀ e, root (G.src e) = root (G.dst e)
  idem : ∀ i, root (root i) = root i
  propagate : ∀ P : A → Prop, (∀ e, P (G.src e) ↔ P (G.dst e)) →
    ∀ i, P i → P (root i)

variable {F : Type} [Field F]

def minor (G : Graph A E) (e : E) (x : (A → F) × (A → F)) :=
  x.1 (G.src e) * x.2 (G.dst e) - x.1 (G.dst e) * x.2 (G.src e)

lemma minor_li [Fintype E] (G : Graph A E) :
    LinearIndependent F (minor (F:=F) G) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro a h d
  let x : A → F := Pi.single (G.src d) 1
  let y : A → F := Pi.single (G.dst d) 1
  have val (e) : minor G e (x,y) = if e = d then 1 else 0 := by
    have rev : x (G.dst e) * y (G.src e) = 0 := by
      by_cases h₁ : G.src e = G.dst d
      · simp [x,G.oriented e d h₁]
      · simp [y,h₁]
    simp only [minor,rev,sub_zero]
    by_cases h₁ : G.src e = G.src d
    · by_cases h₂ : G.dst e = G.dst d
      · simp [G.unique e d h₁ h₂,x,y]
      · have ne : e ≠ d := fun he => h₂ (congrArg G.dst he)
        simp [ne,y,h₂]
    · have ne : e ≠ d := fun he => h₁ (congrArg G.src he)
      simp [ne,x,h₁]
  have := congrFun h (x,y)
  simpa [Finset.sum_apply,Pi.smul_apply,val] using this

abbrev Node {G : Graph A E} (R : Roots G) := {i // R.root i = i}
abbrev Other {G : Graph A E} (R : Roots G) := {i // ¬ R.root i = i}

def edgeForm (G : Graph A E) (z : A → F) (e : E) : Dual F (A → F) :=
  z (G.dst e) • LinearMap.proj (G.src e) - z (G.src e) • LinearMap.proj (G.dst e)

lemma forest_le [Fintype A] {G : Graph A E} (R : Roots G) [Fintype (Node R)]
    (z : A → F) (hz : ∀ i, z i ≠ 0) (H : Submodule F (Dual F (A → F)))
    (hm : ∀ e, edgeForm G z e ∈ H) :
    Fintype.card A ≤ finrank F H + Fintype.card (Node R) := by
  let L := (LinearMap.funLeft F F (Subtype.val : Node R → A)).domRestrict H.dualCoannihilator
  have inj : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    apply Subtype.ext; funext i
    let P := fun j => x.val i / z i = x.val j / z j
    have hp : ∀ e, P (G.src e) ↔ P (G.dst e) := by
      intro e
      have h := (mem_dualCoannihilator x.val).mp x.property _ (hm e)
      change z (G.dst e) * x.val (G.src e) - z (G.src e) * x.val (G.dst e) = 0 at h
      have eq : x.val (G.src e) / z (G.src e) = x.val (G.dst e) / z (G.dst e) :=
        (div_eq_div_iff (hz _) (hz _)).mpr (by linear_combination h)
      simp only [P,eq]
    have e := R.propagate P hp i rfl
    have hzero : x.val (R.root i) = 0 := congrFun hx (⟨_,R.idem i⟩ : Node R)
    change x.val i / z i = x.val (R.root i) / z (R.root i) at e
    rw [hzero,zero_div,div_eq_zero_iff] at e
    exact e.resolve_right (hz i)
  have dim := LinearMap.finrank_le_finrank_of_injective inj
  have eq := Subspace.finrank_add_finrank_dualCoannihilator_eq H
  rw [finrank_pi] at dim eq
  change finrank F H.dualCoannihilator ≤ Fintype.card (Node R) at dim
  omega

lemma polar_minor_li [Fintype E] (G : Graph A E) :
    LinearIndependent F (fun e => diff (minor (F:=F) G e)) := by
  apply LinearIndependent.of_comp (LinearMap.funLeft F F
    (fun p : (A → F) × (A → F) => ((p.1,0),(0,p.2))))
  convert minor_li (F:=F) G using 1
  funext e p
  change diff (minor G e) ((p.1,0),(0,p.2)) = _
  simp [diff,minor]

variable {ι : Type} [Fintype ι]

lemma coords_ne {z : A → F} (h : ∀ i, (LinearMap.proj i : Dual F (A → F)) z = 0 →
    (LinearMap.proj i : Dual F (A → F)) = 0) (i : A) : z i ≠ 0 := by
  intro hz
  have hi := DFunLike.congr_fun (h i hz) (fun _ => (1:F))
  exact one_ne_zero hi

theorem lower_infinite [Infinite F] [Fintype A] [Fintype E] {G : Graph A E}
    (R : Roots G) [Fintype (Node R)]
    (f g : ι → Dual F ((A → F) × (A → F))) (c : E → ι → F)
    (rep : ∀ e x y, ∑ i, c e i * quad (f i) (g i) (x,y) = diff (minor G e) (x,y)) :
    Fintype.card E + Fintype.card A ≤ Fintype.card ι + Fintype.card (Node R) := by
  let B := LinearMap.inl F (A → F) (A → F)
  let M := fun _ : Unit => LinearMap.inr F (A → F) (A → F)
  have val (t : Unit → F) (x) : pencil B M t x = (x,t () • x) := by
    ext <;> simp [pencil,B,M]
  have zero (e t x) : minor G e (pencil B M t x) = 0 := by simp [val,minor]; ring
  obtain ⟨z,t,H,extra,bound,mem⟩ := restriction_bound (fun i : A => LinearMap.proj i)
    B M (fun e => diff (minor G e)) (polar_minor_li G) f g c rep
    (by intro e t x y; simp only [diff,← map_add,zero,sub_zero])
    (by intro e t a x; simp [diff,val,minor,M]; ring)
  have vals (e) : edgeForm G z e ∈ H := by
    apply mem e ()
    intro x
    simp [diff,val,M,minor,edgeForm]
    ring
  have := forest_le R z (coords_ne extra) H vals
  omega
