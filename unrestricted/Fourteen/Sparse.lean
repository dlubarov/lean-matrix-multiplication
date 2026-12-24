module

public import Fourteen.Restriction

@[expose] public section

namespace Fourteen
open Submodule Module
variable {X : Type} {B S T P : Reg X} {n m : ℕ}

@[simp] theorem square (x : Wire X) : x*x = x := by
  funext z
  exact (by decide : ∀ a : F, a*a=a) _

/-- A parity is forbidden if its zero slice already needs more than m gates. -/
def Forbidden (B T : Reg X) (m : ℕ) (l : Wire X) : Prop :=
  ∃ f : X → X, restrictW f l = 0 ∧ ¬ Can (B.map (restrictW f)) m (T.map (restrictW f))

variable [Finite X]

theorem Run.admissible (h : Run B n S) (ht : T ≤ S) (budget : n ≤ m+1)
    {l v : Wire X} (hs : l*v ∈ S) (e : l*v ∉ B) :
    ¬ Forbidden B T m l := by
  rintro ⟨f,hl,hard⟩
  apply hard
  apply h.saveOne ht hs e f _ budget
  change restrictW f l * restrictW f v ∈ _
  rw [hl,zero_mul]
  exact zero_mem _

/-- All three nonzero directions of an ordinary product must admit
a circuit after the corresponding cut. -/
theorem Run.plane (h : Run B n S) (ht : T ≤ S) (budget : n ≤ m+1)
    {l v : Wire X} (hl : l ∈ B) (_hv : v ∈ B) (hs : l*v ∈ S) (e : l*v ∉ B) :
    ¬ Forbidden B T m l ∧ ¬ Forbidden B T m v ∧ ¬ Forbidden B T m (l+v) := by
  refine ⟨h.admissible ht budget hs e,?_,?_⟩
  · exact h.admissible ht budget (by rwa [mul_comm] : v*l ∈ S) (by rwa [mul_comm])
  · have hu : (l+v)*l = l*v+l := by rw [add_mul,square, mul_comm v,add_comm]
    exact h.admissible ht budget (v := l) (by rw [hu]; exact S.add_mem hs (h.base hl))
      (by rwa [hu,shift hl])

theorem no_products (hT : ¬ T ≤ B) (budget : n ≤ m+1)
    (obstruction : ∀ l ∈ B, ∀ v ∈ B, l*v ∉ B →
      Forbidden B T m l ∨ Forbidden B T m v ∨ Forbidden B T m (l+v)) : ¬Can B n T := by
  rintro ⟨k,hk,S,h,ht⟩
  obtain ⟨l,hl,v,hv,hs,e⟩ := h.escape le_rfl (fun le => hT (ht.trans le))
  obtain ⟨a,b,c⟩ := h.plane ht (hk.trans budget) hl hv hs e
  exact (obstruction l hl v hv e).elim a (fun z => z.elim b c)

omit [Finite X] in
/-- Adding one free product to the inputs still leaves a linear factor
on a gate escaping this enlarged space. -/
theorem Run.escapeOne (h : Run B n S) {p : Wire X}
    (hle : B ⊔ F ∙ p ≤ S) (e : ¬ S ≤ B ⊔ F ∙ p) :
    ∃ l ∈ B, ∃ v ∈ B ⊔ F ∙ p, l*v ∈ S ∧ l*v ∉ B ⊔ F ∙ p := by
  obtain ⟨a,ha,b,hb,hg,hout⟩ := h.escape le_sup_left e
  rcases split_span ha with x | x
  · exact ⟨a,x,b,hb,hg,hout⟩
  rcases split_span hb with y | y
  · exact ⟨b,y,a,ha,by rwa [mul_comm],by rwa [mul_comm]⟩
  have t : a+b ∈ B := by
    simpa [add_add_add_comm a p b p] using B.add_mem x y
  have u : (a+b)*b = a*b+b := by rw [add_mul,square]
  exact ⟨_,t,b,hb,by rw [u]; exact S.add_mem hg (hle hb),by rwa [u,shift hb]⟩

/-- If the only possibly affordable factors lie on a single product
plane, no circuit fits the budget. P includes the affine functions. -/
theorem sparse_one {p : Wire X} (hp : p ∈ T) (hT : ¬ T ≤ B ⊔ F ∙ p)
    (budget : n ≤ m+1)
    (factor : ∀ l ∈ B, ¬Forbidden B T m l → l*p ∈ B ⊔ F ∙ p)
    (pair : ∀ l ∈ B, ¬Forbidden B T m l →
       ∀ u ∈ B, ¬Forbidden B T m u → l*u ∈ B ⊔ F ∙ p) : ¬Can B n T := by
  rintro ⟨k,hk,S,h,ht⟩
  let U := B ⊔ F ∙ p
  have le : U ≤ S := sup_le h.base ((span_singleton_le_iff_mem ..).mpr (ht hp))
  have e : ¬S ≤ U := fun le' => hT (ht.trans le')
  obtain ⟨l,hl,v,hv,hs,out⟩ := h.escapeOne le e
  have live := h.admissible ht (hk.trans budget) hs (fun z => out (mem_sup_left z))
  have reduce (u : Wire X) (hu : u ∈ B) (hm : l*u ∈ S) : l*u ∈ U := by
    by_contra e'
    have x := h.plane ht (hk.trans budget) hl hu hm (fun z => e' (mem_sup_left z))
    exact e' (pair l hl live u hu x.2.1)
  apply out
  rcases split_span hv with z | z
  · exact reduce _ z hs
  · have q := factor l hl live
    apply (shift q).mp
    rw [← mul_add]
    exact reduce _ z (by rw [mul_add]; exact S.add_mem hs (le q))

end Fourteen
