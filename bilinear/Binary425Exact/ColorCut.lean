import Binary425Exact.ColorFrame

/-!
# A row and two columns cannot provide the whole target

Discard two columns and quotient the left factors by a fixed line.
Nine target coordinates remain. Suppose every simple first projection
belongs either to that line times all rows or to the two discarded
columns, with zero intersection inside the projection. Split any
target combination into those two kinds of lifts. Each partial sum
has first projection zero. The nine coordinates must therefore come
from the kernel of the first projection, which has dimension eight.
-/

set_option autoImplicit false
set_option maxHeartbeats 1700000
noncomputable section
namespace Color425
open Module Projection425

structure Cut where
  a : X
  p : Fin 4
  j : Fin 5
  k : Fin 5

namespace Cut

variable (c : Cut)
abbrev Rows := {i : Fin 4 // i ≠ c.p}
abbrev Cols := {l : Fin 5 // l ≠ c.j ∧ l ≠ c.k}
abbrev Out := c.Rows → c.Cols → F

def rowPart : Z →ₗ[F] Z where
  toFun z := Matrix.of fun i l => z i l - c.a i * z c.p l
  map_add' _ _ := by ext; simp [mul_add]; abel
  map_smul' _ _ := by ext; simp [mul_sub,mul_left_comm]

def colPart : Z →ₗ[F] (Fin 4 → c.Cols → F) where
  toFun z i l := z i l.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def drop : Z →ₗ[F] c.Out where
  toFun z i l := z i.val l.val - c.a i.val * z c.p l.val
  map_add' _ _ := by ext; simp [mul_add]; abel
  map_smul' _ _ := by ext; simp [mul_sub,mul_left_comm]

theorem surj : Function.Surjective c.drop := by
  intro t
  let z : Z := Matrix.of fun i l =>
    if h : i ≠ c.p then
      if w : l ≠ c.j ∧ l ≠ c.k then t ⟨i,h⟩ ⟨l,w⟩ else 0
    else 0
  refine ⟨z,?_⟩
  funext i l
  simp [drop,z,i.property,l.property.1,l.property.2]

theorem nine : 9 ≤ finrank F c.Out := by
  unfold Out
  rw [finrank_pi_fintype]
  simp only [finrank_pi]
  have h : Fintype.card c.Rows = 3 := by
    change Fintype.card {i : Fin 4 // ¬ i = c.p} = _
    rw [Fintype.card_subtype_compl,Fintype.card_subtype_eq,Fintype.card_fin]
  have g : 3 ≤ Fintype.card c.Cols := by
    change 3 ≤ Fintype.card {l : Fin 5 // l ≠ c.j ∧ l ≠ c.k}
    exact (show ∀ a b : Fin 5, 3 ≤ Fintype.card {l : Fin 5 // l ≠ a ∧ l ≠ b} by decide +kernel) c.j c.k
  simp only [h,Finset.sum_const,Finset.card_univ,smul_eq_mul]
  omega

theorem split_outer (pivot : c.a c.p = 1) {x y : X} {u v : Y} (h : c.drop (outer x u) = 0) :
    (c.rowPart (outer x u) = 0 ∧ c.drop (outer x v) = 0) ∨
    (c.colPart (outer x u) = 0 ∧ c.drop (outer y u) = 0) := by
  by_cases w : ∀ l : c.Cols, u l.val = 0
  · right
    constructor
    · funext i l
      change x i * u l.val = 0
      rw [w,mul_zero]
    funext i l
    change y i.val * u l.val - c.a i.val * (y c.p * u l.val) = 0
    rw [w,mul_zero,mul_zero,mul_zero,sub_zero]
  push Not at w
  obtain ⟨l,n⟩ := w
  have e (i : c.Rows) : x i.val = c.a i.val * x c.p := by
    have z := congrFun (congrFun h i) l
    change x i.val * u l.val - c.a i.val * (x c.p * u l.val) = 0 at z
    rw [← mul_assoc,sub_eq_zero] at z
    exact mul_right_cancel₀ n z
  left
  constructor
  · ext i j
    change x i * u j - c.a i * (x c.p * u j) = 0
    by_cases m : i = c.p
    · subst i
      rw [pivot,one_mul,sub_self]
    rw [← mul_assoc,← e ⟨i,m⟩,sub_self]
  funext i j
  change x i.val * v j.val - c.a i.val * (x c.p * v j.val) = 0
  rw [← mul_assoc,← e,sub_self]

def Separates (U : Submodule F Z) : Prop :=
  c.a c.p = 1 ∧ (∀ z ∈ U, c.drop z = 0) ∧
    ∀ z ∈ U, c.rowPart z = 0 → c.colPart z = 0 → z = 0

theorem split_impossible {W : Space} (h : Complete W) (d : finrank F W = 12)
    (k : finrank F (first W) = 4) (V : Submodule F Z)
    (split : ∀ x y u v, outer x u ∈ first W →
      (c.rowPart (outer x u) = 0 ∧ c.drop (outer x v) = 0) ∨
      (outer x u ∈ V ∧ c.drop (outer y u) = 0))
    (sep : ∀ z ∈ first W, c.rowPart z = 0 → z ∈ V → z = 0) : False := by
  let w : Submodule F (Z × D) := (⊤ : Submodule F Z).prod W
  let s := w ⊓ (c.rowPart.comp one.A).ker ⊓ (c.drop.comp one.L).ker
  let t := w ⊓ V.comap one.A ⊓ (c.drop.comp one.B).ker
  have le : w ≤ s ⊔ t := by
    change (⊤ : Submodule F Z).prod W ≤ _
    rw [← h]
    apply Submodule.span_le.mpr
    intro z m
    have n : z ∈ w := ⟨Submodule.mem_top,m.1⟩
    have o : one.A z ∈ first W := ⟨_,m.1,rfl⟩
    obtain ⟨x,y,u,v,a,l,b⟩ := one.read W m
    rw [a] at o
    rcases split x y u v o with ⟨p,q⟩|⟨p,q⟩
    · apply (show s ≤ s ⊔ t from le_sup_left)
      exact ⟨⟨n,LinearMap.mem_ker.mpr (by rw [LinearMap.comp_apply,a,p])⟩,
        LinearMap.mem_ker.mpr (by rw [LinearMap.comp_apply,l,q])⟩
    apply (show t ≤ s ⊔ t from le_sup_right)
    exact ⟨⟨n,Submodule.mem_comap.mpr (a.symm ▸ p)⟩,
      LinearMap.mem_ker.mpr (by rw [LinearMap.comp_apply,b,q])⟩
  let f := (c.drop.comp (P+Q+R)).domRestrict (one.kernel W)
  have onto : Function.Surjective f := by
    intro u
    obtain ⟨z,rfl⟩ := c.surj u
    have m : (z,(0 : D)) ∈ w := ⟨Submodule.mem_top,W.zero_mem⟩
    obtain ⟨a,⟨⟨ha,pa⟩,la⟩,b,⟨⟨hb,pb⟩,lb⟩,e⟩ := Submodule.mem_sup.mp (le m)
    have eq : one.A a = one.A b := by
      have y := congrArg one.A e
      rw [map_add] at y
      change one.A a + one.A b = one.project 0 at y
      rw [map_zero] at y
      exact add_right_cancel (y.trans (ZModModule.add_self _).symm)
    have zero : one.A b = 0 :=
      sep _ ⟨_,hb.2,rfl⟩ (eq ▸ (show c.rowPart (one.A a) = 0 from pa)) pb
    refine ⟨⟨b.2,hb.2,LinearMap.mem_ker.mpr zero⟩,?_⟩
    have aa : c.drop a.1 = 0 := by
      change c.drop (a.1 + (0 : D →ₗ[F] Z) a.2) = 0 at la
      simpa using la
    have bb : c.drop (b.1 + (P+Q+R) b.2) = 0 := lb
    have r : a.1 + b.1 = z := congrArg Prod.fst e
    change c.drop ((P+Q+R) b.2) = c.drop z
    rw [← r,map_add,aa,zero_add]
    rw [map_add] at bb
    exact add_left_cancel (bb.trans (ZModModule.add_self _).symm)
  have a := LinearMap.finrank_le_finrank_of_surjective onto
  have b := one.cost W
  change finrank F (first W) + finrank F (one.kernel W) = _ at b
  have g := c.nine
  omega

theorem impossible {W : Space} (h : Complete W) (d : finrank F W = 12)
    (k : finrank F (first W) = 4) (sep : c.Separates (first W)) : False :=
  c.split_impossible h d k c.colPart.ker
    (fun _ _ _ _ m => c.split_outer sep.1 (sep.2.1 _ m)) sep.2.2

end Cut
end Color425
end
