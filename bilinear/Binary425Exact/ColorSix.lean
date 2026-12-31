import Binary425Exact.ColorSeven

/-!
# A split with overlapping row and column spaces

One further pattern has a line of matrices supported both on row 3
and on columns 1 and 3. Assign every simple matrix on that line to
the row group. For the other group it suffices to use the matrices
with row 3 zero. This makes the two groups disjoint again.
-/

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option synthInstance.maxSize 6000
noncomputable section
namespace Color425.Frame
open Module Projection425

namespace Overlap

def r : X := ![0,0,1,1]
def s : X := ![1,1,0,1]
def c : Cut := ⟨![0,0,0,1],3,1,3⟩

theorem entries : ∀ a b d e : F,
    let z := word r s a b d e
    (z 0 1 == a) = true ∧ (z 1 1 == b) = true ∧ (z 3 1 == 0) = true ∧
    (∀ i l, i ≠ c.p → l ≠ c.j → l ≠ c.k → (z i l == 0) = true) ∧
    (a = 0 → b = 0 → ∀ i l, i ≠ c.p → (z i l == 0) = true) := by
  decide +kernel

theorem dichotomy (x : X) (u : Y) (m : outer x u ∈ pattern r s) :
    (∀ i l, i ≠ c.p → x i * u l = 0) ∨
    (x c.p = 0 ∧ ∀ l : c.Cols, u l.val = 0) := by
  change outer x u ∈ support (gen r s) at m
  obtain ⟨w,e⟩ := (Submodule.mem_span_range_iff_exists_fun F).mp m
  rw [Fin.sum_univ_four] at e
  change word r s (w 0) (w 1) (w 2) (w 3) = outer x u at e
  have h := entries (w 0) (w 1) (w 2) (w 3)
  simp only [beq_iff_eq,e,outer,Matrix.of_apply] at h
  obtain ⟨a,b,d,g,q⟩ := h
  by_cases k : u 1 = 0
  · exact .inl (q (by rw [← a,k,mul_zero]) (by rw [← b,k,mul_zero]))
  have v : x c.p = 0 := (mul_eq_zero.mp d).resolve_right k
  by_cases y : ∃ i, i ≠ c.p ∧ x i ≠ 0
  · obtain ⟨i,n,t⟩ := y
    exact .inr ⟨v,fun l => (mul_eq_zero.mp (g i l.val n l.property.1 l.property.2)).resolve_left t⟩
  push Not at y
  exact .inl fun i l n => by rw [y i n,zero_mul]

theorem exclude {j k : ℕ} (h : Fixed (pattern r s) j k) : False := by
  obtain ⟨W,d,m,p,t,_⟩ := h
  apply c.split_impossible m d t (row c.p).ker
  · intro x y u v h
    rw [p] at h
    by_cases nu : u = 0
    · right
      subst u
      rw [show outer x 0 = 0 by ext; simp [outer],show outer y 0 = 0 by ext; simp [outer]]
      exact ⟨Submodule.zero_mem _,map_zero _⟩
    rcases dichotomy x u h with a|⟨b,w⟩
    · left
      have z (i : I) (n : i ≠ c.p) : c.a i = 0 :=
        (show ∀ i, i ≠ c.p → c.a i = 0 by decide +kernel) i n
      constructor
      · ext i l
        change x i * u l - c.a i * (x c.p * u l) = 0
        by_cases n : i = c.p
        · rw [n,show c.a c.p = 1 by decide +kernel,one_mul,sub_self]
        rw [a i l n,z i n,zero_mul,sub_zero]
      funext i l
      change x i.val * v l.val - c.a i.val * (x c.p * v l.val) = 0
      have hx : x i.val = 0 := by
        by_contra n
        exact nu (funext fun j => (mul_eq_zero.mp (a i.val j i.property)).resolve_left n)
      rw [hx,z i.val i.property,zero_mul,zero_mul,sub_zero]
    right
    constructor
    · apply LinearMap.mem_ker.mpr
      funext i
      change x c.p * u i = 0
      rw [b,zero_mul]
    funext i l
    change y i.val * u l.val - c.a i.val * (y c.p * u l.val) = 0
    rw [w,mul_zero,mul_zero,mul_zero,sub_zero]
  intro z _ r w
  ext i l
  have f : z i l - c.a i * z c.p l = 0 := congrArg (fun M : Z => M i l) r
  have g : z c.p l = 0 := congrFun (LinearMap.mem_ker.mp w) l
  rw [g,mul_zero,sub_zero] at f
  exact f

end Overlap

def six : List (X × X) :=
  [(![0,0,0,0], ![0,0,0,0]),
   (![0,1,1,1], ![0,0,0,0]),
   (![0,0,0,0], ![1,1,1,1]),
   (![0,1,1,1], ![1,1,1,1]),
   (![1,1,1,1], ![0,0,0,0]),
   (![1,1,1,1], ![1,1,1,1])]

theorem six_count : six.length = 6 := by decide

theorem six_iff (j k : ℕ) : ExistsWith 4 j k ↔ Covered six j k := by
  refine ⟨fun h => ?_,Covered.forget⟩
  obtain ⟨t,u,m⟩ := (remaining_iff j k).mp h
  have v : ∀ y ∈ remaining, y ∈ six ∨ y = (Overlap.r,Overlap.s) := by decide +kernel
  rcases v t u with g|rfl
  · exact ⟨t,g,m⟩
  exact (Overlap.exclude m).elim

end Color425.Frame
end
