module
public import Fourteen.ExtraCut
public import Fourteen.TripleBounds
@[expose] public section
namespace Fourteen.Matrix
open Search Submodule
variable {x y : Nat} {h : Tables}

/-- If none of the allowed forms complete a plane, there is no possible
first product on the restricted problem. -/
theorem no_plane_at {b : List Nat} {m : Nat} (many : ¬ aimAt b ≤ freeAt b)
    (ok : Nat → Bool) (cost : ∀ t < 4096, ok t = false → Hard (b ++ [t]) m)
    (empty : ∀ t < 4096, ok t → ∀ v < 4096, ok v → ok (t ^^^ v) = false) :
    Hard b (m+1) := by
  apply no_products many (le_refl (m+1))
  intro l hl w hw out
  obtain ⟨t,ht,c,rfl⟩ := form_repr hl
  obtain ⟨v,hv,d,rfl⟩ := form_repr hw
  have scalar (a : F) (u : Wire Input) (hu : u ∈ freeAt b) : offset a * u ∈ freeAt b :=
    (freeAt b).smul_mem a hu
  by_cases k : ok t
  · by_cases j : ok v
    · right; right
      have e : formAt b t + offset c + (formAt b v + offset d) =
          formAt b (t ^^^ v) + offset (c+d) := by rw [form_add,add_add_add_comm]; rfl
      rw [e]
      apply ban_at (cost _ (bits12 ht hv) (empty t ht k v hv j))
      intro z
      have s := (freeAt b).add_mem (scalar (c+d) _ hw) hw
      rw [z,zero_add] at e
      rw [← e, add_mul,square,add_assoc,twice,add_zero] at s
      exact out s
    · right; left
      apply ban_at (cost _ hv (Bool.not_eq_true _ |>.mp j))
      intro z
      rw [z,zero_add,mul_comm] at out
      exact out (scalar _ _ hl)
  · left
    apply ban_at (cost _ ht (Bool.not_eq_true _ |>.mp k))
    intro z
    rw [z,zero_add] at out
    exact out (scalar _ _ hw)

/-- On two exceptional pairs of cuts, the (3,2) entry equals the
product of masks 1028 and 128. It is nonaffine on both pairs. -/
theorem special_product (eq : (x = 160 ∧ y = 2308) ∨ (x = 2306 ∧ y = 160)) :
    let b := [x,y]
    formAt b 1028 * formAt b 128 ∈ aimAt b ∧ formAt b 1028 * formAt b 128 ∉ freeAt b := by
  let b := [x,y]
  let g := zeroCut b
  have e : restrictW g (mask 160) = 0 :=
    vanishes (by rcases eq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [b])
  have prod : formAt b 1028 * formAt b 128 = restrictW g (entry (2,1)) := by
    funext z
    have u := congrFun e z
    change mask 160 (g z) = 0 at u
    change mask 1028 (g z) * mask 128 (g z) = entry (2,1) (g z)
    simp [mask,mix,triple,bit,Nat.testBit,Matrix.x,Matrix.y,entry] at u ⊢
    have a := (by decide : ∀ p q : F, p+q=0 → p=q) _ _ u
    rw [a]
    ring
  change formAt b 1028 * formAt b 128 ∈ aimAt b ∧ formAt b 1028 * formAt b 128 ∉ freeAt b
  rw [prod]
  refine ⟨mem_map_of_mem (mem_sup_right (subset_span ⟨(2,1),rfl⟩)),?_⟩
  intro m
  obtain ⟨w,hw,hg⟩ := mem_map.mp m
  let r := unitA (2,1) 1 + unitB (2,1) 0
  let s := unitB (2,1) 1
  have zeros : ∀ i ∈ b, mask i r = 0 ∧ mask i s = 0 := by
    rcases eq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [b] <;> decide
  have use (z : Input) (ok : ∀ i ∈ b, mask i z = 0) : w z = entry (2,1) z := by
    have t := congrFun hg z
    change w (zeroCut b z) = entry (2,1) (zeroCut b z) at t
    rwa [zeroCut_eq ok] at t
  have f := LinearMap.mem_ker.mp (flat r s hw)
  change w (r+s)+w r+w s+w 0 = 0 at f
  rw [use (r+s) (fun i h => by rw [mask_add,(zeros i h).1,(zeros i h).2,add_zero]),
    use r (fun i h => (zeros i h).1), use s (fun i h => (zeros i h).2),
    use 0 (fun _ _ => mask_at_zero _)] at f
  exact (by decide : entry (2,1) (r+s)+entry (2,1) r+entry (2,1) s+entry (2,1) 0 ≠ 0) f

theorem special_at (eq : (x = 160 ∧ y = 2308) ∨ (x = 2306 ∧ y = 160))
    (d : Hard [x,y,1028] 10) : Hard [x,y] 11 := by
  rintro ⟨k,hk,S,run,le⟩
  obtain ⟨target,ne⟩ := special_product eq
  have nz : formAt [x,y] 1028 ≠ 0 := by
    intro z
    apply ne
    rw [z,zero_mul]; exact zero_mem _
  have a := run.admissible le hk (le target) ne
  have e := ban_at (b:=[x,y]) (t:=1028) (m:=10) d nz 0
  rw [show offset 0 = 0 from rfl,add_zero] at e
  exact a e
end Fourteen.Matrix
