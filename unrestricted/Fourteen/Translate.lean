module
public import Fourteen.Prices
meta import Fourteen.Prices
@[expose] public section

/-! Output classes on a flat do not depend on its translate. The two
prescribed parities can be set independently when their masks differ
and neither one is zero. -/
namespace Fourteen.Matrix
open Submodule Search
def translate (a : Input) : Input → Input := fun z => z + a

theorem translation (a : Input) : Move (translate a) := by
  refine ⟨fun z => by simp [translate,add_assoc,vector_twice],?_,?_⟩
  · intro w hw
    have e : restrictW (translate a) w + w = offset (delta w a 0) :=
      funext (base_flat (LinearMap.id : Input →ₗ[F] Input) w hw a)
    exact (shift hw).mp (by rw [e]; exact constant _)
  · intro i
    have h : entry i ∈ target := mem_sup_right (subset_span ⟨i,rfl⟩)
    exact (shift h).mp (mem_sup_left (deriv_free h a))

theorem translate_sliced (a : Input) (f : Input → Input) (n) :
    sliced inputs target n (translate a ∘ f) ↔ sliced inputs target n f := by
  have go (U : Reg Input) (e : U.map (restrictW (translate a)) = U) :
      U.map (restrictW (translate a ∘ f)) = U.map (restrictW f) := by
    change U.map ((restrictW f).comp (restrictW (translate a))) = _
    rw [map_comp,e]
  have m := translation a
  rw [sliced,go inputs (m.eq m.base),go target m.target,sliced]

theorem mask_at_zero (r : Nat) : mask r 0 = 0 := by
  simp [mask,mix,x,y]

theorem mask_add (r : Nat) (a b : Input) : mask r (a+b) = mask r a + mask r b := by
  have e := LinearMap.mem_ker.mp (flat a b (mask_mem r))
  change mask r (a+b)+mask r a+mask r b+mask r 0 = 0 at e
  rw [mask_at_zero,add_zero] at e
  exact (by decide : ∀ a b c : F, a+b+c=0 → a=b+c) _ _ _ e

theorem hit_checked : ∀ r : Fin 4096, r.val ≠ 0 →
    ∃ i : Fin 3, ∃ j : Fin 2,
      mask r.val (unitA (i,0) j) = 1 ∨ mask r.val (unitB (0,i) j) = 1 := by
  native_decide

theorem hit {r : Nat} (e : r < 4096) (d : r ≠ 0) : ∃ a, mask r a = 1 := by
  obtain ⟨i,j,b|b⟩ := hit_checked ⟨r,e⟩ d
  · exact ⟨_,b⟩
  · exact ⟨_,b⟩

theorem hit_two {x y : Nat} (hx : x < 4096) (hy : y < 4096) (nx : x ≠ 0) (ny : y ≠ 0)
    (ne : x ≠ y) (i j : F) : ∃ a, mask x a = i ∧ mask y a = j := by
  have d : x ^^^ y ≠ 0 := by
    intro eq
    have e := congrArg (fun t => t ^^^ y) eq
    exact ne (by simpa [Nat.xor_assoc] using e)
  obtain ⟨p,hp⟩ := hit hx nx
  obtain ⟨q,hq⟩ := hit hy ny
  obtain ⟨w,hw⟩ := hit (bits12 hx hy) d
  rw [mask_xor,Pi.add_apply] at hw
  have L : ∃ a, mask x a = 1 ∧ mask y a = 0 := by
    rcases bit_cases (mask y p) with g|g
    · exact ⟨_,hp,g⟩
    rcases bit_cases (mask y w) with t|t
    · exact ⟨_,by simpa [t] using hw,t⟩
    · exact ⟨p+w,by rw [mask_add,hp,add_comm]; simpa only [t] using hw,by rw [mask_add,g,t,bit_twice]⟩
  obtain ⟨l,hl,gl⟩ := L
  have R : ∃ a, mask x a = 0 ∧ mask y a = 1 := by
    rcases bit_cases (mask x q) with e|e
    · exact ⟨q,e,hq⟩
    · exact ⟨q+l,by rw [mask_add,e,hl,bit_twice],by rw [mask_add,hq,gl,add_zero]⟩
  obtain ⟨r,hr,gr⟩ := R
  rcases bit_cases i with rfl|rfl <;> rcases bit_cases j with rfl|rfl
  · exact ⟨0,mask_at_zero _,mask_at_zero _⟩
  · exact ⟨r,hr,gr⟩
  · exact ⟨l,hl,gl⟩
  · exact ⟨l+r,by rw [mask_add,hl,hr,add_zero],by rw [mask_add,gl,gr,zero_add]⟩

theorem fix_translate {r : Nat} {f : Input → Input} (e : restrictW f (mask r) = 0)
    (a : Input) : fixes (translate a ∘ f) r (mask r a) := by
  funext z
  change mask r (f z+a) = mask r a
  rw [mask_add,show mask r (f z) = 0 from congrFun e z,zero_add]
end Fourteen.Matrix
