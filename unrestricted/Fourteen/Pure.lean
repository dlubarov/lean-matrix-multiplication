module
public import Fourteen.Moves
@[expose] public section
namespace Fourteen.Matrix
open Submodule

/-- One involution suffices to send the specified linear combination of
rows to the last coordinate. -/
def symmRows (p : V) (i j : Fin 3) : F :=
  (if i=j then 1 else 0) +
  (if i=2 ∨ (p 2 = 0 ∧ i = (if p 0 = 1 then 0 else 1)) then
    p j + (if j=2 then 1 else 0) else 0)

set_option maxHeartbeats 4000000 in
theorem symmRows_ok : ∀ p : V, p ≠ 0 → ∀ v,
    rows (symmRows p) (rows (symmRows p) v) = v ∧ dot p (rows (symmRows p) v) = v 2 := by
  decide +kernel

def rowForm (p : V) (a b c : F) : Wire Input :=
  fun z => c + a * dot p (fun i => z.1 i 0) + b * dot p (fun i => z.1 i 1)

def Pure (u : Wire Input) : Prop :=
  ∃ p : V, p ≠ 0 ∧ ∃ a b c, u = rowForm p a b c ∨ restrictW swap u = rowForm p a b c

variable {S : Reg Input} {u v : Wire Input}

theorem Possible.lies (h : Possible S) {w : Wire Input} (hw : w ∈ S)
    (e : Falls inputs dropRow w) : w ∈ target := by
  obtain ⟨k,hk,r,t⟩ := h
  exact lost_le (drop_rigidity r t hk hw e)

theorem constant (c : F) : (fun _ : Input => c) ∈ inputs := by
  have h : (1 : Wire Input) ∈ inputs := subset_span (Set.mem_insert _ _)
  simpa [show c • (1 : Wire Input) = fun _ => c by funext; simp] using inputs.smul_mem c h

/-- On the full input space a directional derivative of any target
is a free wire, including the constant term. -/
theorem deriv_free {w : Wire Input} (hw : w ∈ target) (a : Input) : delta w a ∈ inputs := by
  have sum (p q : Wire Input) : delta (p+q) a = delta p a + delta q a := by
    funext z
    simp only [delta,Pi.add_apply]
    ac_rfl
  obtain ⟨p,hp,q,hq,rfl⟩ := mem_sup.mp hw
  rw [sum]
  apply inputs.add_mem
  · rw [show delta p a = fun _ => delta p a 0 from funext
      (base_flat (LinearMap.id : Input →ₗ[F] Input) p hp a)]
    exact constant _
  clear hw
  induction hq using Submodule.span_induction with
  | mem w h =>
    obtain ⟨⟨i,j⟩,rfl⟩ := h
    have eq : delta (entry (i,j)) a =
        (a.1 i 0 • y (.inr j) + a.2 0 j • x (.inl i)) +
        (a.1 i 1 • x (.inr j) + a.2 1 j • y (.inl i)) + (fun _ => entry (i,j) a) := by
      funext z
      have f (x y l r : F) : (x+l)*(y+r)+x*y = l*y+r*x+l*r := by
        exact (by decide : ∀ x y l r : F, (x+l)*(y+r)+x*y = l*y+r*x+l*r) _ _ _ _
      simp only [delta,entry,x,y,Prod.fst_add,Prod.snd_add,Pi.add_apply,
        Pi.smul_apply,smul_eq_mul]
      rw [add_add_add_comm,f,f]
      ac_rfl
    rw [eq]
    exact inputs.add_mem (inputs.add_mem
      (inputs.add_mem (inputs.smul_mem _ (y_mem _)) (inputs.smul_mem _ (x_mem _)))
      (inputs.add_mem (inputs.smul_mem _ (x_mem _)) (inputs.smul_mem _ (y_mem _))))
      (constant _)
  | zero => exact constant (0+0)
  | add _ _ _ _ hl hr => rw [sum]; exact inputs.add_mem hl hr
  | smul c w _ h =>
    have eq : delta (c • w) a = c • delta w a := by
      funext z
      simp [delta,mul_add]
    rw [eq]
    exact inputs.smul_mem _ h

/-- The second factor can have arbitrary degree. A target supported on
a proper affine half-space must be an ordinary product modulo affines. -/
theorem supported {l : Wire Input} (hl : l ∈ inputs) (hz : l 0 = 0)
    (h : l*v ∈ target) : l*v ∈ inputs := by
  by_cases e : ∃ a, l a = 1
  · obtain ⟨a,ha⟩ := e
    have eq : l*v = l * delta (l*v) a := by
      funext z
      have d : l (z+a) + l z = 1 := by
        have t := base_flat (LinearMap.id : Input →ₗ[F] Input) l hl a z
        change l (z+a) + l z = l (0+a) + l 0 at t
        simpa [ha,hz] using t
      exact (by decide : ∀ x y p q : F, x+y=1 → y*q=y*(x*p+y*q)) _ _ _ _ d
    exact eq.symm ▸ no_target_product hl (deriv_free h a) (eq ▸ h)
  · have z : l = 0 := funext fun a => (bit_cases _).resolve_right (not_exists.mp e a)
    rw [z,zero_mul]
    exact inputs.zero_mem

def centered (u : Wire Input) : Wire Input := u + fun _ => u 0

theorem zero_row (p : V) (a b c : F) :
    centered (rowForm p a b c) = rowForm p a b 0 := by
  funext z
  simp [centered,rowForm,dot]
  rw [add_right_comm,add_right_comm c,bit_twice,zero_add]

theorem Possible.row_zero (h : Possible S) {l : Wire Input} (hs : l*v ∈ S)
    (p : V) (hp : p ≠ 0) (a b : F) (e : l = rowForm p a b 0) : l*v ∈ target := by
  let f := change (symmRows p)
  have m : Move f := change_move _ fun x => (symmRows_ok p hp x).1
  have hf : restrictW f (l*v) ∈ target := by
    apply (h.move m).lies (mem_map_of_mem hs)
    have z : restrictW dropRow (restrictW f (l*v)) = 0 := by
      funext w
      change l (f (dropRow w)) * v (f (dropRow w)) = 0
      rw [e]
      have E (t : Fin 2) : dot p (fun i => (f (dropRow w)).1 i t) = 0 :=
        (symmRows_ok p hp (fun j => (dropRow w).1 j t)).2
      simp only [rowForm,E,mul_zero,add_zero,zero_mul]
    unfold Falls
    rw [z]
    exact zero_mem _
  have g := mem_map_of_mem (f := restrictW f) hf
  rwa [m.target,m.back] at g

theorem Possible.later (h : Possible S) (hu : u ∈ inputs) (hv : v ∈ S) (hs : u*v ∈ S)
    (p : Pure u) : u*v ∈ addGate inputs v := by
  have eq : centered u * v = u*v + u 0 • v := by
    funext x; exact add_mul _ _ _
  have mem : centered u * v ∈ S := by rw [eq]; exact S.add_mem hs (S.smul_mem _ hv)
  have ht : centered u * v ∈ target := by
    obtain ⟨r,hr,a,b,c,e|e⟩ := p
    · exact h.row_zero mem r hr a b (by rw [e,zero_row])
    · have m := swap_move
      have z : restrictW swap (centered u) = rowForm r a b 0 := by
        change centered (restrictW swap u) = _
        rw [e,zero_row]
      have t : restrictW swap (centered u * v) ∈ target :=
        (h.move m).row_zero (v := restrictW swap v) (mem_map_of_mem mem) r hr a b z
      have g := mem_map_of_mem (f := restrictW swap) t
      rwa [m.target,m.back] at g
  have free : centered u * v ∈ inputs := supported (inputs.add_mem hu (constant (u 0))) (bit_twice _) ht
  rw [eq] at free
  apply (shift ((addGate inputs v).smul_mem (u 0) (newMem inputs v))).mp
  exact (old inputs v) free

theorem Possible.noPure (h : Possible S) (hu : u ∈ inputs) (hv : v ∈ inputs)
    (hs : u*v ∈ S) (out : u*v ∉ inputs) : ¬ Pure u := by
  have hv' : v ∈ S := by obtain ⟨_,_,r,_⟩ := h; exact r.base hv
  exact fun p => out (extend_space le_rfl hv (h.later hu hv' hs p))

theorem Possible.ordinary (h : Possible S) (hu : u ∈ inputs) (hv : v ∈ inputs)
    (hs : u*v ∈ S) (out : u*v ∉ inputs) : ¬ Pure u ∧ ¬ Pure v ∧ ¬ Pure (u+v) := by
  have hu' : u ∈ S := by obtain ⟨_,_,r,_⟩ := h; exact r.base hu
  have val : (u+v)*u = u*v+u := by rw [add_mul,square,mul_comm v,add_comm]
  exact ⟨h.noPure hu hv hs out,h.noPure hv hu (by rwa [mul_comm]) (by rwa [mul_comm]),
    h.noPure (inputs.add_mem hu hv) hu (by rw [val]; exact S.add_mem hs hu')
      (by rwa [val,shift hu])⟩

end Fourteen.Matrix
