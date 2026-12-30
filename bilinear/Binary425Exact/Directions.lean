import Binary425Exact.Expansion

/-!
# Changes of generators for spaces of words

All products are coordinatewise. A frame is a list of four words with
the same span as the original four, the first nonzero at every position.
It lets us pass between the unnormalized product space and the three
commuting operators acting after division by the first word.
-/

noncomputable section
namespace Directions425
open Binary425 Binary425.Growth Module
open scoped Classical

variable {K S : Type} [Field K]

def act (Y : Fin 4 → S → K) (V : Submodule K (S → K)) : Submodule K (S → K) :=
  ⨆ i, V.map (times (Y i))

theorem act_mem (Y : Fin 4 → S → K) (V : Submodule K (S → K))
    (i : Fin 4) {x : S → K} (hx : x ∈ V) : Y i * x ∈ act Y V :=
  (le_iSup (fun j => V.map (times (Y j))) i) ⟨x,hx,rfl⟩

theorem act_le {Y : Fin 4 → S → K} {V D : Submodule K (S → K)} :
    act Y V ≤ D ↔ ∀ i, ∀ x ∈ V, Y i * x ∈ D := by
  constructor
  · exact fun h i _ hx => h (act_mem Y V i hx)
  · intro h
    apply iSup_le
    rintro i _ ⟨x,hx,rfl⟩
    exact h i x hx

theorem act_map (Y : Fin 4 → S → K) (V : Submodule K (S → K)) (u : S → K) :
    act Y (V.map (times u)) = (act Y V).map (times u) := by
  unfold act
  rw [Submodule.map_iSup]
  congr 1
  funext i
  rw [← Submodule.map_comp,← Submodule.map_comp]
  exact congrArg (fun f : (S → K) →ₗ[K] (S → K) => V.map f) (times_comm (Y i) u).eq

structure Frame (Y : Fin 4 → S → K) (u x y z : S → K) : Prop where
  nz : ∀ i, u i ≠ 0
  test : ∀ T : Submodule K (S → K), (∀ i, Y i ∈ T) ↔ u ∈ T ∧ x ∈ T ∧ y ∈ T ∧ z ∈ T

variable {Y : Fin 4 → S → K} {u x y z : S → K}

theorem initial {a b c : K} (hu : ∀ i, pivot Y a b c i ≠ 0) :
    Frame Y (pivot Y a b c) (Y 1) (Y 2) (Y 3) where
  nz := hu
  test T := by
    constructor
    · intro h
      exact ⟨T.add_mem (T.add_mem (T.add_mem (h 0) (T.smul_mem a (h 1)))
        (T.smul_mem b (h 2))) (T.smul_mem c (h 3)),h 1,h 2,h 3⟩
    · rintro ⟨h,p,q,r⟩ i
      have s := (T.add_mem_iff_left (T.smul_mem a p)).mp
        ((T.add_mem_iff_left (T.smul_mem b q)).mp ((T.add_mem_iff_left (T.smul_mem c r)).mp h))
      fin_cases i <;> assumption

theorem Frame.adjust (f : Frame Y u x y z) (r : K) (nz : ∀ i, (u - r • z) i ≠ 0) :
    Frame Y (u - r • z) (x - r^7 • z) (y - r^11 • z) z where
  nz := nz
  test T := by
    rw [f.test]
    constructor
    · rintro ⟨h,p,q,t⟩
      exact ⟨T.sub_mem h (T.smul_mem _ t),T.sub_mem p (T.smul_mem _ t),
        T.sub_mem q (T.smul_mem _ t),t⟩
    · rintro ⟨h,p,q,t⟩
      have add (w : S → K) (a : K) (m : w - a • z ∈ T) : w ∈ T := by
        rw [← sub_add_cancel w (a • z)]
        exact T.add_mem m (T.smul_mem a t)
      exact ⟨add _ _ h,add _ _ p,add _ _ q,t⟩

theorem Frame.mul_iff (f : Frame Y u x y z) (T : Submodule K (S → K)) (w : S → K) :
    (∀ i, Y i * w ∈ T) ↔ u * w ∈ T ∧ x * w ∈ T ∧ y * w ∈ T ∧ z * w ∈ T := by
  simpa only [Submodule.mem_comap,show ∀ v, times w v = v * w from fun v => mul_comm w v]
    using f.test (T.comap (times w))

theorem Frame.inj (f : Frame Y u x y z) : Function.Injective (times u) := by
  intro a b h
  exact funext fun i => mul_left_cancel₀ (f.nz i) (congrFun h i)

theorem Frame.image (f : Frame Y u x y z) (V : Submodule K (S → K)) :
    (step V (times (x/u)) (times (y/u)) (times (z/u))).map (times u) = act Y V := by
  have aux (q : S → K) : (times u).comp (times (q/u)) = times q :=
    LinearMap.ext fun t => cancel_pivot f.nz q t
  simp only [step,Submodule.map_sup,← Submodule.map_comp,aux]
  apply le_antisymm
  · have h (v : S → K) (m : v ∈ V) := (f.mul_iff (act Y V) v).mp
      (fun i => act_mem Y V i m)
    refine sup_le (sup_le (sup_le ?_ ?_) ?_) ?_
    · rintro _ ⟨v,m,rfl⟩; exact (h v m).1
    · rintro _ ⟨v,m,rfl⟩; exact (h v m).2.1
    · rintro _ ⟨v,m,rfl⟩; exact (h v m).2.2.1
    · rintro _ ⟨v,m,rfl⟩; exact (h v m).2.2.2
  · apply act_le.mpr
    intro i v m
    apply (f.mul_iff _ v).mpr _ i
    exact ⟨Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.mem_sup_left ⟨v,m,rfl⟩)),
      Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.mem_sup_right ⟨v,m,rfl⟩)),
      Submodule.mem_sup_left (Submodule.mem_sup_right ⟨v,m,rfl⟩),Submodule.mem_sup_right ⟨v,m,rfl⟩⟩

variable [Fintype S]

theorem Frame.dim (f : Frame Y u x y z) (V : Submodule K (S → K)) :
    finrank K (V.map (times u)) = finrank K V := by
  have k : (times u).ker = ⊥ := LinearMap.ker_eq_bot.mpr f.inj
  have d := Generators425.dim_image V (times u)
  rw [k,inf_bot_eq,finrank_bot,add_zero] at d
  exact d

theorem Frame.step_dim (f : Frame Y u x y z) (V : Submodule K (S → K)) :
    finrank K (step V (times (x/u)) (times (y/u)) (times (z/u))) = finrank K (act Y V) := by
  rw [← f.image, f.dim]

theorem Frame.second (f : Frame Y u x y z) (V : Submodule K (S → K)) :
    let W := step V (times (x/u)) (times (y/u)) (times (z/u))
    finrank K (step W (times (x/u)) (times (y/u)) (times (z/u))) =
      finrank K (act Y (act Y V)) := by
  intro W
  rw [f.step_dim W,← f.image V,act_map,f.dim]

theorem Frame.generate [Infinite K] (f : Frame Y u x y z) (V : Submodule K (S → K))
    (dv : finrank K V = 5) (dw : finrank K (act Y V) = 12)
    (sq : 20 ≤ finrank K (Expansion425.squares V (times (x/u)) (times (y/u)) (times (z/u)))) :
    ∃ (u' x' y' : S → K), Frame Y u' x' y' z ∧
      V ⊔ V.map (times (x'/u')) ⊔ V.map (times (y'/u')) =
        step V (times (x'/u')) (times (y'/u')) (times (z/u')) := by
  let bad := Set.range fun i => u i / z i
  have inf : badᶜ.Infinite := (Set.finite_range _).infinite_compl
  obtain ⟨r,good,gen⟩ := Expansion425.generate (times_comm (x/u) (y/u))
    (times_comm (x/u) (z/u)) (times_comm (y/u) (z/u)) dv ((f.step_dim V).trans dw) sq _ inf
  have nz (i : S) : (u - r • z) i ≠ 0 := by
    intro e
    have h : u i = r * z i := sub_eq_zero.mp e
    have t : z i ≠ 0 := fun he => f.nz i (by rw [h,he,mul_zero])
    exact good ⟨i,(div_eq_iff t).mpr h⟩
  let p := u - r • z
  let q := x - r^7 • z
  let s := y - r^11 • z
  have g := f.adjust r nz
  refine ⟨p,q,s,g,?_⟩
  have first : (times u).comp (LinearMap.id - r • times (z/u)) = times p := by
    apply LinearMap.ext
    intro w
    change u * (w - r • (z/u*w)) = (u - r • z) * w
    rw [mul_sub,mul_smul_comm,cancel_pivot f.nz,sub_mul,smul_mul_assoc]
  have rest (l : S → K) (a : K) :
      (times u).comp (times (l/u) - a • times (z/u)) = times (l - a • z) := by
    apply LinearMap.ext
    intro w
    change u * (l/u*w - a • (z/u*w)) = (l - a • z) * w
    rw [mul_sub,mul_smul_comm,cancel_pivot f.nz,cancel_pivot f.nz,sub_mul,smul_mul_assoc]
  have e := congrArg (Submodule.map (times u)) gen
  rw [f.image,Generators425.triple,Submodule.map_sup,Submodule.map_sup,
    ← Submodule.map_comp,← Submodule.map_comp,← Submodule.map_comp,first,rest,rest] at e
  apply Submodule.map_injective_of_injective g.inj
  have take (l : S → K) : (times p).comp (times (l/p)) = times l :=
    LinearMap.ext fun w => cancel_pivot nz l w
  rw [g.image,Submodule.map_sup,Submodule.map_sup,← Submodule.map_comp,
    ← Submodule.map_comp,take,take]
  exact e

/-- Consequences of maximal second growth. The second clause is the
reverse inclusion of the colon identity D : Y = V. -/
def Scaled (Y : Fin 4 → S → K) (V : Submodule K (S → K)) : Prop :=
  (∃ l : S → K, l ≠ 0 ∧ ∀ i, l * Y i ∈ V) ∧
  ∀ w : S → K, (∀ i, Y i * w ∈ act Y V) → w ∈ V

private theorem ordered (f : Frame Y u x y z) (V : Submodule K (S → K))
    (dv : finrank K V = 5) (dw : finrank K (act Y V) = 12)
    (gen : V ⊔ V.map (times (x/u)) ⊔ V.map (times (y/u)) =
      step V (times (x/u)) (times (y/u)) (times (z/u)))
    (order : finrank K (V ⊔ V.map (times (y/u)) : Submodule K (S → K)) ≤
      finrank K (V ⊔ V.map (times (x/u)) : Submodule K (S → K))) :
    finrank K (act Y (act Y V)) ≤ 22 ∧ (finrank K (act Y (act Y V)) = 22 → Scaled Y V) := by
  let W := step V (times (x/u)) (times (y/u)) (times (z/u))
  have h := NextProduct425.upper (times_comm (x/u) (y/u)) (times_comm (x/u) (z/u))
    (times_comm (y/u) (z/u)) dv ((f.step_dim V).trans dw) gen le_sup_right order
  rw [← f.second V]
  refine ⟨h.1,fun e => ?_⟩
  obtain ⟨_,colon,v,hv,nz,hx,hy,hz⟩ := h.2 e
  constructor
  · have cancel : u * (v/u) = v := by
      simpa using cancel_pivot f.nz v 1
    refine ⟨v/u,fun h => nz (by rw [← cancel,h,mul_zero]),fun i => ?_⟩
    rw [mul_comm]
    have move (a : S → K) : a * (v/u) = times (a/u) v := by
      change a * (v/u) = a/u*v
      ext j
      simp only [Pi.mul_apply,Pi.div_apply]
      ring
    exact (f.mul_iff V (v/u)).mpr
      ⟨cancel.symm ▸ hv,by rw [move]; exact hx,by rw [move]; exact hy,by rw [move]; exact hz⟩ i
  · intro w hw
    obtain ⟨one,two,_⟩ := (f.mul_iff _ w).mp hw
    have reflect (q : S → K) (m : u * q ∈ act Y V) : q ∈ W := by
      rw [← f.image V] at m
      obtain ⟨v,mv,eq⟩ := m
      exact (f.inj (show times u v = times u q from eq)) ▸ mv
    rw [← colon]
    exact ⟨reflect w one,reflect (x/u*w) (by rw [cancel_pivot f.nz]; exact two)⟩

theorem Frame.upper [Infinite K] (f : Frame Y u x y z) (V : Submodule K (S → K))
    (dv : finrank K V = 5) (dw : finrank K (act Y V) = 12)
    (sq : 20 ≤ finrank K (Expansion425.squares V (times (x/u)) (times (y/u)) (times (z/u)))) :
    finrank K (act Y (act Y V)) ≤ 22 ∧ (finrank K (act Y (act Y V)) = 22 → Scaled Y V) := by
  obtain ⟨p,q,s,g,gen⟩ := f.generate V dv dw sq
  rcases le_total (finrank K (V ⊔ V.map (times (s/p)) : Submodule K (S → K)))
      (finrank K (V ⊔ V.map (times (q/p)) : Submodule K (S → K))) with h|h
  · exact ordered g V dv dw gen h
  have swapped : Frame Y p s q z := ⟨g.nz,fun T => by rw [g.test]; tauto⟩
  exact ordered swapped V dv dw (by unfold step at *; rw [sup_right_comm V]; exact gen) h

end Directions425
end
