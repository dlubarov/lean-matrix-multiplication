import Binary425Exact.ColorFour

/-!
# Sorting the three projection dimensions

Two changes of basis of the inner two-dimensional space exchange
the first two and the last two colors. In the coordinates for lifts,
these changes also add a linear correction to the target block.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace Color425
open Module Projection425

theorem transport {W : Space} (c : Complete W) (f : D →ₗ[F] D) (g : D →ₗ[F] Z)
    (e : ∀ x y u v, ∃ x' y' u' v',
      let t := blocks x y u v
      (t.1 + g t.2,f t.2) = blocks x' y' u' v') : Complete (W.map f) := by
  let b : (Z × D) →ₗ[F] Z × D :=
    ((LinearMap.fst _ _ _) + g.comp (LinearMap.snd _ _ _)).prod (f.comp (LinearMap.snd _ _ _))
  have le : Submodule.map b (Submodule.span F (lifts W)) ≤ Submodule.span F (lifts (W.map f)) := by
    rw [Submodule.map_span]
    apply Submodule.span_mono
    rintro _ ⟨t,⟨m,x,y,u,v,rfl⟩,rfl⟩
    exact ⟨Submodule.mem_map_of_mem m,e x y u v⟩
  rw [c] at le
  refine le_antisymm (Submodule.span_le.mpr (fun t m => ⟨Submodule.mem_top,m.1⟩)) ?_
  rintro ⟨z,d⟩ ⟨_,a,m,rfl⟩
  apply le
  refine ⟨(z-g a,a),⟨Submodule.mem_top,m⟩,?_⟩
  exact Prod.ext (sub_add_cancel _ _) rfl

def swap12 : D →ₗ[F] D := Q.prod (P.prod R)
def swap23 : D →ₗ[F] D := P.prod (R.prod Q)

theorem left_swap {W : Space} (c : Complete W) : Complete (W.map swap12) := by
  apply transport c swap12 (P+Q+R)
  intro x y u v
  refine ⟨y,x,v,u,?_⟩
  exact Prod.ext (swapped x y u v) (Prod.ext rfl (Prod.ext rfl (by
    change outer (x+y) (u+v) = outer (y+x) (v+u)
    rw [add_comm x,add_comm u])))

theorem right_swap {W : Space} (c : Complete W) : Complete (W.map swap23) := by
  apply transport c swap23 P
  intro x y u v
  refine ⟨x,x+y,u,u+v,?_⟩
  apply Prod.ext
  · change outer x v + outer x u = outer x (u+v)
    ext
    simp [outer,mul_add,add_comm]
  refine Prod.ext rfl (Prod.ext rfl ?_)
  change outer y v = outer (x+(x+y)) (u+(u+v))
  rw [← add_assoc,← add_assoc,ZModModule.add_self,ZModModule.add_self,zero_add,zero_add]

theorem unchanged (W : Space) {f : D →ₗ[F] D} (inv : Function.Involutive f) :
    finrank F (W.map f) = finrank F W := by
  have u := Submodule.finrank_map_le f (W.map f)
  rw [← Submodule.map_comp,show f.comp f = LinearMap.id from LinearMap.ext inv,
    Submodule.map_id] at u
  exact le_antisymm (Submodule.finrank_map_le f W) u

def ExistsWith (a b c : ℕ) : Prop :=
  ∃ W : Space, finrank F W = 12 ∧ Complete W ∧ finrank F (first W) = a ∧
    finrank F (second W) = b ∧ finrank F (third W) = c

namespace ExistsWith
variable {a b c : ℕ}

theorem firstTwo (s : ExistsWith a b c) : ExistsWith b a c := by
  obtain ⟨W,m,h,x,y,z⟩ := s
  refine ⟨_,(unchanged W (f := swap12) (fun _ => rfl)).trans m,left_swap h,?_⟩
  rw [first,second,third,← Submodule.map_comp,← Submodule.map_comp,← Submodule.map_comp]
  exact ⟨y,x,z⟩

theorem lastTwo (s : ExistsWith a b c) : ExistsWith a c b := by
  obtain ⟨W,m,h,x,y,z⟩ := s
  refine ⟨_,(unchanged W (f := swap23) (fun _ => rfl)).trans m,right_swap h,?_⟩
  rw [first,second,third,← Submodule.map_comp,← Submodule.map_comp,← Submodule.map_comp]
  exact ⟨x,z,y⟩

theorem sort (s : ExistsWith a b c) :
    ∃ x y z, x ≤ y ∧ y ≤ z ∧ x+y+z = a+b+c ∧ ExistsWith x y z := by
  rcases le_total a b with h|h
  · rcases le_total b c with k|k
    · exact ⟨a,b,c,h,k,rfl,s⟩
    rcases le_total a c with u|u
    · exact ⟨a,c,b,u,k,by omega,s.lastTwo⟩
    exact ⟨c,a,b,u,h,by omega,s.lastTwo.firstTwo⟩
  rcases le_total a c with k|k
  · exact ⟨b,a,c,h,k,by omega,s.firstTwo⟩
  rcases le_total b c with u|u
  · exact ⟨b,c,a,u,k,by omega,s.firstTwo.lastTwo⟩
  exact ⟨c,b,a,u,h,by omega,s.firstTwo.lastTwo.firstTwo⟩

end ExistsWith
end Color425
end
