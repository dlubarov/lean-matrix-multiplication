import Binary425Exact.Ratios

/-!
# A common normalization of all attainable scalars

Normalize two distinct nonzero attainable values to distinct nonzero
members of H. Their binary span gives both 1 and t. For any other
attainable value x, both x and x+t are quotients of linear polynomials.
At least one denominator is constant, by comparing leading degrees.
This proves the degree-one assertion without taking a generic fiber.
-/

set_option autoImplicit false
noncomputable section
namespace Normalize425
open Binary425 Pencils425 PolynomialLine425 Ratios425 Polynomial
open scoped Classical

variable {G : Array45} {c d : R}

theorem degree_one {p : F[X]} (deg : p.natDegree < 2) (z : ev p ≠ 0)
    (o : ev p ≠ 1) : p.natDegree = 1 := by
  by_contra n
  have e := eq_C_of_natDegree_eq_zero (p:=p) (by omega)
  have b := congrArg ev e
  rw [CubicWords425.constant] at b
  rcases ResidualLine425.binary (p.coeff 0) with h|h
  · exact z (by rw [b,h,map_zero])
  · exact o (by rw [b,h,map_one])

theorem shift (x : R) (a : Ratio 1 x) (b : Ratio 1 (x+t)) : x ∈ H := by
  obtain ⟨u,hu,v,hv,nu,e⟩ := a
  obtain ⟨p,hp,q,hq,np,f⟩ := b
  rw [one_mul] at e f
  by_cases h : u = 1
  · rwa [← e,h,mul_one] at hv
  by_cases k : p = 1
  · rw [k,mul_one] at f
    exact (H.add_mem_iff_left Pencils425.ind).mp (f.symm ▸ hq)
  obtain ⟨U,du,rfl⟩ := (polynomial (by decide : 0 < 2) _).mp hu
  obtain ⟨V,dv,rfl⟩ := (polynomial (by decide : 0 < 2) _).mp hv
  obtain ⟨P,dp,rfl⟩ := (polynomial (by decide : 0 < 2) _).mp hp
  obtain ⟨Q,dq,rfl⟩ := (polynomial (by decide : 0 < 2) _).mp hq
  have id : (V + X * U) * P = Q * U := by
    apply RatFunc.algebraMap_injective F
    change ev _ = ev _
    rw [map_mul,map_mul,map_add,map_mul,← e,← f,t]
    ring
  have non : U ≠ 0 := fun h => nu (by simp [h])
  have non' : P ≠ 0 := fun k => np (by simp [k])
  have u1 := degree_one du nu h
  have p1 := degree_one dp np k
  have v2 : (V+X*U).natDegree = 2 := by
    rw [natDegree_add_eq_right_of_natDegree_lt (by rw [natDegree_X_mul non,u1]; exact dv),
      natDegree_X_mul non,u1]
  have z : V+X*U ≠ 0 := by intro e; simp [e] at v2
  have le := natDegree_mul_le (p:=Q) (q:=U)
  rw [← id,natDegree_mul z non',p1,v2] at le
  omega

theorem all_linear (one : Target G 1) (ind : Target G t) {x : R} (h : Target G x) : x ∈ H :=
  shift x (ratio one h one_ne_zero) (ratio one (h.add ind) one_ne_zero)

theorem both {u v : R} (hu : u ∈ H) (hv : v ∈ H) (nu : u ≠ 0) (nv : v ≠ 0)
    (ne : u ≠ v) (a : Target G u) (b : Target G v) : Target G 1 ∧ Target G t := by
  have h : Target G (u+v) := a.add b
  have e₁ : (1:R)+(1+t) = t := by rw [← add_assoc,double,zero_add]
  have e₂ : t+(1+t) = 1 := by rw [add_left_comm,double,add_zero]
  rcases (bit_eq hu).resolve_left nu with rfl|rfl|rfl <;>
    rcases (bit_eq hv).resolve_left nv with rfl|rfl|rfl
  · contradiction
  · exact ⟨a,b⟩
  · exact ⟨a,e₁ ▸ h⟩
  · exact ⟨b,a⟩
  · contradiction
  · exact ⟨e₂ ▸ h,a⟩
  · rw [add_comm,e₁] at h
    exact ⟨b,h⟩
  · rw [add_comm,e₂] at h
    exact ⟨h,b⟩
  · contradiction

theorem normalize (a : Target G c) (b : Target G d) (nc : c ≠ 0) (nd : d ≠ 0) (ne : c ≠ d) :
    ∃ s : R, s ≠ 0 ∧ Target (s • G) 1 ∧ Target (s • G) t := by
  obtain ⟨u,hu,v,hv,nu,e⟩ := ratio a b nc
  let s := u / c
  have nz : s ≠ 0 := div_ne_zero nu nc
  have sc : s*c = u := div_mul_cancel₀ _ nc
  have sd : s*d = v := by
    rw [show s = u / c from rfl,div_mul_eq_mul_div,div_eq_iff nc,mul_comm,e,mul_comm]
  have nv : v ≠ 0 := sd ▸ mul_ne_zero nz nd
  have n : u ≠ v := fun eq => ne (mul_left_cancel₀ nz (sc.trans (eq.trans sd.symm)))
  exact ⟨s,nz,both hu hv nu nv n (sc ▸ a.scale s) (sd ▸ b.scale s)⟩

end Normalize425
end
