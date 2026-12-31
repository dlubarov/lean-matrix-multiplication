import Binary425Exact.ColorThree

/-!
# Each projection has dimension at least four

In the putative dimension-three case, fix a lift at each nonzero
simple projected value. Differences from the fixed lifts have zero
projection. The two corresponding blocks agree modulo the error space,
giving the impossible configuration of `Three.impossible`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace Color425
open Module Projection425

theorem same_factors {x y : X} {u v : Y} (n : outer x u ≠ 0) (e : outer x u = outer y v) :
    x = y ∧ u = v := by
  have hx : x ≠ 0 := by rintro rfl; exact n (by ext; simp [outer])
  have hu : u ≠ 0 := by rintro rfl; exact n (by ext; simp [outer])
  obtain ⟨i,p⟩ := Function.ne_iff.mp hx
  obtain ⟨j,q⟩ := Function.ne_iff.mp hu
  have one : ∀ s : F, s ≠ 0 → s = 1 := by decide
  have r (a b) : x a * u b = y a * v b := congrArg (fun z : Z => z a b) e
  have w := r i j
  rw [one _ p,one _ q,one_mul] at w
  have pair := (show ∀ a b : F, 1 = a*b → a = 1 ∧ b = 1 by decide) _ _ w
  exact ⟨funext fun a => by simpa only [one _ q,pair.2,mul_one] using r a j,
    funext fun b => by simpa only [one _ p,pair.1,one_mul] using r i b⟩

namespace View
open Three
variable {c : View} {W : Space} {a : I → X} {b : I → Y}

def rows (c : View) (W : Space) (a : I → X) (i : I) :=
  ((c.mask W).comp (fixedRow (a i))).range

def columns (c : View) (W : Space) (b : I → Y) (i : I) :=
  (c.mask W).comp (fixedColumn (b i))

theorem single_mem {i : I} {x : X} (u : c.columns W b i x ∈ c.rows W a i) :
    c.columns W b i x ∈ ((sumMap (c.columns W b)).comp
      (embed (allowed (c.columns W b) (c.rows W a)))).range := by
  let C := c.columns W b
  let U := allowed C (c.rows W a)
  let w : (j : I) → U j := Pi.single i (⟨x,u⟩ : U i)
  refine ⟨w,?_⟩
  change (∑ j, C j (w j).val) = C i x
  rw [Finset.sum_eq_single i]
  · simp [w]
  · intro j _ ne
    rw [show w j = 0 from Pi.single_eq_of_ne ne _]
    exact map_zero _
  simp

theorem filled (h : Complete W)
    (ha : LinearIndependent F a) (hb : LinearIndependent F b)
    (sp : support (fun i => outer (a i) (b i)) = c.color W)
    (li : LinearIndependent F (fun i => outer (a i) (b i)))
    (liftsAt : ∀ i, ∃ t ∈ lifts W, c.A t = outer (a i) (b i)) :
    Fills (c.columns W b) (c.rows W a) := by
  choose f m e using liftsAt
  obtain ⟨g,q⟩ := interpolate li (fun i => c.B (f i))
  apply onto h ((c.mask W).comp (c.B - g.comp c.A))
  · intro z
    simp [A,B]
  intro t mem
  rw [LinearMap.comp_apply,LinearMap.sub_apply,LinearMap.comp_apply]
  by_cases n : c.A t = 0
  · rw [n,map_zero,sub_zero,(c.zero W mem n).2]
    exact Submodule.zero_mem _
  obtain ⟨x,y,u,v,d,l,r⟩ := c.read W mem
  have hit : outer x u ∈ support (fun i => outer (a i) (b i)) := by
    rw [sp,← d]
    exact ⟨_,mem.1,rfl⟩
  have ne : outer x u ≠ 0 := d ▸ n
  obtain ⟨i,hx,hu⟩ := diagonal ha hb ne hit
  rw [d,hx,hu,q]
  obtain ⟨x',y',u',v',d',l',r'⟩ := c.read W (m i)
  have pq := same_factors (li.ne_zero i) ((e i).symm.trans d')
  have w := c.agree W mem.1 (m i).1 (d.trans (by rw [hx,hu,e]))
  rw [l,hx,l',← pq.1,r,hu,r',← pq.2] at w
  rw [r,hu,r',← pq.2]
  have col : outer y (b i) - outer y' (b i) = fixedColumn (b i) (y-y') :=
    (map_sub (fixedColumn (b i)) y y').symm
  rw [col]
  apply single_mem (i := i) (x := y-y')
  refine ⟨v-v',?_⟩
  rw [LinearMap.comp_apply,map_sub (fixedRow _),columns,LinearMap.comp_apply,← col]
  exact w

theorem at_least_four (c : View) (h : Complete W) (dim : finrank F W = 12) :
    4 ≤ finrank F (c.color W) := by
  have lo := c.at_least_three h dim
  by_contra! lt
  have eq : finrank F (c.color W) = 3 := by omega
  obtain ⟨a,b,sp,li,m⟩ := c.simple_basis h eq
  obtain ⟨ha,hb⟩ := iso_factors h dim eq sp
  have link (i j) : c.columns W b j (a i) ∈ c.rows W a i := ⟨b j,rfl⟩
  have low (i) : finrank F (c.rows W a i) ≤ 5 := by
    have bound := ((c.mask W).comp (fixedRow (a i))).finrank_range_le
    rw [show finrank F Y = 5 by simp [Y]] at bound
    exact bound
  have high : 11 ≤ finrank F (c.Target W) := by
    have := c.target_lower W dim
    omega
  exact impossible ha link low high (filled h ha hb sp li m)

end View

theorem four {W : Space} (h : Complete W) (dim : finrank F W = 12) :
    4 ≤ finrank F (first W) ∧ 4 ≤ finrank F (second W) ∧ 4 ≤ finrank F (third W) :=
  ⟨one.at_least_four h dim,two.at_least_four h dim,three.at_least_four h dim⟩

end Color425
end
