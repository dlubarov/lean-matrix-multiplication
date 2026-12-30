import Binary425Exact.FortyPlane

/-!
# Output equations for the eighteen bad pairs

The first word of a certificate is the union of the two deleted sets.
The listed coordinates define a linear functional that vanishes on all
remaining outputs. An index at which it takes the value one witnesses
that it is nonzero. Thus the retained points cannot span every output.
-/

set_option autoImplicit false
noncomputable section
namespace FortyOutput425
open Module Projection425 ColumnProjection425 Forty425 FortyCode425 FortyShort425 FortyPlane425

abbrev Coord := Fin 4 × Fin 4
abbrev Certificate := ℕ × Index × List Coord

def data : List Certificate := [
  (0x06064a4c05,10,[(0,1),(0,3),(1,0),(3,0)]),
  (0x0a52125411,10,[(0,1),(0,2),(1,0),(2,0)]),
  (0x0c54581814,11,[(0,2),(0,3),(2,0),(3,0)]),
  (0x6222226441,10,[(0,1),(0,2),(0,3),(1,0),(2,0),(3,0)]),
  (0x6424682844,2,[(0,2),(2,2)]),
  (0x6870303050,4,[(0,3),(3,3)]),
  (0x00003f3f00,10,[(0,1),(1,0),(1,3),(3,1)]),
  (0x003f003f00,10,[(0,1),(1,0),(1,2),(2,1)]),
  (0x003f3f0000,17,[(1,2),(1,3),(2,1),(3,1)]),
  (0x3f00003f00,10,[(0,1),(1,0),(1,2),(1,3),(2,1),(3,1)]),
  (0x3f003f0000,17,[(1,2),(2,2)]),
  (0x3f3f000000,25,[(1,3),(3,3)]),
  (0x28308a8c0a,1,[(0,1),(0,3),(3,1),(3,3)]),
  (0x2492289422,1,[(0,1),(0,2),(2,1),(2,2)]),
  (0x0ca2a21828,3,[(0,2),(0,3),(1,2),(1,3),(2,2),(2,3),(3,2),(3,3)]),
  (0xa21418a482,1,[(0,1),(0,2),(0,3),(2,1),(2,2),(2,3),(3,1),(3,2),(3,3)]),
  (0x8a24922888,3,[(0,2),(1,2),(2,2)]),
  (0x86863030a0,5,[(0,3),(1,3),(3,3)])]

def form : List Coord → Q →ₗ[F] F
  | [] => 0
  | (i,j)::l => entry i j + form l

def verifies (x : ℕ) (c : Certificate) :=
  x == c.1 && (form c.2.2 (point c.2.1).1 == 1) &&
    (List.finRange 40).all (fun i => x.testBit i.val || form c.2.2 (point i).1 == 0)

def test (x y : ℕ) :=
  x == y || planes.contains (x ||| y) || data.any (verifies (x ||| y))

set_option maxHeartbeats 30000000 in
theorem checked : singles.all (fun x => singles.all (test x)) = true := by decide +kernel

variable {n : ℕ} {b : Fin n → Index}

/-- All output coordinates must be accessible with zero defects. -/
def spans (b : Fin n → Index) :=
  ∀ z : Q, (z,(0 : Defect)) ∈ Submodule.span F (Set.range (point ∘ b))

theorem obstruction {x : ℕ} (h : avoids b x) (c : Certificate) (v : verifies x c = true) :
    ¬ spans b := by
  simp only [verifies,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,
    Bool.or_eq_true,List.mem_finRange,forall_const] at v
  intro full
  let f := (form c.2.2).comp (LinearMap.fst F Q Defect)
  have e : Submodule.span F (Set.range (point ∘ b)) ≤ f.ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    exact LinearMap.mem_ker.mpr ((v.2 (b j)).resolve_left (by rw [h j]; decide))
  have a : form c.2.2 (point c.2.1).1 = 0 := LinearMap.mem_ker.mp (e (full _))
  exact zero_ne_one (a.symm.trans v.1.2)

theorem plane {x y : ℕ} (m : x ∈ singles) (k : y ∈ singles) (d : x ≠ y)
    (h : avoids b (x ||| y)) (s : spans b) : x ||| y ∈ planes := by
  have t := List.all_eq_true.mp (List.all_eq_true.mp checked x m) y k
  simp only [test,Bool.or_eq_true,beq_iff_eq,List.contains_iff_mem,List.any_eq_true] at t
  rcases t with (e|e)|⟨c,_,v⟩
  · exact (d e).elim
  · exact e
  · exact (obstruction h c v s).elim

theorem counts : (lines.all (fun x => FortyWeight425.weight x == 6 ||
    FortyWeight425.weight x == 10)) = true ∧
    (planes.all (fun x => FortyWeight425.weight x == 11)) = true := by decide +kernel

end FortyOutput425
end
