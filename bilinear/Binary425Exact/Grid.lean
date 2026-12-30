import Binary425Exact.Coverage

/-!
# Cubic equations without fixed columns

Intermediate basis changes need not preserve the first three columns.
Keep all twenty entries for these changes and recover the anchored
equations at both endpoints.
-/

set_option autoImplicit false
noncomputable section
namespace Grid425
open Binary425 BinaryGrowth425 Pencils425 OuterBases425 MovePencils425
open ShapeOrbit425 Shapes425 Polynomial Matrix ResidualWords425

abbrev Grid := Fin 4 → Fin 5 → Digit

def anchored (S : Shape) : Grid := fun i j =>
  if h : j.val < 3 then
    if i.val = j.val then betaBits else 0
  else S i ⟨j.val-3,by omega⟩

def matrix (A : Grid) : Array45 := fun i j => value (A i j)

def product (A : Grid) (c d : X5) (x y : X4) (u v : X5) : Prop :=
  ∀ i, ∑ j, poly (A i j) * lin (u j) (v j) = multiplier c d u v * lin (x i) (y i)

def Works (A : Grid) (c d : X5) : Prop :=
  ∃ (x y : Fin 32 → X4) (u v : Fin 32 → X5),
    Projection425.Spans x y u v ∧ ∀ j, product A c d (x j) (y j) (u j) (v j)

def Independent (c d : X5) := c ≠ 0 ∧ d ≠ 0 ∧ c ≠ d

variable {A B : Grid} {c d : X5} {x y : X4} {u v : X5}

theorem poly_anchored (S : Shape) (i j) : poly (anchored S i j) = entry S i j := by
  unfold anchored entry
  split
  · split
    · exact TargetBits425.poly_beta
    · simp [poly]
  · rfl

theorem works_iff {S : Shape} : Works (anchored S) c d ↔ success S c d := by
  simp only [Works,product,poly_anchored,success,lift]

theorem product_iff :
    product A c d x y u v ↔ Fits (matrix A) (mix c d) x y u v := by
  constructor
  · intro h
    funext i
    have e := congrArg ev (h i)
    simp only [multiplier,map_sum,map_mul,map_pow,ev_lin] at e
    exact e
  · intro h i
    apply RatFunc.algebraMap_injective F
    change ev _ = ev _
    simp only [multiplier,map_sum,map_mul,map_pow,ev_lin]
    exact congrFun h i

theorem mix_vec (Q : Change 5) :
    mix (c ᵥ* Q.fwd) (d ᵥ* Q.fwd) = mix c d ᵥ* mat Q.fwd := by
  funext i
  simp [mix,mat,bitWord,vecMul,dotProduct,map_sum,add_mul,Finset.sum_add_distrib,Finset.mul_sum,mul_assoc]

theorem Independent.change (n : Independent c d) (Q : Change 5) :
    Independent (c ᵥ* Q.fwd) (d ᵥ* Q.fwd) := by
  have e (v : X5) : (v ᵥ* Q.fwd) ᵥ* Q.back = v := by rw [vecMul_vecMul,Q.right,vecMul_one]
  refine ⟨fun h => n.1 ?_,fun h => n.2.1 ?_,fun h => n.2.2 ?_⟩
  · rw [← e c,h,zero_vecMul]
  · rw [← e d,h,zero_vecMul]
  · rw [← e c,← e d,h]

theorem Works.change (s : Works A c d) (P : Change 4) (Q : Change 5)
    (e : transform P Q (matrix A) = matrix B) :
    Works B (c ᵥ* Q.fwd) (d ᵥ* Q.fwd) := by
  obtain ⟨x,y,u,v,span,f⟩ := s
  refine ⟨_,_,_,_,spans P Q span,fun j => product_iff.mpr ?_⟩
  rw [mix_vec,← e]
  exact fit P Q (product_iff.mp (f j))

end Grid425
end
