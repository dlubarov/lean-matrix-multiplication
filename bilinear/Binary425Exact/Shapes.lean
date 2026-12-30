import Binary425Exact.MovePencils

/-!
# The finite cubic search problem

All variables in Excluded are functions between finite types. A shape
stores just the last two columns of G, each entry in increasing order
of degree. Tests are stated as polynomial identities over F₂.
-/

set_option autoImplicit false
noncomputable section
namespace Shapes425
open Binary425 Polynomial Matrix
open scoped Classical

abbrev X4 := Fin 4 → F
abbrev X5 := Fin 5 → F
abbrev Shape := Fin 4 → Fin 2 → Fin 4 → F

def poly {n : ℕ} (a : Fin n → F) : F[X] := ∑ i, C (a i) * X^i.val
def lin (a b : F) : F[X] := C a + X * C b
def beta : F[X] := X^2 + X

def entry (G : Shape) (i : Fin 4) (j : Fin 5) : F[X] :=
  if h : j.val < 3 then
    if i.val = j.val then beta else 0
  else poly (G i ⟨j.val - 3,by omega⟩)

/-- The two required images for the last basis vector. -/
def reaches (G : Shape) (q : F[X]) : Prop :=
  ∃ v : Fin 5 → Fin 2 → F, ∀ i,
    ∑ j, entry G i j * poly (v j) = if i = 3 then q else 0

def admissible (G : Shape) := reaches G beta ∧ reaches G (X*beta)

def multiplier (c d u v : X5) := ∑ j, lin (c j) (d j) * (lin (u j) (v j))^2

def lift (G : Shape) (c d : X5) (x y : X4) (u v : X5) : Prop :=
  ∀ i, ∑ j, entry G i j * lin (u j) (v j) = multiplier c d u v * lin (x i) (y i)

def success (G : Shape) (c d : X5) : Prop :=
  ∃ (x y : Fin 32 → X4) (u v : Fin 32 → X5),
    Projection425.Spans x y u v ∧ ∀ j, lift G c d (x j) (y j) (u j) (v j)

def Excluded : Prop :=
  ∀ (G : Shape) (c d : X5), admissible G → c ≠ 0 → d ≠ 0 → c ≠ d → ¬ success G c d

open BinaryGrowth425 Pencils425 MovePencils425 Cubics425 ResidualWords425
open Multiplier425 PolynomialLine425

theorem code {n : ℕ} (pos : 0 < n) {x : R} (m : x ∈ scaled 1 n) :
    ∃ u : Fin n → F, ev (poly u) = x := by
  obtain ⟨q,d,rfl⟩ := (polynomial pos x).mp m
  refine ⟨fun i => q.coeff i.val,?_⟩
  have e := Fin.sum_univ_eq_sum_range (fun i => C (q.coeff i) * X^i) n
  exact congrArg ev (e.trans (as_sum_range_C_mul_X_pow' q d).symm)

theorem ev_lin (a b : F) : ev (lin a b) = algebraMap F R a + t * algebraMap F R b := by
  rw [lin,map_add,map_mul,CubicWords425.constant,CubicWords425.constant,t]

theorem ev_beta : ev beta = β := by rw [beta,map_add,map_pow,β,t]

def Represents (G : Shape) (M : Array45) := ∀ i j, ev (entry G i j) = M i j

theorem represent {M : Array45} (m : ∀ i j, M i j ∈ Cubic)
    (fixed : FirstThree M) : ∃ G, Represents G M := by
  let endCol (j : Fin 2) : Fin 5 := ⟨3+j.val,by omega⟩
  choose G e using fun i j => code (by decide : 0 < 4) (m i (endCol j))
  refine ⟨G,fun i j => ?_⟩
  rw [entry]
  split
  next h =>
    let k : Fin 3 := ⟨j.val,h⟩
    have f : Matrix.of M *ᵥ Pi.single k.castSucc.castSucc 1 =
        β • Pi.single k.castSucc 1 := fixed k
    rw [Matrix.mulVec_single_one] at f
    have q : M i j = (β • Pi.single k.castSucc (1:R)) i := congrFun f i
    rw [q,Pi.smul_apply,smul_eq_mul,Pi.single_apply]
    have id : i = k.castSucc ↔ i.val = j.val := Fin.ext_iff
    simp only [id]
    split <;> simp [ev_beta]
  next h =>
    let k : Fin 2 := ⟨j.val - 3,by omega⟩
    have id : endCol k = j := Fin.ext (by simp [endCol,k]; omega)
    exact (e i k).trans (congrArg (M i) id)

variable {G : Shape} {M : Array45} {c d : X5}

theorem image (rep : Represents G M) {q : F[X]} (h : Target M (ev q)) : reaches G q := by
  obtain ⟨u,m,e⟩ := h 3
  choose v f using fun j => code (by decide : 0 < 2) (m j)
  refine ⟨v,fun i => ?_⟩
  apply RatFunc.algebraMap_injective F
  change ev _ = ev _
  rw [map_sum]
  simp only [map_mul,rep _ _,f]
  have z : ∑ j, M i j * u j = (ev q • Pi.single 3 (1:R)) i := congrFun e i
  rw [z,Pi.smul_apply,Pi.single_apply]
  split <;> simp

theorem images (rep : Represents G M) (h : Target M β) (k : Target M (t*β)) :
    admissible G :=
  ⟨image rep (by rwa [ev_beta]),image rep (by rwa [map_mul,ev_beta])⟩

theorem independent (e : Distinct (mix c d)) : c ≠ 0 ∧ d ≠ 0 ∧ c ≠ d := by
  obtain ⟨i,j,hi,hj,ne⟩ := e
  have aux (u v : F) : u ≠ 0 → v ≠ 0 → u = v := by
    revert u v
    decide
  refine ⟨?_,?_,?_⟩
  · rintro rfl
    have h := aux (d i) (d j) (fun z => hi (by simp [mix,bitWord,z]))
      (fun z => hj (by simp [mix,bitWord,z]))
    exact ne (by simp [mix,bitWord,h])
  · rintro rfl
    have h := aux (c i) (c j) (fun z => hi (by simp [mix,bitWord,z]))
      (fun z => hj (by simp [mix,bitWord,z]))
    exact ne (by simp [mix,bitWord,h])
  · rintro rfl
    have h := aux (c i) (c j) (fun z => hi (by simp [mix,bitWord,z]))
      (fun z => hj (by simp [mix,bitWord,z]))
    exact ne (by simp [mix,bitWord,h])

theorem lifted (rep : Represents G M) {x y : X4} {u v : X5}
    (fits : Fits M (mix c d) x y u v) : lift G c d x y u v := by
  intro i
  apply RatFunc.algebraMap_injective F
  change ev _ = ev _
  simp only [multiplier,map_sum,map_mul,map_pow,rep _ _,ev_lin]
  exact congrFun fits i

end Shapes425
end
