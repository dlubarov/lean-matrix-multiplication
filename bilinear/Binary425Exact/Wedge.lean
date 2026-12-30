import Binary425Exact.ResidualWords
import Binary425Exact.LastDimension

/-!
# Alternating words and rank-two positions

Irredundancy makes the raw products span the entire binary word space.
The second product always contains the words formed by a left minor
times a right coordinate. If they have zero residual, multiplying each
by any left coordinate stays in the second product. The raw spanning
property then isolates every position of left rank two.
-/

noncomputable section
namespace Wedge425
open Binary425 BinaryGrowth425 Module FirstProduct425 WordGrowth425 Directions425
open ResidualWords425 Finset
open scoped Classical

variable {J : Type} [Fintype J]
variable {a : J → Left} {b : J → Right} {p : J → Out}

theorem raw (form : valid a b p) (len : Fintype.card J = 32)
    (U : Submodule F (J → F))
    (h : ∀ k l i j, A a k i * B b l j ∈ U) : U = ⊤ := by
  by_contra n
  obtain ⟨φ,nz,kill⟩ := U.exists_le_ker_of_lt_top (lt_top_iff_ne_top.mpr n)
  let w : J → F := fun j => φ (Pi.single j 1)
  have ev (v : J → F) : φ v = ∑ j, w j * v j := by
    have e : ∑ j : J, v j • (Pi.single j 1 : J → F) = v := by
      ext i
      simp [Finset.sum_apply,Pi.single_apply]
    calc
      _ = φ (∑ j : J, v j • (Pi.single j 1 : J → F)) := congrArg φ e.symm
      _ = _ := by rw [map_sum]; simp only [map_smul,smul_eq_mul,w,mul_comm (v _)]
  have hit (k l : Fin 2) :
      Projection425.combine (Projection425.prod (Projection425.cols a k)
        (Projection425.rows b l)) w = 0 := by
    ext i j
    have e := LinearMap.mem_ker.mp (kill (h k l i j))
    rw [ev] at e
    change (∑ s, w s • Projection425.prod (Projection425.cols a k)
        (Projection425.rows b l) s) i j = 0
    simpa only [Projection425.prod,Projection425.cols,Projection425.rows,
      Matrix.sum_apply,Matrix.smul_apply,Matrix.of_apply,smul_eq_mul,
      Pi.mul_apply,A,B] using e
  have z := Projection425.irredundant a b p form len w
    (Projection425.zero_relation a b w (hit 0 0) (by
      simp only [Projection425.defects,LinearMap.prod_apply,Function.prod,Prod.mk_eq_zero,
        Projection425.prodL,Projection425.prodR,hit,add_zero,and_self]))
  apply nz
  exact LinearMap.ext fun v => by simp [ev v,z]

def minor (a : J → Left) (i k : Fin 4) := A a 0 i * A a 1 k - A a 0 k * A a 1 i

def full (a : J → Left) := Projection425.full (Projection425.cols a 0) (Projection425.cols a 1)

omit [Fintype J] in
theorem minor_one (a : J → Left) (s : J) (hs : full a s) :
    ∃ i k, minor a i k s = 1 := by
  obtain ⟨hx,hy,hz⟩ := hs
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
  change A a 0 i s ≠ 0 at hi
  have bits : ∀ x : F, x = 0 ∨ x = 1 := by decide
  have one := (bits _).resolve_left hi
  by_contra! bad
  have eq (k) : A a 1 k s = A a 0 k s * A a 1 i s := by
    have h := (bits _).resolve_right (bad i k)
    change A a 0 i s * A a 1 k s - A a 0 k s * A a 1 i s = 0 at h
    rwa [one,one_mul,sub_eq_zero] at h
  rcases bits (A a 1 i s) with e|e
  · apply hy
    funext k
    change A a 1 k s = 0
    rw [eq k,e,mul_zero]
  · apply hz
    funext k
    change A a 0 k s + A a 1 k s = 0
    rw [eq k,e,mul_one,ZModModule.add_self]

theorem matched (form : valid a b p) (len : Fintype.card J = 32)
    (i : Fin 4) (j : Fin 5) (k l : Fin 2) (ne : k ≠ l) :
    bitWord (A a k i) * bitWord (B b l j) ∈ products (leftWord a) (rightWord b) := by
  rw [(kernel form len).1,LinearMap.mem_ker]
  change output p (liftB (A a k) i * liftB (B b l) j) = 0
  rw [blocks form,ite_eq_right ne]

omit [Fintype J] in
theorem wedge_of (blocks : ∀ i j k l, k ≠ l →
    bitWord (A a k i) * bitWord (B b l j) ∈ products (leftWord a) (rightWord b))
    (i k : Fin 4) (l : Fin 2) (j : Fin 5) :
    bitWord (minor a i k * B b l j) ∈ space a b := by
  let T := space a b
  have identity (v : Fin 4) : leftWord a v = bitWord (A a 0 v) + t • bitWord (A a 1 v) := rfl
  have alt : bitWord (minor a i k) =
      bitWord (A a 0 i) * bitWord (A a 1 k) - bitWord (A a 0 k) * bitWord (A a 1 i) := by
    ext
    simp [bitWord,minor]
  rw [bit_mul,alt]
  have m (d : Fin 2) (ne : d ≠ l) (v w : Fin 4) :
      leftWord a v * (bitWord (A a d w) * bitWord (B b l j)) ∈ T :=
    act_mem _ _ _ (blocks w j d l ne)
  rcases (show l = 0 ∨ l = 1 by omega) with rfl|rfl
  · have h := T.sub_mem (m 1 (by decide) i k) (m 1 (by decide) k i)
    rw [identity,identity] at h
    convert h using 1
    ext
    simp only [Pi.mul_apply,Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  · have h := T.sub_mem (m 0 (by decide) k i) (m 0 (by decide) i k)
    rw [identity,identity] at h
    have nz : t ≠ 0 := fun e => t_valid (by simp [e])
    suffices t • ((bitWord (A a 0 i) * bitWord (A a 1 k) -
        bitWord (A a 0 k) * bitWord (A a 1 i)) * bitWord (B b 1 j)) ∈ T by
      have g := T.smul_mem t⁻¹ this
      rw [inv_smul_smul₀ nz] at g
      exact g
    convert h using 1
    ext
    simp only [Pi.mul_apply,Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring

theorem wedge (form : valid a b p) (len : Fintype.card J = 32)
    (i k : Fin 4) (l : Fin 2) (j : Fin 5) :
    bitWord (minor a i k * B b l j) ∈ space a b := by
  exact wedge_of (matched form len) i k l j

def embed : (J → F) →ₗ[F] (J → R) where
  toFun := bitWord
  map_add' u v := by ext; simp [bitWord]
  map_smul' c v := by
    ext
    simp [bitWord,Algebra.smul_def]

def columns (a : J → Left) (b : J → Right) (i k : Fin 4) (l : Fin 2) (j : Fin 5) :=
  minor a i k * B b l j

/-- If every alternating column has zero residual, all words on the
rank-two left positions are contained in the second product. -/
theorem support (form : valid a b p) (len : Fintype.card J = 32)
    (zero : ∀ i k l j, residual a b p (bitWord (columns a b i k l j)) = 0) :
    LastDimension425.supported (full a) ≤ space a b := by
  let T := space a b
  have one (s : J) (hs : full a s) : (Pi.single s (1:R)) ∈ T := by
    obtain ⟨i,k,h⟩ := minor_one a s hs
    let U := (T.restrictScalars F).comap (embed.comp (times (minor a i k)))
    have all : U = ⊤ := by
      apply raw form len
      intro u l d j
      change bitWord (minor a i k * (A a u d * B b l j)) ∈ T
      rw [mul_left_comm]
      exact close form len _ (zero i k l j) d u
    have every (v : J → F) : bitWord (minor a i k * v) ∈ T := Submodule.eq_top_iff'.mp all v
    have eq : bitWord (minor a i k * Pi.single s (1:F)) = Pi.single s (1:R) := by
      funext j
      by_cases e : j = s
      · subst j
        simp [bitWord,h]
      · simp [bitWord,e]
    rw [← eq]
    exact every _
  intro w hw
  have e : w = ∑ j, w j • (Pi.single j 1 : J → R) := by
    ext i
    simp [Finset.sum_apply,Pi.single_apply]
  rw [e]
  apply T.sum_mem
  intro j _
  by_cases h : full a j
  · exact T.smul_mem _ (one j h)
  · rw [show w j = 0 from hw j h,zero_smul]
    exact T.zero_mem

end Wedge425
end
