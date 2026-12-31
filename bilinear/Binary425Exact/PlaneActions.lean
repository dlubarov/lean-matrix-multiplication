import Binary425Exact.PlanePairs

/-!
# Checked changes of coordinates on plane labels

Each word stores a table of images, five bits per input vector.
The checker compares every entry with the linear combination of the
basis images and checks that only zero maps to zero. The two maps
transport the rectangles and their separating functionals together.
-/

set_option autoImplicit false
noncomputable section
namespace PlanePairs425
open Module Projection425 Rectangles425
open TruthBits425 (get)

def atLabel (f a : ℕ) := (f >>> (5*a)) % 32

def summand (f a i : ℕ) :=
  if a.testBit i then atLabel f (2^i) else 0

def expand (f a : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => expand f a k ^^^ summand f a k

def checks (n f : ℕ) : Bool :=
  (List.range (2^n)).all fun a =>
    let b := atLabel f a
    b < 2^n && (a == 0 || b != 0) && b == expand f a n

def act (f : ℕ) (s : Side) := plane (atLabel f s.1) (atLabel f s.2)

def send (f g : ℕ) (p : Code) : Code := (act f p.1,act g p.2)

def lin (n f : ℕ) : Point n →ₗ[F] Point n where
  toFun x := ∑ i : Fin n, x i • vec n (atLabel f (2^i.val))
  map_add' x y := by simp [add_smul,Finset.sum_add_distrib]
  map_smul' c x := by simp [Finset.smul_sum,mul_smul]

theorem sum_eq (n f a k : ℕ) :
    vec n (expand f a k) =
      ∑ i ∈ Finset.range k, get i a • vec n (atLabel f (2^i)) := by
  induction k with
  | zero => simp [expand,vec_zero]
  | succ k ih =>
    rw [Finset.sum_range_succ,expand,vec_add,ih]
    congr 1
    cases h : a.testBit k <;> simp [summand,TruthBits425.get,TruthBits425.bit,h,vec_zero]

theorem line {n f a : ℕ} (h : checks n f = true) (l : a < 2^n) :
    atLabel f a < 2^n ∧ (atLabel f a = 0 → a = 0) ∧
      lin n f (vec n a) = vec n (atLabel f a) := by
  have t := List.all_eq_true.mp h a (List.mem_range.mpr l)
  simp only [Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true,beq_iff_eq,bne_iff_ne] at t
  refine ⟨t.1.1,fun z => t.1.2.resolve_right (not_not.mpr z),?_⟩
  rw [t.2,sum_eq,← Fin.sum_univ_eq_sum_range]
  rfl

def Width (n : ℕ) : Prop :=
  (∀ x : Point n, ∃ a < 2^n, vec n a = x) ∧
  ∀ a < 2^n, vec n a = 0 → a = 0

theorem width4 : Width 4 := by
  refine ⟨point4,fun a h z => ?_⟩
  have c : ∀ b : Fin 16, (∀ i : Fin 4, vec 4 b i = 0) → b.val = 0 := by decide +kernel
  exact c ⟨a,h⟩ (fun i => congrFun z i)

theorem width5 : Width 5 := by
  refine ⟨point5,fun a h z => ?_⟩
  have c : ∀ b : Fin 32, (∀ i : Fin 5, vec 5 b i = 0) → b.val = 0 := by decide +kernel
  exact c ⟨a,h⟩ (fun i => congrFun z i)

theorem injective {n f : ℕ} (w : Width n) (c : checks n f = true) :
    Function.Injective (lin n f) := by
  rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
  intro x h
  obtain ⟨a,l,rfl⟩ := w.1 x
  obtain ⟨s,k,e⟩ := line c l
  rw [k (w.2 _ s (e.symm.trans h)),vec_zero]

def grid (a : X →ₗ[F] X) (b : Y →ₗ[F] Y) : Z →ₗ[F] Z where
  toFun M := Matrix.of fun i j => a (fun k => b (M k) j) i
  map_add' M N := by
    ext i j
    change a (fun k => b (M k + N k) j) i = a (fun k => b (M k) j) i + a (fun k => b (N k) j) i
    simp only [map_add,Pi.add_apply]
    exact congrFun (map_add a (fun k => b (M k) j) (fun k => b (N k) j)) i
  map_smul' c M := by
    ext i j
    change a (fun k => b (c • M k) j) i = c * a (fun k => b (M k) j) i
    simp only [map_smul,Pi.smul_apply,smul_eq_mul]
    exact congrFun (map_smul a c (fun k => b (M k) j)) i

theorem grid_outer (a : X →ₗ[F] X) (b : Y →ₗ[F] Y) (x : X) (u : Y) :
    grid a b (outer x u) = outer (a x) (b u) := by
  ext i j
  change a (fun k => b (x k • u) j) i = a x i * b u j
  simp only [map_smul,Pi.smul_apply,smul_eq_mul]
  rw [mul_comm (a x i)]
  have e : (fun k => x k * b u j) = b u j • x := by ext; simp [mul_comm]
  rw [e,map_smul,Pi.smul_apply,smul_eq_mul]

def liftBox (a : X →ₗ[F] X) (b : Y →ₗ[F] Y) (t : Box) : Box :=
  ⟨a t.x,a t.y,b t.u,b t.v⟩

variable {f g : ℕ}

theorem pool_lt {p : Side} {m : ℕ} (h : p ∈ pool m) : p.1 < m ∧ p.2 < m := by
  obtain ⟨a,b⟩ := p
  obtain ⟨u,v,_⟩ := (mem_pool ..).mp h
  exact ⟨u,v⟩

theorem decoded {p : Code} (x : checks 4 f = true) (y : checks 5 g = true) (h : Legal p) :
    EqualData (liftBox (lin 4 f) (lin 5 g) (decode p)) (decode (send f g p)) := by
  obtain ⟨a,b⟩ := pool_lt h.1
  obtain ⟨u,v⟩ := pool_lt h.2
  simp only [liftBox,decode,(line x a).2.2,(line x b).2.2,(line y u).2.2,(line y v).2.2]
  exact (left_change _ _ (choose_basis 4 _ _)).trans (right_change _ _ (choose_basis 5 _ _))

theorem to_legal {p : Code} (x : checks 4 f = true) (y : checks 5 g = true) (h : Legal p)
    {φ : Dual F Z} (k : det φ (liftBox (lin 4 f) (lin 5 g) (decode p)) = 1) :
    Legal (send f g p) := by
  obtain ⟨a,b⟩ := pool_lt h.1
  obtain ⟨u,v⟩ := pool_lt h.2
  simp only [liftBox,decode,(line x a).2.2,(line x b).2.2,(line y u).2.2,(line y v).2.2] at k
  obtain ⟨e,i⟩ := full_pair k
  have r : atLabel f p.1.1 < 16 := (line x a).1
  have s : atLabel f p.1.2 < 16 := (line x b).1
  exact ⟨(labels (by omega) (by omega) e).2 r s,(labels (line y u).1 (line y v).1 i).1⟩

theorem transport {t : Index → Code} (x : checks 4 f = true) (y : checks 5 g = true)
    (h : Arrangement t) : Arrangement (send f g ∘ t) := by
  let a := LinearEquiv.ofInjectiveEndo (lin 4 f) (injective width4 x)
  let b := LinearEquiv.ofInjectiveEndo (lin 5 g) (injective width5 y)
  let T := liftBox a.toLinearMap b.toLinearMap ∘ decode ∘ t
  have action (i : Index) : EqualData (T i) (decode ((send f g ∘ t) i)) :=
    decoded x y (h.1 i)
  have s : Separated T := by
    intro i
    obtain ⟨φ,d,k⟩ := h.2 i
    refine ⟨φ.comp (grid a.symm.toLinearMap b.symm.toLinearMap),?_,?_⟩
    · simpa [det,T,liftBox,grid_outer] using d
    intro j ne
    simpa [ZeroOn,T,liftBox,grid_outer] using k j ne
  constructor
  · intro i
    obtain ⟨φ,p,_⟩ := s i
    exact to_legal x y (h.1 i) p
  intro i
  obtain ⟨φ,e,k⟩ := s i
  refine ⟨φ,(action i φ).1.symm.trans e,?_⟩
  exact fun j ne => (action j φ).2.mp (k j ne)

end PlanePairs425
end
