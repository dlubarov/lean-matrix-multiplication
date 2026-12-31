import Binary425Exact.PlaneActions

/-!
# Certificates for growing a family of rectangles

At each step it suffices to try representatives for the left and right
planes under maps fixing the chosen prefix. Check the two lists separately
before forming their product. A second pair of maps can reorder all the
rectangles to reach a representative in the next table.
-/

set_option autoImplicit false
noncomputable section
namespace PlanePairs425
open Rectangles425

def Possible (s : List Code) : Prop :=
  ∃ t, Arrangement t ∧ ∀ p ∈ s, p ∈ Set.range t

/-- Mark any four of the eight indices. Extra conditions on the whole
arrangement may be retained if they survive changes of coordinates. -/
structure Focus where
  pick : Fin 4 → Index
  unique : Function.Injective pick
  keep : (Index → Code) → Prop
  stable : ∀ {f g : ℕ} {t}, checks 4 f = true → checks 5 g = true →
    Arrangement t → keep t → keep (send f g ∘ t)

def Chosen (I : Focus) (s : List Code) : Prop :=
  ∃ t, Arrangement t ∧ I.keep t ∧ ∀ p ∈ s, p ∈ Set.range (t ∘ I.pick)

variable {I : Focus}

theorem Chosen.possible {s : List Code} (h : Chosen I s) : Possible s := by
  obtain ⟨t,p,_,c⟩ := h
  refine ⟨t,p,?_⟩
  intro z m
  obtain ⟨i,rfl⟩ := c z m
  exact ⟨I.pick i,rfl⟩

theorem inj {t : Index → Code} (h : Arrangement t) : Function.Injective t :=
  fun _ _ e => distinct h.2 (congrArg decode e)

theorem another (I : Focus) {t : Index → Code} (h : Arrangement t) {s : List Code} (size : s.length < 4) :
    ∃ i, t (I.pick i) ∉ s := by
  by_contra! all
  let f : Fin 4 → {p // p ∈ s.toFinset} := fun i => ⟨t (I.pick i),List.mem_toFinset.mpr (all i)⟩
  have k : Function.Injective f := fun _ _ e => I.unique (inj h (congrArg Subtype.val e))
  have u := Fintype.card_le_of_injective f k
  rw [Fintype.card_fin,Fintype.card_coe] at u
  exact (Nat.not_le_of_gt size) (u.trans (List.toFinset_card_le _))

theorem sent {s : List Code} (h : Chosen I s) {f g : ℕ}
    (a : checks 4 f = true) (b : checks 5 g = true)
    {u : List Code} (m : ∀ z ∈ u, z ∈ s.map (send f g)) : Chosen I u := by
  obtain ⟨t,p,stable,c⟩ := h
  refine ⟨_,transport a b p,I.stable a b p stable,?_⟩
  intro z q
  obtain ⟨y,l,rfl⟩ := List.mem_map.mp (m z q)
  obtain ⟨i,rfl⟩ := c y l
  exact ⟨i,rfl⟩

def field (w data i : ℕ) : ℕ := (data >>> (w*i)) % (2^w)

def side (w : ℕ) : Side := (w / 32,w % 32)
def unpack (w : ℕ) : Code := (side (w / 1024),side (w % 1024))

structure Bank where
  depth : ℕ
  size : ℕ
  data : ℕ

def entry (B : Bank) (i : ℕ) : List Code :=
  (List.range B.depth).map fun j => unpack (field 20 B.data (B.depth*i+j))

def Reached (I : Focus) (B : Bank) : Prop :=
  ∃ i, i < B.size ∧ Chosen I (entry B i)

structure Maps where
  count : ℕ
  data : ℕ

def move (n : ℕ) (M : Maps) (i : ℕ) : ℕ := field (5*2^n) M.data i
def ValidMaps (n : ℕ) (M : Maps) : Prop :=
  ∀ i < M.count, checks n (move n M i) = true

theorem valid_maps {n : ℕ} {M : Maps}
    (h : (List.range M.count).all (fun i => checks n (move n M i)) = true) :
    ValidMaps n M := fun i m => List.all_eq_true.mp h i (List.mem_range.mpr m)

def testList (bits : ℕ) {α : Type} (f : α → ℕ → Bool) : List α → ℕ → Bool
  | [],_ => true
  | a::l,w => f a (w % (2^bits)) && testList bits f l (w >>> bits)

theorem of_test {bits : ℕ} {α : Type} {f : α → ℕ → Bool} {l : List α} {w : ℕ} (h : testList bits f l w = true)
    {a : α} (m : a ∈ l) : ∃ j, f a j = true := by
  induction l generalizing w with
  | nil => simp at m
  | cons b l ih =>
    rw [testList,Bool.and_eq_true] at h
    rcases List.mem_cons.mp m with rfl|e
    · exact ⟨_,h.1⟩
    exact ih h.2 e

structure Part where
  reps : List Side
  actions : ℕ

def sideTest (n : ℕ) (M : Maps) (s : List Side) (A : Part) :=
  testList 12 (fun p i =>
    let f := move n M i
    i < M.count && s.all (fun q => act f q == q) && A.reps.contains (act f p))
    (pool (2^n)) A.actions

theorem side_sound {n : ℕ} {M : Maps} {s : List Side} {A : Part} (m : ValidMaps n M)
    (h : sideTest n M s A = true) {p : Side} (l : p ∈ pool (2^n)) :
    ∃ f, checks n f = true ∧ (∀ q ∈ s, act f q = q) ∧ act f p ∈ A.reps := by
  obtain ⟨i,w⟩ := of_test h l
  simp only [Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,beq_iff_eq,
    List.contains_iff_mem] at w
  exact ⟨_,m _ w.1.1,w.1.2,w.2⟩

def candidates (A B : Part) : List Code :=
  A.reps.flatMap fun a => B.reps.map fun b => (a,b)

theorem grow {L R : Maps} {s : List Code} {A B : Part}
    (l : ValidMaps 4 L) (r : ValidMaps 5 R) (size : s.length < 4)
    (a : sideTest 4 L (s.map Prod.fst) A = true)
    (b : sideTest 5 R (s.map Prod.snd) B = true) (h : Chosen I s) :
    ∃ p ∈ candidates A B, p ∉ s ∧ Chosen I (p::s) := by
  obtain ⟨t,p,stable,c⟩ := h
  obtain ⟨i,k⟩ := another I p size
  obtain ⟨f,hf,e,u⟩ := side_sound l a (p.1 (I.pick i)).1
  obtain ⟨g,hg,d,v⟩ := side_sound r b (p.1 (I.pick i)).2
  have fix (q : Code) (m : q ∈ s) : send f g q = q :=
    Prod.ext (e _ (List.mem_map_of_mem m)) (d _ (List.mem_map_of_mem m))
  have h' := transport hf hg p
  have own (q : Code) (m : q ∈ s) : q ∈ Set.range ((send f g ∘ t) ∘ I.pick) := by
    obtain ⟨j,rfl⟩ := c q m
    exact ⟨j,fix _ m⟩
  refine ⟨send f g (t (I.pick i)),List.mem_flatMap.mpr ⟨_,u,List.mem_map.mpr ⟨_,v,rfl⟩⟩,?_,
    _,h',I.stable hf hg p stable,?_⟩
  · intro m
    obtain ⟨j,hj⟩ := c _ m
    have jt : (t ∘ I.pick) j ∈ s := hj.symm ▸ m
    have q : (send f g ∘ t) (I.pick j) = (send f g ∘ t) (I.pick i) := (fix _ jt).trans hj
    exact k ((I.unique (inj h' q)) ▸ jt)
  intro q hq
  rcases List.mem_cons.mp hq with rfl|m
  · exact ⟨i,rfl⟩
  exact own _ m

def step (L R : Maps) (D : Bank) (s : List Code) (p : Code) (w : ℕ) :=
  let a := w % 256
  let b := (w >>> 8) % 2048
  let i := w >>> 19
  let moved := (p::s).map (send (move 4 L a) (move 5 R b))
  s.contains p || (a < L.count && b < R.count && i < D.size &&
    (entry D i).all fun q => moved.contains q)

structure Certificate where
  left : Part
  right : Part
  destinations : ℕ

def verify (L R : Maps) (D : Bank) (s : List Code) (c : Certificate) :=
  sideTest 4 L (s.map Prod.fst) c.left && sideTest 5 R (s.map Prod.snd) c.right &&
  testList 32 (step L R D s) (candidates c.left c.right) c.destinations

theorem next {L R : Maps} {D : Bank} {s : List Code} {c : Certificate}
    (l : ValidMaps 4 L) (r : ValidMaps 5 R) (size : s.length < 4)
    (v : verify L R D s c = true) (h : Chosen I s) : Reached I D := by
  simp only [verify,Bool.and_eq_true] at v
  obtain ⟨p,m,e,k⟩ := grow l r size v.1.1 v.1.2 h
  obtain ⟨w,g⟩ := of_test v.2 m
  simp only [step,Bool.or_eq_true,List.contains_iff_mem,e,false_or,Bool.and_eq_true,
    decide_eq_true_eq,List.all_eq_true] at g
  exact ⟨_,g.1.2,sent k (l _ g.1.1.1) (r _ g.1.1.2) g.2⟩

def Hit (I : Focus) (B : Bank) (n : ℕ) : Prop := ∃ i < n, Chosen I (entry B i)

theorem entry_length (B : Bank) (i : ℕ) : (entry B i).length = B.depth := by simp [entry]

def layer (L R : Maps) (B D : Bank) (l : List Certificate) (start : ℕ) : Bool :=
  match l with
  | [] => true
  | c::more => verify L R D (entry B start) c && layer L R B D more (start+1)

theorem layer_sound {L R : Maps} {B D : Bank} {l : List Certificate} {a : ℕ}
    (u : ValidMaps 4 L) (v : ValidMaps 5 R) (small : B.depth < 4)
    (h : layer L R B D l a = true) :
    ∀ i, a ≤ i → i < a+l.length → Chosen I (entry B i) → Reached I D := by
  induction l generalizing a with
  | nil =>
    simp
    omega
  | cons c l ih =>
    rw [layer,Bool.and_eq_true] at h
    intro i lo hi p
    by_cases e : i = a
    · subst i
      exact next u v (by rwa [entry_length]) h.1 p
    rw [List.length_cons] at hi
    exact ih h.2 _ (by omega) (by omega) p

end PlanePairs425
end
