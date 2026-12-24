module
public import Fourteen.MaskTests
public import Fourteen.PrefixProof
@[expose] public section
namespace Fourteen.Matrix
open Search

def fixes (f : Input → Input) (l : Nat) (i : F) := restrictW f (mask l) = offset i

/-- Contracts for rejected cuts. They include inconsistent ranks, e.g. if
the third form is dependent, only constancy of that form is requested. -/
structure Prices (h : Tables) : Prop where
  pair : ∀ r t, r < 4096 → t < 4096 → ¬pureForm r →
    h.second r t = 0 → ∀ i, ∃ f, fixes f r i ∧ ConstantOn f (mask t) ∧ ¬sliced inputs target 11 f
  triple : ∀ r t z, r < 4096 → t < 4096 → z < 4096 → ¬pureForm r →
    h.second r t ≠ 0 → h.second r t ≠ 2 → h.third r t z = false →
    ∀ i j, ∃ f, fixes f r i ∧ fixes f t j ∧ ConstantOn f (mask z) ∧ ¬sliced inputs target 10 f

variable {f : Input → Input} {h : Tables} {x y a b k r t u v w : Nat}
theorem fixes.constant {i : F} (e : fixes f x i) : ConstantOn f (mask x) := by
  rcases bit_cases i with rfl|rfl
  · exact Or.inl e
  · exact Or.inr e

def remnant (x y r : Nat) := if r == x then y else x
theorem factor (hr : r ∈ [x,y,x ^^^ y]) (hu : u ∈ [0,remnant x y r]) :
    ∃ i, ∀ f, fixes f r i → Kills f (mask x) (mask y) ∧
      restrictW f (mask x * mask y) = restrictW f (mask u) := by
  have left (a b v : Nat) (hv : v ∈ [0,b]) :
      ∃ i, ∀ f, fixes f a i → restrictW f (mask a * mask b) = restrictW f (mask v) := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl
    · refine ⟨0,fun f e => ?_⟩
      change restrictW f (mask a) * restrictW f (mask b) = _
      rw [show restrictW f (mask a) = 0 from e,zero_mul,mask_zero,map_zero]
    · refine ⟨1,fun f e => ?_⟩
      change restrictW f (mask a) * restrictW f (mask _) = _
      rw [show restrictW f (mask a) = 1 from e,one_mul]
  by_cases e : r=x
  · subst r
    simp only [remnant,beq_self_eq_true,↓reduceIte] at hu
    obtain ⟨i,t⟩ := left x y u hu
    exact ⟨i,fun f g => ⟨Or.inl g.constant,t _ g⟩⟩
  simp [remnant,e] at hu
  simp [e] at hr
  rcases hr with hr|hr <;> subst r
  · obtain ⟨i,t⟩ := left y x u (by simpa)
    exact ⟨i,fun f g => ⟨Or.inr (Or.inl g.constant),by rw [mul_comm]; exact t _ g⟩⟩
  · have eq (f : Input → Input) :
        restrictW f (mask x * mask y) =
        restrictW f (mask x) * restrictW f (mask (x ^^^ y)) + restrictW f (mask x) := by
      rw [mask_xor,map_add,mul_add,square,add_comm _ (_*_),add_assoc,twice,add_zero]; rfl
    have ready {f i} (g : fixes f (x ^^^ y) i) : Kills f (mask x) (mask y) :=
      Or.inr (Or.inr (by rw [← mask_xor]; exact g.constant))
    rcases hu with hu|hu <;> subst u
    · exact ⟨1,fun f g => ⟨ready g,by rw [eq,show restrictW f _ = 1 from g,mul_one,twice,
        mask_zero,map_zero]⟩⟩
    · exact ⟨0,fun f g => ⟨ready g,by rw [eq,show restrictW f _ = 0 from g,mul_zero,zero_add]⟩⟩

def modes (x y r : Nat) := [0,remnant x y r]

theorem bits12 {a b : Nat} (ha : a < 4096) (hb : b < 4096) : a ^^^ b < 4096 :=
  Nat.xor_lt_two_pow (n:=12) ha hb

theorem side (hx : x < 4096) (hy : y < 4096) (e : r ∈ [x,y,x ^^^ y]) :
    r < 4096 := by
  simp at e
  rcases e with rfl|rfl|rfl
  · exact hx
  · exact hy
  · exact bits12 hx hy

theorem common_iff : common h x y t = true ↔
    ∀ r ∈ [x,y,x ^^^ y], h.second r t ≠ 0 := by simp [common,and_assoc]

theorem shifted_iff (d : x ≠ y) (e : y ≠ 0) : shifted h x y t = true ↔
    ∀ r ∈ [x,y,x ^^^ y], h.second r (t ^^^ remnant x y r) ≠ 0 := by
  have ne : x ^^^ y ≠ x := by
    intro f
    have a := congrArg (fun z => x ^^^ z) f
    simp [← Nat.xor_assoc] at a
    exact e a
  simp [shifted,remnant,Ne.symm d,ne,and_assoc]


structure Ready (x y : Nat) : Prop where
  rangeX : x < 4096
  rangeY : y < 4096
  ne : x ≠ y
  nz : y ≠ 0
  clean : ∀ r ∈ [x,y,x ^^^ y], ¬pureForm r

theorem ready_iff : startOK x y = true ↔ ∀ r ∈ [x,y,x ^^^ y], ¬pureForm r := by
  simp [startOK,and_assoc]

theorem ready {S : Reg Input} (p : Possible S) (q : Initial S x y) : Ready x y := by
  have e := p.ordinary (mask_mem x) (mask_mem y) q.mem q.out
  refine ⟨q.rangeX,q.rangeY,?_,?_,?_⟩
  · intro a
    exact q.out (by rw [a,square]; exact mask_mem _)
  · intro a
    exact q.out (by rw [a,mask_zero,mul_zero]; exact zero_mem _)
  · intro r hr v
    have u := mask_pure (side q.rangeX q.rangeY hr) v
    simp at hr
    rcases hr with g|g|g <;> subst r
    · exact e.1 u
    · exact e.2.1 u
    · rw [mask_xor] at u; exact e.2.2 u

def Forces (x y t k : Nat) :=
  ∀ f, Kills f (mask x) (mask y) →
    ConstantOn f (mask t + carried (mask x * mask y) k) → sliced inputs target 11 f

theorem rem_range (p : Ready x y) (r) : remnant x y r < 4096 := by
  unfold remnant; split
  · exact p.rangeY
  · exact p.rangeX

theorem carried_eq (e : k = 0 ∨ k = 1) {g : Wire Input}
    (a : restrictW f g = restrictW f (mask u)) (t) :
    restrictW f (mask t + carried g k) = restrictW f (mask (t ^^^ (k*u))) := by
  rcases e with rfl|rfl <;> simp [carried,mask_xor,a]

theorem shifted_bound (p : Ready x y) (e : k = 0 ∨ k = 1)
    (hr : u ∈ modes x y r) (ht : t < 4096) : t ^^^ (k*u) < 4096 := by
  rcases e with rfl|rfl
  · simpa
  · rw [one_mul]
    apply bits12 ht
    simp [modes] at hr
    rcases hr with rfl|g
    · decide
    · rw [g]; exact rem_range p _

theorem Forces.approved (z : Forces x y t k) (p : Ready x y) (d : Prices h)
    (e : k=0 ∨ k=1) (ht : t < 4096) (hr : r ∈ [x,y,x ^^^ y]) (hu : u ∈ modes x y r) :
    h.second r (t ^^^ (k*u)) ≠ 0 := by
  obtain ⟨i,hi⟩ := factor hr hu
  intro rej
  obtain ⟨f,a,b,c⟩ := d.pair _ _ (side p.rangeX p.rangeY hr)
    (shifted_bound p e hu ht) (p.clean _ hr) rej i
  obtain ⟨o,s⟩ := hi f a
  exact c (z f o (by unfold ConstantOn; rw [carried_eq e s]; exact b))

theorem Forces.common (z : Forces x y t k) (p : Ready x y) (d : Prices h)
    (e : k=0 ∨ k=1) (ht : t < 4096) : Search.common h x y t = true := by
  apply common_iff.mpr
  intro r hr
  simpa using z.approved p d e ht hr (u := 0) (by simp [modes])

theorem Forces.shifted (z : Forces x y t 1) (p : Ready x y) (d : Prices h)
    (ht : t < 4096) : Search.shifted h x y t = true := by
  apply (shifted_iff p.ne p.nz).mpr
  intro r hr
  simpa using z.approved p d (Or.inr rfl) ht hr (u := remnant x y r) (by simp [modes])
end Fourteen.Matrix
