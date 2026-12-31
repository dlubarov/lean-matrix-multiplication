import Binary425Exact.Rectangles

/-!
# A span test for pairs of planes

A rectangle has a private invertible functional precisely when the span
of the other rectangles contains no entire row and no entire column.
There are three of each over the two-element field.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 3000000
noncomputable section
namespace Rectangles425
open Module Projection425

def strip (S : Submodule F Z) (a b : Z) : Prop := a ∉ S ∨ b ∉ S

def Free (S : Submodule F Z) (t : Box) : Prop :=
  let a := outer t.x t.u
  let b := outer t.x t.v
  let c := outer t.y t.u
  let d := outer t.y t.v
  strip S a b ∧ strip S c d ∧ strip S (a+c) (b+d) ∧
  strip S a c ∧ strip S b d ∧ strip S (a+b) (c+d)

abbrev Four := F × F × F × F

def values (t : Box) (φ : Dual F Z) : Four :=
  (φ (outer t.x t.u), φ (outer t.x t.v), φ (outer t.y t.u), φ (outer t.y t.v))

def nz (a b : F) : Prop := a ≠ 0 ∨ b ≠ 0

def nonsingular (z : Four) := z.1 * z.2.2.2 + z.2.1 * z.2.2.1 = 1

def rowTest (z : Four) : Prop := nz z.1 z.2.1

def otherRow (z w : Four) : Prop :=
  if z.2.2.1 = 0 ∧ z.2.2.2 = 0 then nz w.2.2.1 w.2.2.2
  else nz (w.1+w.2.2.1) (w.2.1+w.2.2.2)

def otherColumn (z w : Four) : Prop :=
  if z.1 = 0 then nz w.1 w.2.2.1
  else if z.2.1 = 0 then nz w.2.1 w.2.2.2
  else nz (w.1+w.2.1) (w.2.2.1+w.2.2.2)

instance (a b : F) : Decidable (nz a b) := by unfold nz; infer_instance
instance (z : Four) : Decidable (nonsingular z) := by unfold nonsingular; infer_instance
instance (z : Four) : Decidable (rowTest z) := by unfold rowTest; infer_instance
instance (z w : Four) : Decidable (otherRow z w) := by unfold otherRow; split <;> infer_instance
instance (z w : Four) : Decidable (otherColumn z w) := by
  unfold otherColumn
  split
  · infer_instance
  split <;> infer_instance

/-- Start with a nonzero first row. If this matrix is singular,
the next two tests ask for matrices acting nontrivially on its left
and right kernels. At least one of the matrices or pair sums works. -/
theorem three : ∀ z r c : Four, rowTest z → otherRow z r → otherColumn z c →
    nonsingular z ∨ nonsingular r ∨ nonsingular c ∨
    nonsingular (z+r) ∨ nonsingular (z+c) ∨ nonsingular (r+c) := by
  decide +kernel

theorem six : ∀ z : Four, nonsingular z →
    nz z.1 z.2.1 ∧ nz z.2.2.1 z.2.2.2 ∧ nz (z.1+z.2.2.1) (z.2.1+z.2.2.2) ∧
    nz z.1 z.2.2.1 ∧ nz z.2.1 z.2.2.2 ∧ nz (z.1+z.2.1) (z.2.2.1+z.2.2.2) := by
  decide +kernel

theorem read_strip {S : Submodule F Z} {a b : Z} (h : strip S a b) :
    ∃ φ : Dual F Z, S ≤ φ.ker ∧ nz (φ a) (φ b) := by
  have read (x : Z) (hx : x ∉ S) : ∃ φ : Dual F Z, S ≤ φ.ker ∧ φ x ≠ 0 := by
    obtain ⟨f,hf,k⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hx (by infer_instance)
    refine ⟨f,?_,hf⟩
    intro u hu
    have m : f u ∈ S.map f := Submodule.mem_map_of_mem hu
    rw [k] at m
    exact LinearMap.mem_ker.mpr (by simpa using m)
  rcases h with h|h
  · obtain ⟨φ,k,g⟩ := read a h
    exact ⟨φ,k,.inl g⟩
  obtain ⟨φ,k,g⟩ := read b h
  exact ⟨φ,k,.inr g⟩

theorem free_iff (S : Submodule F Z) (t : Box) :
    Free S t ↔ ∃ φ : Dual F Z, S ≤ φ.ker ∧ det φ t = 1 := by
  constructor
  · rintro ⟨h₀,h₁,h₂,h₃,h₄,h₅⟩
    obtain ⟨φ,p,z⟩ := read_strip h₀
    have hr : ∃ ψ : Dual F Z, S ≤ ψ.ker ∧ otherRow (values t φ) (values t ψ) := by
      unfold otherRow
      split
      · exact read_strip h₁
      obtain ⟨ψ,k,v⟩ := read_strip h₂
      rw [map_add,map_add] at v
      exact ⟨ψ,k,v⟩
    have hc : ∃ ψ : Dual F Z, S ≤ ψ.ker ∧ otherColumn (values t φ) (values t ψ) := by
      unfold otherColumn
      split
      · exact read_strip h₃
      split
      · exact read_strip h₄
      obtain ⟨ψ,k,v⟩ := read_strip h₅
      rw [map_add,map_add] at v
      exact ⟨ψ,k,v⟩
    obtain ⟨ψ,q,r⟩ := hr
    obtain ⟨θ,k,c⟩ := hc
    have lin {f g : Dual F Z} (m : S ≤ f.ker) (n : S ≤ g.ker) : S ≤ (f+g).ker := by
      intro a ha
      rw [LinearMap.mem_ker,LinearMap.add_apply,LinearMap.mem_ker.mp (m ha),
        LinearMap.mem_ker.mp (n ha),add_zero]
    rcases three (values t φ) (values t ψ) (values t θ) z r c with e|e|e|e|e|e
    · exact ⟨φ,p,e⟩
    · exact ⟨ψ,q,e⟩
    · exact ⟨θ,k,e⟩
    · exact ⟨φ+ψ,lin p q,e⟩
    · exact ⟨φ+θ,lin p k,e⟩
    · exact ⟨ψ+θ,lin q k,e⟩
  rintro ⟨φ,k,e⟩
  have gives {a b : Z} (h : nz (φ a) (φ b)) : strip S a b := by
    exact Or.imp (fun ne m => ne (LinearMap.mem_ker.mp (k m)))
      (fun ne m => ne (LinearMap.mem_ker.mp (k m))) h
  obtain ⟨h₀,h₁,h₂,h₃,h₄,h₅⟩ := six (values t φ) e
  exact ⟨gives h₀,gives h₁,gives (by rw [map_add,map_add]; exact h₂),gives h₃,gives h₄,
    gives (by rw [map_add,map_add]; exact h₅)⟩

def corners (t : Box) : Set Z :=
  {outer t.x t.u, outer t.x t.v, outer t.y t.u, outer t.y t.v}

def space (s : Set Box) : Submodule F Z :=
  Submodule.span F {z | ∃ t ∈ s, z ∈ corners t}

theorem annihilates (s : Set Box) (φ : Dual F Z) :
    space s ≤ φ.ker ↔ ∀ t ∈ s, ZeroOn φ t := by
  rw [space,Submodule.span_le]
  simp [Set.subset_def,ZeroOn,corners,LinearMap.mem_ker]
  grind

def Good (s : Set Box) := ∀ t ∈ s, Free (space (s \ {t})) t

variable {J : Type} {t : J → Box}

theorem distinct (h : Separated t) : Function.Injective t := by
  intro i j e
  by_contra ne
  obtain ⟨φ,p,k⟩ := h j
  have d : ZeroOn φ (t j) := e ▸ k i ne
  obtain ⟨a,b,_,_⟩ := d
  simp [det,a,b] at p

theorem good_iff : Separated t ↔ Function.Injective t ∧ Good (Set.range t) := by
  constructor
  · intro h
    refine ⟨distinct h,?_⟩
    rintro _ ⟨i,rfl⟩
    obtain ⟨φ,p,k⟩ := h i
    refine (free_iff _ _).mpr ⟨φ,(annihilates _ _).mpr ?_,p⟩
    rintro _ ⟨⟨j,rfl⟩,ne⟩
    exact k j (fun e => ne (e ▸ Set.mem_singleton _))
  rintro ⟨inj,h⟩ i
  obtain ⟨φ,k,p⟩ := (free_iff _ _).mp (h _ ⟨i,rfl⟩)
  refine ⟨φ,p,fun j ne => (annihilates _ _).mp k _ ⟨⟨j,rfl⟩,?_⟩⟩
  exact fun e => ne (inj (Set.mem_singleton_iff.mp e))

end Rectangles425
end
