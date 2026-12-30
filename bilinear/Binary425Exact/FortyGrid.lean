import Binary425Exact.FortyTriples

/-!
# The twelve vertices and sixteen edges

The exceptional product list has two points over each vertex and
one over each edge. An edge has one vertex of each of three colours.
Two distinct edges can agree in at most one vertex. This module
checks the indexing, the left inputs and the projected defects.
-/

set_option autoImplicit false
namespace FortyGrid425
open Module Projection425 ColumnProjection425 FifthColumn425 Forty425
open FortyCode425 FortyTypes425 FortyPerm425

abbrev Axis := Fin 3
abbrev Edge := Fin 16

def colour (j : Slot) : Axis := ⟨j.val / 4,by omega⟩
def unit (j : Slot) (b : Fin 2) : Index :=
  if b = 0 then pivot j else ![14,22,30,38,9,18,27,36,15,23,31,39] j
def edge : Edge → Index := ![10,11,12,13,17,19,20,21,25,26,28,29,33,34,35,37]
def vertex (e : Edge) : Axis → Slot := ![
  ⟨e.val % 4,by omega⟩,⟨4 + e.val / 4,by omega⟩,
  ![8,9,10,11,9,8,11,10,10,11,8,9,11,10,9,8] e]

theorem coloured : ∀ e : Edge, ∀ a : Axis, colour (vertex e a) = a := by decide +kernel

theorem common : ∀ e g : Edge, ∀ a b : Axis, vertex e a = vertex g a →
    vertex e b = vertex g b → a = b ∨ e = g := by decide +kernel

def index : ((Slot × Fin 2) ⊕ Edge) → Index
  | .inl (j,b) => unit j b
  | .inr e => edge e

theorem bij : Function.Bijective index := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  constructor
  · exact show ∀ i j, index i = index j → i = j by decide +kernel
  · simp [Slot,Edge,Index]

theorem units : ∀ (j : Slot) (b : Fin 2), kind (unit j b) ≠ 3 := by decide +kernel
theorem edges : ∀ e : Edge, kind (edge e) = 3 := by decide +kernel

theorem sum_points (f : Index → ℕ) :
    ∑ i, f i = (∑ j : Slot, ∑ b : Fin 2, f (unit j b)) + ∑ e, f (edge e) := by
  rw [← Equiv.sum_comp (Equiv.ofBijective index bij) f,Fintype.sum_sum_type,Fintype.sum_prod_type]
  rfl

noncomputable section

def axis : Axis → FifthBudget425.Map := ![p,q,r]
def input (i : Index) : Axis → X := ![x i,y i,x i+y i]
def vec (j : Slot) : X := input (pivot j) (colour j)
def sq (j : Slot) := (point (pivot j)).2
def valAt (d : D) (a : Axis) : X := fun t => axis a d t 4

theorem val_add (d w : D) (a : Axis) :
    valAt (d+w) a = valAt d a + valAt w a := by
  funext u
  simp [valAt]

theorem vec_inj : Function.Injective vec := by
  exact show ∀ i j : Slot, vec i = vec j → i = j by decide +kernel

theorem unit_input : ∀ j : Slot, ∀ b : Fin 2, ∀ a : Axis,
    input (unit j b) a = 0 ∨ input (unit j b) a = vec j := by decide +kernel

theorem unit_zero : ∀ j : Slot, ∀ a : Axis, colour j ≠ a →
    input (unit j 0) a = 0 ∨ input (unit j 1) a = 0 := by decide +kernel

theorem edge_input : ∀ e : Edge, ∀ a : Axis,
    input (edge e) a = vec (vertex e a) := by decide +kernel

set_option maxHeartbeats 10000000
theorem unit_sq : ∀ (j : Slot) (b : Fin 2), (point (unit j b)).2 = sq j := by
  decide +kernel

set_option maxHeartbeats 40000000 in
theorem edge_sq : ∀ e : Edge, (point (edge e)).2 =
    sq (vertex e 0) + sq (vertex e 1) + sq (vertex e 2) := by
  decide +kernel

theorem zero_block (j : Slot) (a : Axis) (ne : colour j ≠ a) :
    ∀ d : D, defects4 takeFour d = sq j → project takeFour (axis a d) = 0 := by
  intro d m
  have z : ∀ j : Slot, ∀ a : Axis, colour j ≠ a →
      ![Prod.fst (sq j),(sq j).2.1,(sq j).2.2] a = 0 := by decide +kernel
  have t : project takeFour (axis a d) =
      ![(defects4 takeFour d).1,(defects4 takeFour d).2.1,(defects4 takeFour d).2.2] a := by
    fin_cases a <;> rfl
  rw [t,m]
  exact z j a ne

end
end FortyGrid425
