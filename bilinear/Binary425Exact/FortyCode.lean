import Binary425Exact.Forty

/-!
# A binary code on the forty projections

For each of the three defect blocks, the four square matrices are
indexed by the two trailing bits of the vector being squared. The
entries in positions (b,b), (b,2), (b,3) and (2,3) give the four
indicator functions after a triangular change of basis.
-/

set_option autoImplicit false
namespace FortyCode425
open Module Projection425 ColumnProjection425 Forty425 TruthBits425

abbrev Slot := Fin 12
abbrev V := Slot → F

/-- Bit i of row j is the j-th coordinate of the projected defect of point i. -/
def row : Slot → ℕ := ![
  0x0202024401, 0x0404480804, 0x0850101010, 0x6020202040,
  0x0000003f00, 0x00003f0000, 0x003f000000, 0x3f00000000,
  0x2010088402, 0x0820820808, 0x0482201020, 0x8204102080]

def pivot : Slot → Index := ![0,2,4,6,8,16,24,32,1,3,5,7]

noncomputable section

def entry (i j : Fin 4) : Q →ₗ[F] F where
  toFun a := a i j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def line (b : Fin 4) : Fin 4 → Q →ₗ[F] F := ![
  entry b b + entry b 2 + entry b 3 + entry 2 3,
  entry b 2 + entry 2 3, entry b 3 + entry 2 3, entry 2 3]

def component : Slot → Defect →ₗ[F] F := ![
  (line 1 0).comp (LinearMap.fst F Q (Q × Q)),
  (line 1 1).comp (LinearMap.fst F Q (Q × Q)),
  (line 1 2).comp (LinearMap.fst F Q (Q × Q)),
  (line 1 3).comp (LinearMap.fst F Q (Q × Q)),
  (line 0 0).comp ((LinearMap.fst F Q Q).comp (LinearMap.snd F Q (Q × Q))),
  (line 0 1).comp ((LinearMap.fst F Q Q).comp (LinearMap.snd F Q (Q × Q))),
  (line 0 2).comp ((LinearMap.fst F Q Q).comp (LinearMap.snd F Q (Q × Q))),
  (line 0 3).comp ((LinearMap.fst F Q Q).comp (LinearMap.snd F Q (Q × Q))),
  (line 0 0).comp ((LinearMap.snd F Q Q).comp (LinearMap.snd F Q (Q × Q))),
  (line 0 1).comp ((LinearMap.snd F Q Q).comp (LinearMap.snd F Q (Q × Q))),
  (line 0 2).comp ((LinearMap.snd F Q Q).comp (LinearMap.snd F Q (Q × Q))),
  (line 0 3).comp ((LinearMap.snd F Q Q).comp (LinearMap.snd F Q (Q × Q)))]

def label : Defect →ₗ[F] V := LinearMap.pi component

set_option maxHeartbeats 10000000 in
theorem row_eq : ∀ i : Index, ∀ j : Slot, get i.val (row j) = label (point i).2 j := by
  decide +kernel

theorem pivot_eq (j : Slot) : label (point (pivot j)).2 = Pi.basisFun F Slot j := by
  funext k
  rw [← row_eq,Pi.basisFun_apply]
  exact (show ∀ a b : Slot, get (pivot a).val (row b) = (Pi.single a 1 : V) b by decide +kernel) j k

def encode (φ : Dual F V) : List Slot → ℕ
  | [] => 0
  | j :: js => if φ (Pi.basisFun F Slot j) = 0 then encode φ js else row j ^^^ encode φ js

def mask (φ : Dual F V) := encode φ (List.finRange 12)

theorem extract (φ : Dual F V) (i : Index) (l : List Slot) :
    get i.val (encode φ l) =
      φ ((l.map fun j => label (point i).2 j • Pi.basisFun F Slot j).sum) := by
  induction l with
  | nil => simp [encode,get_zero]
  | cons j l ih =>
    rw [encode,List.map_cons,List.sum_cons,map_add,map_smul,smul_eq_mul]
    split
    next h => rw [h,mul_zero,zero_add,ih]
    next h =>
      have e := (show ∀ a : F, a ≠ 0 → a = 1 by decide) _ h
      rw [TruthBits425.xor,row_eq,ih,e,mul_one]

theorem mask_bit (φ : Dual F V) (i : Index) : get i.val (mask φ) = φ (label (point i).2) := by
  rw [mask,extract,← List.sum_toFinset _ (List.nodup_finRange _),List.toFinset_finRange]
  congr 1
  simpa only [Pi.basisFun_repr] using (Pi.basisFun F Slot).sum_repr (label (point i).2)

theorem injective : Function.Injective mask := by
  intro φ ψ h
  apply (Pi.basisFun F Slot).ext
  intro j
  rw [← pivot_eq,← mask_bit,h,mask_bit]

theorem mask_zero : mask 0 = 0 := by
  unfold mask
  generalize List.finRange 12 = l
  induction l <;> simp_all [encode]

end
end FortyCode425
