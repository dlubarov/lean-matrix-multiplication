import Binary425Exact.SupportRank

/-!
# A checker for sparse linear forms on product lists

Number the entries of P, Q, R and the output consecutively, in row
order within each matrix. A cut uses defect entries only. For each
output obstruction a matrix unit witnesses a nonzero output part.
-/

set_option autoImplicit false
namespace SupportData425
open Module Projection425 FifthColumn425 TruthBits425 ProductSpan425 SupportRank425
open Catalog425 (Pair)
open Products425 (products)
open Truth425 (Case)

abbrev Full := Z × D
abbrev Entry := Fin 80
abbrev Row := List Entry
abbrev Table := Entry → ℕ
abbrev Cut := Entry × ℕ
abbrev Block := Row × ℕ × ℕ

def entryRow (j : ℕ) : Fin 4 := ⟨j / 5 % 4,by omega⟩
def entryCol (j : ℕ) : Fin 5 := ⟨j % 5,by omega⟩

noncomputable section
def atPos (j : ℕ) : Z →ₗ[F] F where
  toFun M := M (entryRow j) (entryCol j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def coordinate (j : Entry) : Dual F Full :=
  let u := atPos j.val
  let defect := LinearMap.snd F Z D
  if j.val < 20 then (u.comp p).comp defect else
  if j.val < 40 then (u.comp q).comp defect else
  if j.val < 60 then (u.comp r).comp defect else
    u.comp (LinearMap.fst F Z D)

def sample (j : ℕ) : Z := Matrix.of fun a b =>
  if a = entryRow j ∧ b = entryCol j then 1 else 0

def pack (L : Dual F Full) : List Pair → ℕ
  | [] => 0
  | a::l => (if L (product a) = 0 then 0 else 1) ||| (pack L l <<< 1)

theorem extract (L : Dual F Full) (P : List Pair) (i : Fin P.length) :
    TruthBits425.get i.val (pack L P) = L (product (P.get i)) := by
  induction P with
  | nil => exact i.elim0
  | cons a l ih =>
    cases i using Fin.cases with
    | zero =>
      rw [pack,List.get_cons_zero]
      change TruthBits425.get 0 _ = _
      unfold TruthBits425.get
      rw [Nat.testBit_or]
      have zz : (pack L l <<< 1).testBit 0 = false := by simp
      rw [zz,Bool.or_false]
      exact (show ∀ x : F, bit ((if x = 0 then 0 else 1 : ℕ).testBit 0) = x by decide) _
    | succ k =>
      rw [pack,show (a::l).get k.succ = l.get k from rfl,← ih k]
      unfold TruthBits425.get
      simp only [Fin.val_succ,Nat.testBit_or,Nat.testBit_shiftLeft,Nat.add_sub_cancel,
        show 1 ≤ k.val + 1 by omega,decide_true,Bool.true_and]
      have sm (x : ℕ) (s : x ≤ 1) : x.testBit (k.val+1) = false := by
        rw [Nat.add_comm,← Nat.testBit_shiftRight]
        simp [Nat.shiftRight_eq_div_pow,Nat.div_eq_of_lt (show x < 2 by omega)]
      rw [sm _ (by split <;> decide),Bool.false_or]

def form : Row → Dual F Full
  | [] => 0
  | i::l => coordinate i + form l

def combine (T : Table) : Row → ℕ
  | [] => 0
  | i::l => T i ^^^ combine T l

def correct (P : List Pair) (T : Table) := ∀ j, pack (coordinate j) P = T j

def isCut (T : Table) (c : Cut) := c.1.val < 60 && T c.1 == c.2
def isBlock (T : Table) (c : Block) :=
  combine T c.1 == c.2.1 && form c.1 (sample c.2.2,0) == 1

theorem meaning {P : List Pair} {T : Table} (h : correct P T) (l : Row) (i : Fin P.length) :
    form l (product (P.get i)) = TruthBits425.get i.val (combine T l) := by
  induction l with
  | nil => rw [combine,get_zero]; rfl
  | cons a l ih =>
    rw [combine,TruthBits425.xor,← h a,extract,form,LinearMap.add_apply,ih]

theorem bound {z : Case} {W : Space} (P : List Pair) (T : Table) (l : List Cut) (B : List Block)
    (e : products z = P) (table : correct P T) (cuts : l.all (isCut T) = true)
    (blocks : B.all (isBlock T) = true)
    (ok : verify (B.map (fun b => b.2.1)) (l.map Prod.snd) = true)
    (h : ProductSpan425.complete z W) : l.length ≤ finrank F W := by
  have a (j : Entry) (k : j.val < 60) :
      ∃ G : Dual F D, ∀ t : Full, coordinate j t = G t.2 := by
    unfold coordinate
    dsimp only
    split
    · exact ⟨(atPos j.val).comp p,fun _ => rfl⟩
    split
    · exact ⟨(atPos j.val).comp q,fun _ => rfl⟩
    exact ⟨(atPos j.val).comp r,fun _ => rfl⟩
  rw [← List.length_map (f:=Prod.snd)]
  refine SupportRank425.rank h e _ _ ?_ ?_ ok
  · intro x m
    obtain ⟨c,r,rfl⟩ := List.mem_map.mp m
    have hc := List.all_eq_true.mp cuts _ r
    simp only [isCut,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at hc
    obtain ⟨G,m⟩ := a _ hc.1
    refine ⟨G,fun i => ?_⟩
    rw [← m,← hc.2,← table,extract]
  intro y m
  obtain ⟨c,r,rfl⟩ := List.mem_map.mp m
  have hc := List.all_eq_true.mp blocks _ r
  simp only [isBlock,Bool.and_eq_true,beq_iff_eq] at hc
  exact ⟨form c.1,⟨sample c.2.2,by rw [hc.2]; exact one_ne_zero⟩,
    fun i => by rw [← hc.1,meaning table]⟩

end
end SupportData425
