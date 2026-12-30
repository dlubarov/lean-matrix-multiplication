import Binary425Exact.SupportMixed

/-!
# Conditional support certificates

A support is forced if every complete space of dimension at most twelve
has an active product in it. The support of a form that is nonzero on
the output is forced. We can also prove that a support X is forced by
assuming it is missed, deleting X from known forced supports and finding
thirteen independent restrictions. The resulting supports may be used
in later certificates in exactly the same way as the original ones.
-/

set_option autoImplicit false
namespace SupportTree425
open Module Projection425 ProductSpan425 SupportRank425 SupportData425 SupportMixed425
open Catalog425 (Pair)
open Products425 (products)
open Truth425 (Case)

def Hits (P : List Pair) (W : Space) (x : ℕ) : Prop :=
  ∃ i : Fin P.length, (product (P.get i)).2 ∈ W ∧ x.testBit i.val = true

def Forced (z : Case) (P : List Pair) (x : ℕ) : Prop :=
  ∀ {W : Space}, ProductSpan425.complete z W → finrank F W ≤ 12 → Hits P W x

def erase (x y : ℕ) := y ^^^ (y &&& x)

variable {z : Case} {P : List Pair} {W : Space} {x y : ℕ}

theorem output (e : products z = P) (h : ProductSpan425.complete z W)
    (cert : Obstruction P y) : Hits P W y := by
  obtain ⟨L,⟨M,v⟩,k⟩ := cert
  by_contra miss
  have le : Submodule.span F (active z W) ≤ L.ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨p,u,rfl⟩,t⟩
    rw [e] at u
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp u
    apply LinearMap.mem_ker.mpr
    have b : y.testBit i.val = false :=
      Bool.eq_false_iff.mpr (fun a => miss ⟨i,t,a⟩)
    rw [k]
    simp [TruthBits425.get,TruthBits425.bit,b]
  rw [h] at le
  exact v (LinearMap.mem_ker.mp (le ⟨Submodule.mem_top,W.zero_mem⟩))

theorem shrinks (a : ¬ Hits P W x) (b : Hits P W y) : Hits P W (erase x y) := by
  obtain ⟨i,t,v⟩ := b
  have m : x.testBit i.val = false := Bool.eq_false_iff.mpr (fun k => a ⟨i,t,k⟩)
  exact ⟨i,t,by simp [erase,Nat.testBit_xor,Nat.testBit_and,v,m]⟩

theorem bound {T : Table} (table : correct P T) (l : List Mix) (B : List ℕ)
    (cuts : l.all (isMix T) = true) (hits : ∀ y ∈ B, Hits P W y)
    (ok : verify B (l.map Prod.snd) = true) : l.length ≤ finrank F W := by
  rw [← Subspace.dual_finrank_eq, ← List.length_map (f := Prod.snd)]
  refine independent (Carries P W) B ?_ ?_ _ ?_ ok
  · intro x y a b r s i m
    rw [TruthBits425.xor,r i m,s i m]
    rfl
  · rintro x u r y m a rfl
    obtain ⟨i,t,v⟩ := hits y m
    have q : (x &&& y).testBit i.val = true := by rw [show x &&& y = y from beq_iff_eq.mp a, v]
    simp only [Nat.testBit_and,v,Bool.and_true] at q
    have b : TruthBits425.get i.val x = 0 := r i t
    simp [TruthBits425.get,TruthBits425.bit,q] at b
  intro x m
  obtain ⟨c,r,rfl⟩ := List.mem_map.mp m
  have hc := List.all_eq_true.mp cuts _ r
  simp only [isMix,Bool.and_eq_true,beq_iff_eq] at hc
  obtain ⟨G,m⟩ := factor _ hc.1
  refine ⟨G.domRestrict W,fun i _ => ?_⟩
  rw [← hc.2,← meaning table,m]
  rfl

def supports (B : List Block) (kids : List ℕ) := kids ++ B.map (fun b => b.2.1)

theorem force {T : Table} (e : products z = P) (table : correct P T)
    (l : List Mix) (B : List Block) (kids : List ℕ)
    (cuts : l.all (isMix T) = true) (blocks : B.all (isBlock T) = true)
    (children : ∀ y ∈ kids, Forced z P y) (size : l.length = 13)
    (ok : verify ((supports B kids).map (erase x)) (l.map Prod.snd) = true) :
    Forced z P x := by
  intro W h d
  by_contra miss
  suffices ∀ y ∈ (supports B kids).map (erase x), Hits P W y by
    exact Nat.not_succ_le_self 12 (size.ge.trans ((bound table l _ cuts this ok).trans d))
  intro y m
  obtain ⟨a,j,rfl⟩ := List.mem_map.mp m
  apply shrinks miss
  rcases List.mem_append.mp j with m|m
  · exact children a m h d
  obtain ⟨c,r,rfl⟩ := List.mem_map.mp m
  have hc := List.all_eq_true.mp blocks _ r
  simp only [isBlock,Bool.and_eq_true,beq_iff_eq] at hc
  exact output e h ⟨form c.1,⟨sample c.2.2,by rw [hc.2]; exact one_ne_zero⟩,
    fun i => by rw [← hc.1,meaning table]⟩

theorem lower (f : Forced z P 0) (h : ProductSpan425.complete z W) : 13 ≤ finrank F W := by
  by_contra! d
  obtain ⟨i,_,v⟩ := f h (Nat.le_of_lt_succ d)
  simp at v

end SupportTree425
