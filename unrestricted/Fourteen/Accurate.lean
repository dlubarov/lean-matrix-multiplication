module
public import Fourteen.LabelSpace
@[expose] public section
namespace Fourteen.Matrix
open Search Module

def Verified (d : Chart) (n : Nat) (h : Hints) :=
  ∀ c < 2^n, h.check c (d.rows c)

variable {d : Chart} {h : Hints} {n c l : Nat} {x t : F}

theorem rep_label (d : Chart) (c : Nat) : Represents (d.rows c) (labeled d c) :=
  (qselect_data d d.cells c).2.2

theorem Verified.ranks (ok : Verified d n h) (a : c < 2^n) (out : ¬combinations h.p c) :
    2 < finrank F (imageRows (labeled d c + fluct l x)) ∧
    ((4 < finrank F (imageRows (labeled d c + fluct l x))) ∨
      ∃ f, h.atC c = some f ∧ f.small ∧ sameRows (d.rows c) f.total) := by
  have k := ok c a
  have nz : c ≠ 0 := by rintro rfl; exact out (combines_zero _)
  have r := (rep_label d c).affine (fluct_free l x)
  simp only [Hints.check,beq_iff_eq,nz,spanned_iff,out,↓reduceIte] at k
  cases e : h.atC c with
  | none =>
    rw [e] at k
    have hi := r.rank (n:=4) k
    exact ⟨by omega,Or.inl hi⟩
  | some f =>
    simp only [e,Bool.and_eq_true_iff] at k
    exact ⟨r.rank k.1.1,Or.inr ⟨f,rfl,k.1.2,k.2⟩⟩

theorem Verified.indep (ok : Verified d n h) : Independent d n := by
  intro c hc ne free
  have k := ok c hc
  by_cases a : combinations h.p c
  · simp only [Hints.check,beq_iff_eq,ne,spanned_iff,a,↓reduceIte] at k
    have t := (rep_label d c).rank (n:=0) k
    rw [rank_affine free,finrank_bot] at t
    exact lt_irrefl _ t
  · have t := (ok.ranks (l:=0) (x:=0) hc a).1
    rw [rank_affine ((affine _).add_mem free (fluct_free 0 0)),finrank_bot] at t
    omega

theorem Verified.covers (ok : Verified d n h) (w) (hw : w ∈ space d n none)
    (e : ordinary w) : w ∈ space d n (some h.p) := by
  obtain ⟨c,hc,_,l,hl,v,rfl⟩ := to_label hw
  by_cases a : combinations h.p c
  · exact include_word (b:=some h.p) hc a
  exact False.elim ((not_lt_of_ge (rank_ordinary e)) (ok.ranks hc a).1)

theorem signal_at (h : Hints) (a : c < 2^n) :
    signalAt (signals h n) c = ((h.atC c).map tones).getD [] := by
  simp [signalAt,signals,a]

theorem Verified.signed (ok : Verified d n h) (a : c < 2^n) (out : ¬combinations h.p c)
    (hl : l < 4096) (e : Signed (labeled d c + fluct l x) t) :
    ∃ z ∈ signalAt (signals h n) c, l = z.1 ∧ x = t + asBit z.2 := by
  rcases (ok.ranks (l:=l) (x:=x) a out).2 with hi|⟨f,eq,sm,test⟩
  · exact False.elim ((not_lt_of_ge (rank_signed e)) hi)
  rw [signal_at h a,eq]
  exact frequency_of_pairs (rep_label d c) (qselect_data d d.cells c).2.1 sm test hl e
end Fourteen.Matrix
