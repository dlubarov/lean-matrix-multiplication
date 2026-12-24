module
public import Fourteen.Chart
@[expose] public section
namespace Fourteen.Matrix
open Search Submodule Module

def permits (b : Option Basis) (x : Nat) : Prop :=
  match b with
  | none => True
  | some p => combinations p x

def space (d : Chart) (n : Nat) (b : Option Basis) : Reg Input where
  carrier := {w | ∃ c < 2^n, permits b c ∧ w + labeled d c ∈ affine Input}
  zero_mem' := ⟨0,Nat.two_pow_pos _,by cases b; trivial; exact combines_zero _,
    by rw [labeled_zero,zero_add]; exact zero_mem _⟩
  add_mem' := by
    rintro w v ⟨c,hc,a,x⟩ ⟨j,hj,k,y⟩
    refine ⟨c ^^^ j,Nat.xor_lt_two_pow hc hj,?_,?_⟩
    · cases b
      · trivial
      · exact combines_xor a k
    · rw [labeled_xor,add_add_add_comm]
      exact (affine _).add_mem x y
  smul_mem' := by
    rintro r w ⟨c,hc,a,x⟩
    rcases bit_cases r with rfl|rfl
    · rw [zero_smul]
      exact ⟨0,Nat.two_pow_pos _,by cases b; trivial; exact combines_zero _,
        by rw [labeled_zero,zero_add]; exact zero_mem _⟩
    · rw [one_smul]; exact ⟨_,hc,a,x⟩

def Independent (d : Chart) (n : Nat) :=
  ∀ c < 2^n, c ≠ 0 → labeled d c ∉ affine Input

variable {d : Chart} {n c : Nat} {p : Basis} {b : Option Basis} {w : Wire Input}

theorem space_base : affine Input ≤ space d n b := by
  intro w h
  exact ⟨0,Nat.two_pow_pos _,by cases b; trivial; exact combines_zero _,by simpa [labeled_zero]⟩

theorem include_label (hc : c < 2^n) (e : permits b c) : labeled d c ∈ space d n b :=
  ⟨_,hc,e,by rw [twice]; exact zero_mem _⟩

theorem include_word (hc : c < 2^n) (e : permits b c) {l : Nat} {v : F} :
    labeled d c + fluct l v ∈ space d n b :=
  (space _ _ _).add_mem (include_label hc e) (space_base (fluct_free l v))

theorem space_all : space d n b ≤ space d n none := by
  rintro w ⟨c,hc,_,h⟩
  exact ⟨c,hc,True.intro,h⟩

theorem to_label (h : w ∈ space d n b) :
    ∃ c < 2^n, permits b c ∧ ∃ l < 4096, ∃ v, w = labeled d c + fluct l v := by
  obtain ⟨c,hc,ok,free⟩ := h
  rw [affine_input] at free
  obtain ⟨l,hl,v,t⟩ := encoding free
  exact ⟨c,hc,ok,l,hl,v,by rw [fluct,←t,add_left_comm,twice,add_zero]⟩

theorem space_out : space d n none ≤ required (parametrization d) := by
  intro w hw
  obtain ⟨c,_,_,l,_,v,rfl⟩ := to_label hw
  exact (required _).add_mem (qselect_data d d.cells c).1 (mem_sup_left (fluct_free l v))

theorem Independent.unique (e : Independent d n) (a : c < 2^n)
    {t} (u : t < 2^n) (h : labeled d c + labeled d t ∈ affine Input) : c = t := by
  by_contra diff
  have ne : c ^^^ t ≠ 0 := by
    intro z
    exact diff (by simpa [Nat.xor_assoc] using congrArg (· ^^^ t) z)
  rw [← labeled_xor] at h
  exact e _ (Nat.xor_lt_two_pow a u) ne h

theorem Independent.budget (e : Independent d n) :
    finrank F (affine Input) + n ≤ finrank F (space d n none) := by
  induction n with
  | zero => exact finrank_mono space_base
  | succ n ih =>
    have lt : 2^n < 2^(n+1) := Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _)
    have sub : space d n none ≤ space d (n+1) none := by
      rintro _ ⟨c,hc,k,g⟩
      exact ⟨_,hc.trans lt,k,g⟩
    have out : labeled d (2^n) ∉ space d n none := by
      rintro ⟨t,ht,_,free⟩
      exact (Nat.ne_of_gt ht) (e.unique lt (ht.trans lt) free)
    have grow1 := (grow out).trans (finrank_mono (extend_space sub (include_label lt True.intro)))
    have grow2 := ih (fun c hc => e c (hc.trans lt))
    omega

theorem missed {b : Basis} (h : b.length < n) : ∃ x < 2^n, ¬ combinations b x := by
  by_contra! bad
  have sub : Finset.range (2^n) ⊆ (points b).toList.toFinset := by
    intro x hx
    exact List.mem_toFinset.mpr (Array.mem_toList_iff.mpr
      ((points_correct b x).mpr (bad _ (Finset.mem_range.mp hx))))
  have lt : 2^b.length < 2^n := Nat.pow_lt_pow_right (by decide) h
  have le := (Finset.card_le_card sub).trans (List.toFinset_card_le _)
  simp [points_size] at le
  omega

theorem Independent.proper (e : Independent d n) (lt : p.length < n) :
    space d n (some p) < space d n none := by
  apply lt_of_le_not_ge space_all
  intro incl
  obtain ⟨x,hx,out⟩ := missed lt
  obtain ⟨t,ht,live,free⟩ := incl (include_label hx True.intro)
  exact out (e.unique hx ht free ▸ live)

theorem label_le {p q : Basis} (incl : ∀ x, combinations p x → combinations q x) :
    space d n (some p) ≤ space d n (some q) := by
  rintro _ ⟨x,a,b,c⟩
  exact ⟨x,a,incl x b,c⟩
end Fourteen.Matrix
