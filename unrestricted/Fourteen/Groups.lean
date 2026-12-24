module
public import Fourteen.Accurate
@[expose] public section
namespace Fourteen.Search

def put (p : Basis) (c : Nat) (m : Bucket) (k : Nat) :=
  m.insert k (insertRow (m.getD k p) c)

variable {p : Basis} {c v k : Nat} {m : Bucket}

theorem put_preserve (ks : List Nat) (h : combinations (m.getD k p) v) :
    combinations ((ks.foldl (put p c) m).getD k p) v := by
  induction ks generalizing m with
  | nil => exact h
  | cons j js ih =>
    apply ih
    simp only [put, Std.HashMap.getD_insert]
    split
    · rename_i t
      rw [eq_of_beq t]
      exact (insert_correct ..).mpr (Or.inl h)
    · exact h

theorem put_mem {ks : List Nat} (hk : k ∈ ks) :
    combinations ((ks.foldl (put p c) m).getD k p) c := by
  induction ks generalizing m with
  | nil => simp at hk
  | cons j js ih =>
    rcases List.mem_cons.mp hk with rfl|e
    · rw [List.foldl_cons]
      apply put_preserve
      simp only [put,Std.HashMap.getD_insert_self]
      exact (insert_correct ..).mpr (combines_row (by simp))
    · exact ih e

def acc (p : Basis) (f : Nat → List Nat) (m : Bucket) (c : Nat) :=
  (f c).foldl (put p c) m

theorem acc_mem (f : Nat → List Nat) (cs : List Nat)
    (e : combinations (m.getD k p) v ∨ (v ∈ cs ∧ k ∈ f v)) :
    combinations ((cs.foldl (acc p f) m).getD k p) v := by
  induction cs generalizing m with
  | nil => simpa using e
  | cons j js ih =>
    apply ih
    rcases e with h|⟨hv,h⟩
    · exact Or.inl (put_preserve _ h)
    rcases List.mem_cons.mp hv with rfl|ht
    · exact Or.inl (put_mem h)
    exact Or.inr ⟨ht,h⟩

theorem group_mem (f : Nat → List Nat) (cs : List Nat)
    (e : combinations p v ∨ (v ∈ cs ∧ k ∈ f v)) :
    combinations ((groups p f cs).getD k p) v :=
  acc_mem (m:=∅) f cs (by simpa using e)

theorem group_short {f : Nat → List Nat} {cs : List Nat} {n : Nat} (lt : p.length < n)
    (ok : shortGroups n p f cs) (key : Nat) : ((groups p f cs).getD key p).length < n := by
  rw [Std.HashMap.getD_eq_getD_getElem?]
  cases e : (groups p f cs)[key]? with
  | none => exact lt
  | some b =>
    exact of_decide_eq_true (List.all_eq_true.mp ok (key,b)
      (Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr e))

theorem short_span {cs : List Nat} (e : combinations p v ∨ v ∈ cs) :
    combinations (cs.foldl insertRow p) v := by
  rw [fold_correct]
  rcases e with g|g
  · exact ⟨0,combines_zero _,by simpa⟩
  · exact ⟨v,combines_row g,by rw [Nat.xor_self]; exact combines_zero _⟩

/-- The grouping test always returns a single small subspace covering
all the compatible labels for any one specified key. -/
theorem group_bound {n a b : Nat} {h : Hints} {s : SignalTable} {cs : List Nat}
    (lt : h.p.length < n) (check : matchingKeys n h s cs a b) (k : Nat) :
    ∃ r : Basis, r.length < n ∧ (∀ x, combinations h.p x → combinations r x) ∧
      ∀ x ∈ cs, (signalAt s (x ^^^ a)).isEmpty = false →
        (signalAt s (x ^^^ b)).isEmpty = false →
        (signalAt s (x ^^^ a ^^^ b)).isEmpty = false →
        (a = 0 → b = 0 → k ∈ coarse h x) → k ∈ signedKeys s a b x → combinations r x := by
  let ls := cs.filter fun x => !(signalAt s (x ^^^ a)).isEmpty &&
    !(signalAt s (x ^^^ b)).isEmpty && !(signalAt s (x ^^^ a ^^^ b)).isEmpty
  have inc (x) (hx : x ∈ cs) (u : (signalAt s (x ^^^ a)).isEmpty = false)
      (v : (signalAt s (x ^^^ b)).isEmpty = false)
      (w : (signalAt s (x ^^^ a ^^^ b)).isEmpty = false) : x ∈ ls :=
    List.mem_filter.mpr ⟨hx,by simp [u,v,w]⟩
  simp only [matchingKeys,Bool.or_eq_true_iff,Bool.and_eq_true_iff,beq_iff_eq,decide_eq_true_eq] at check
  rcases check with (e|⟨⟨ra,rb⟩,e⟩)|e
  · refine ⟨ls.foldl insertRow h.p,e,fun _ g => short_span (Or.inl g),?_⟩
    exact fun x hx u v w _ _ => short_span (Or.inr (inc x hx u v w))
  · refine ⟨(groups h.p (coarse h) ls).getD k h.p,group_short lt e k,
      fun _ g => group_mem _ _ (Or.inl g),?_⟩
    exact fun x hx u v w z _ => group_mem _ _ (Or.inr ⟨inc x hx u v w,z ra rb⟩)
  · refine ⟨(groups h.p (signedKeys s a b) ls).getD k h.p,group_short lt e k,
      fun _ g => group_mem _ _ (Or.inl g),?_⟩
    exact fun x hx u v w _ z => group_mem _ _ (Or.inr ⟨inc x hx u v w,z⟩)
end Fourteen.Search
