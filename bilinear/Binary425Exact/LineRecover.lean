import Binary425Exact.LinePlans

/-!
# Three witnesses force membership in the projected kernel

All defects over one projection form a coset of the two-element
vertical kernel. Two of three recovered defects therefore agree.
Their last columns in the specified block follow distinct input
directions, forcing that block to vanish.
-/

set_option autoImplicit false
noncomputable section
namespace LineRecover425
open Module Projection425 ColumnProjection425 FifthColumn425 FifthBudget425
open Forty425 FortyCode425 FortyGrid425 FortyTypes425 FortySection425 FortyReduction425
open FortyRegular425 FortySolo425 FortyCount425 LinePlans425

def paid (W : Space) (i : Index) :=
  kind i = 3 ∨ (point i).2 ∈ projected W (FortyTypes425.block (kind i))

def Covers (S : Finset Index) (W : Space) :=
  ∀ i ∈ S, ∃ w ∈ W, defects4 takeFour w = (point i).2 ∧
    ∀ a, On (input i a) (valAt w a)

theorem covers {n : ℕ} {W : Space} {b : Fin n → Z × D} {f : Fin n → Index}
    (w : Witness 1 0x3f00 n W b f) : Covers (chosen f) W := by
  intro i m
  obtain ⟨k,rfl⟩ := selected.mp m
  exact ⟨(b k).2,(w.terms k).1,congrArg Prod.snd (w.projected k).symm,
    value_on (w.terms k) (w.projected k)⟩

variable {W : Space} {S : Finset Index} {i : Index}

theorem zero_axis (n : kind i ≠ 3) {w : D} (m : w ∈ W)
    (p : defects4 takeFour w = (point i).2) (z : valAt w (axisOf i) = 0) : paid W i := by
  have h : project takeFour (axis (axisOf i) w) = 0 :=
    zero_block _ _ (slot_ok _ n).1 _ (p.trans (square _ n))
  have e : FortyTypes425.block (kind i) = axis (axisOf i) := by
    unfold axisOf
    generalize kind i = t at *
    fin_cases t <;> first | rfl | contradiction
  refine .inr ⟨w,⟨m,LinearMap.mem_ker.mpr ?_⟩,p⟩
  rw [e]
  ext j k
  by_cases u : k = 4
  · subst k
    exact congrFun z j
  obtain ⟨l,rfl⟩ : ∃ l : Fin 4, l.castSucc = k := ⟨⟨k,by omega⟩,rfl⟩
  exact (project_apply (axis (axisOf i) w) j l).symm.trans (congrArg (fun M : Q => M j l) h)

theorem selected_paid (c : Covers S W) (m : i ∈ S) : paid W i := by
  by_cases h : kind i = 3
  · exact .inl h
  obtain ⟨w,m,p,t⟩ := c _ m
  apply zero_axis h m p
  have u := t (axisOf i)
  rw [(slot_ok _ h).2.2] at u
  exact u.elim id id

theorem restrict_on {a b c : X} (u : b = 0 ∨ b = a) (v : On b c) : On a c := by
  unfold On at *
  grind

def Over (W : Space) (i h : Index) :=
  ∃ w ∈ W, defects4 takeFour w = (point i).2 ∧
    On (input h (axisOf i)) (valAt w (axisOf i))

theorem add_three (c : Covers S W) {h s b : Index} (mh : h ∈ S) (ms : s ∈ S)
    (mb : b ∈ S) (u : works i h s b) : Over W i h := by
  obtain ⟨x,mx,px,hx⟩ := c _ mh
  obtain ⟨y,my,py,hy⟩ := c _ ms
  obtain ⟨z,mz,pz,hz⟩ := c _ mb
  refine ⟨x+y+z,W.add_mem (W.add_mem mx my) mz,?_,?_⟩
  · rw [map_add,map_add,px,py,pz,u.1]
  rw [val_add,val_add]
  exact on_add (on_add (hx _) (restrict_on u.2.1 (hy _))) (restrict_on u.2.2 (hz _))

theorem two (k : finrank F (vertical W) = 1) {x y t : D} (mx : x ∈ W) (my : y ∈ W)
    (mt : t ∈ W) (p : defects4 takeFour x = defects4 takeFour y)
    (q : defects4 takeFour x = defects4 takeFour t) : x = y ∨ x = t ∨ y = t := by
  classical
  let f : Fin 3 → ↥(vertical W) := ![0,
    ⟨x-y,W.sub_mem mx my,LinearMap.mem_ker.mpr (by rw [map_sub,p,sub_self])⟩,
    ⟨x-t,W.sub_mem mx mt,LinearMap.mem_ker.mpr (by rw [map_sub,q,sub_self])⟩]
  have no : ¬ Function.Injective f := by
    intro h
    have s := Fintype.card_le_of_injective f h
    rw [Fintype.card_fin,Module.card_eq_pow_finrank (K:=F),k,pow_one,ZMod.card] at s
    omega
  by_contra! d
  apply no
  intro a b e
  have r := congrArg Subtype.val e
  fin_cases a <;> fin_cases b <;> simp [f,sub_eq_zero,eq_comm,d.1,d.2.1,d.2.2] at r ⊢

theorem inside : ∀ i : Index, ∀ p ∈ plans i,
    p.1 ∈ allowed ∧ p.2.1 ∈ allowed ∧ p.2.2.1 ∈ allowed ∧ p.2.2.2 ∈ allowed := by
  decide +kernel

theorem recover {x : ℕ} (k : finrank F (vertical W) = 1) (c : Covers S W)
    (ok : ∀ j ∈ allowed, x.testBit j.val = false → j ∈ S) (t : gain x i = true) : paid W i := by
  simp only [gain,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq] at t
  by_cases n : kind i = 3
  · exact .inl n
  let l := ((plans i).filter (openPlan x)).map Prod.fst
  have sub : l.Sublist ((plans i).map Prod.fst) := List.filter_sublist.map _
  have nd : l.Nodup := (verified i).1.sublist sub
  have len : 3 ≤ l.length := by simpa [l] using t.resolve_left n
  have good (j) (m : j ∈ l) : hits (slot i) j ∧ Over W i j := by
    obtain ⟨p,g,rfl⟩ := List.mem_map.mp m
    obtain ⟨a,b⟩ := List.mem_filter.mp g
    obtain ⟨b₁,b₂,b₃,b₄⟩ := inside i p a
    simp only [openPlan,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true'] at b
    obtain ⟨hit,h₁,h₂⟩ := (verified i).2 p a
    refine ⟨hit,?_⟩
    rcases b.2 with s|s
    · exact add_three c (ok _ b₁ b.1.1) (ok _ b₂ b.1.2) (ok _ b₃ s) h₁
    exact add_three c (ok _ b₁ b.1.1) (ok _ b₂ b.1.2) (ok _ b₄ s) h₂
  let f : Fin 3 → Index := fun j => l.get (Fin.castLE len j)
  have inj : Function.Injective f := (List.nodup_iff_injective_get.mp nd).comp
    (Fin.castLE_injective _)
  have a (j : Fin 3) := good (f j) (List.get_mem _ _)
  choose w mw pw u using fun j => (a j).2
  have eq {j h : Fin 3} (ne : j ≠ h) (e : w j = w h) : paid W i := by
    apply zero_axis n (mw j) (pw j)
    by_contra v
    have r := (u j).resolve_left v
    have s := u h
    rw [← e] at s
    exact (slot_ok i n).1 (different _ _ _ (a j).1 (a h).1 (inj.ne ne) _
      (r.symm.trans (s.resolve_left v)) (r ▸ v))
  rcases two k (mw 0) (mw 1) (mw 2) ((pw 0).trans (pw 1).symm)
    ((pw 0).trans (pw 2).symm) with e|e|e
  · exact eq (by decide) e
  · exact eq (by decide) e
  exact eq (by decide) e

end LineRecover425
end
