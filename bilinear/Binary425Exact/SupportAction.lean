import Binary425Exact.SupportTree
import Binary425Exact.FortyChanges

/-!
# Transporting forced supports by elementary changes of basis

The generators act on both inputs and permute the product list. The
induced change of defect coordinates transports complete spaces. Thus
an index set that must meet the active products can be moved along
any sequence of generators.
-/

set_option autoImplicit false
namespace SupportAction425
open Module Projection425 ProductSpan425 SupportTree425 FortyTransport425 CutSymmetry425
open Catalog425 (Pair)
open Truth425 (Case)
open Products425 (products)

variable {z : Case} {P : List Pair}

noncomputable def equiv {V : Type} [AddCommGroup V] [Module F V]
    (u : V →ₗ[F] V) (h : Function.Involutive u) : V ≃ₗ[F] V :=
  { u with invFun := u, left_inv := h, right_inv := h }

noncomputable def action (e : products z = P) (g : Change)
    (p : Fin P.length → Fin P.length)
    (a : ∀ i, product (P.get (p i)) = g.full (product (P.get i))) :
    Symmetry z where
  full := equiv g.full g.twice
  defect := equiv g.part g.twiceD
  project := g.project
  permute := by
    have one (b : Whole) (m : b ∈ available z) : g.full b ∈ available z := by
      obtain ⟨u,r,rfl⟩ := m
      rw [e] at r
      obtain ⟨i,rfl⟩ := List.mem_iff_get.mp r
      exact ⟨P.get (p i),by rw [e]; exact List.get_mem _ _,(a i).symm⟩
    intro b
    exact ⟨fun h => (g.twice b) ▸ one (g.full b) h,one b⟩

def push {n : ℕ} : List (Fin n) → ℕ → ℕ
  | [],_ => 0
  | i::l,x => (if x.testBit 0 then 2^i.val else 0) ||| push l (x >>> 1)

theorem bit {n : ℕ} (p : List (Fin n)) (x : ℕ) (j : Fin p.length) (h : x.testBit j.val = true) :
    (push p x).testBit (p.get j).val = true := by
  induction p generalizing x with
  | nil => exact j.elim0
  | cons i p ih =>
    cases j using Fin.cases with
    | zero =>
      change x.testBit 0 = true at h
      simp [push,h,Nat.testBit_or]
    | succ j =>
      rw [push,Nat.testBit_or,Bool.or_eq_true]
      exact Or.inr (ih _ j (by rw [Nat.testBit_shiftRight,Nat.add_comm]; exact h))

def lookup {n : ℕ} (p : List (Fin n)) (h : p.length = n) (i : Fin n) :=
  p.get (Fin.cast h.symm i)

theorem transport (e : products z = P) (g : Change) (p : List (Fin P.length))
    (h : p.length = P.length)
    (a : ∀ i, product (P.get (lookup p h i)) = g.full (product (P.get i)))
    {x : ℕ} (f : Forced z P x) : Forced z P (push p x) := by
  let s := action e g (lookup p h) a
  intro W c d
  obtain ⟨i,m,b⟩ := f (s.transport c) ((s.defect.finrank_map_eq W).le.trans d)
  refine ⟨lookup p h i,?_,bit p x (Fin.cast h.symm i) b⟩
  obtain ⟨u,t,q⟩ := Submodule.mem_map.mp m
  change g.part u = _ at q
  rw [a,g.project, ← q, g.twiceD]
  exact t

abbrev Key := Fin 4

/-- A finite collection of paths, sharing their common initial steps.
A marked edge contributes its destination to the returned list. -/
inductive Paths where
  | stop
  | next (k : Key) (y : ℕ) (keep : Bool) (under rest : Paths)

def visit {n : ℕ} (p : Key → List (Fin n)) : Paths → ℕ → List ℕ
  | .stop,_ => []
  | .next k y keep under rest,x =>
    if push (p k) x == y then
      (if keep then [y] else []) ++ visit p under y ++ visit p rest x
    else []

theorem visit_forced (p : Key → List (Fin P.length))
    (move : ∀ k x, Forced z P x → Forced z P (push (p k) x))
    (t : Paths) (x : ℕ) (f : Forced z P x) :
    ∀ y ∈ visit p t x, Forced z P y := by
  induction t generalizing x with
  | stop => simp [visit]
  | next k y keep under rest ih ir =>
    intro u m
    rw [visit] at m
    split at m
    · rename_i e
      have g : Forced z P (push (p k) x) := move k x f
      rw [beq_iff_eq.mp e] at g
      rcases List.mem_append.mp m with h|h
      · rcases List.mem_append.mp h with h|h
        · cases keep <;> simp at h
          subst u
          exact fun {_} => g
        exact fun {_} => ih y g u h
      exact fun {_} => ir x f u h
    simp at m

def forest {n : ℕ} (p : Key → List (Fin n)) (seeds : List (ℕ × Paths)) :=
  seeds.flatMap fun b => b.1 :: visit p b.2 b.1

theorem forest_forced (p : Key → List (Fin P.length))
    (move : ∀ k x, Forced z P x → Forced z P (push (p k) x))
    (seeds : List (ℕ × Paths)) (roots : ∀ x ∈ seeds.map Prod.fst, Forced z P x) :
    ∀ y ∈ forest p seeds, Forced z P y := by
  intro y m
  obtain ⟨⟨x,t⟩,m,r⟩ := List.mem_flatMap.mp m
  have f : Forced z P x := roots x (List.mem_map.mpr ⟨(x,t),m,rfl⟩)
  rcases List.mem_cons.mp r with rfl|r
  · exact fun {_} => f
  exact fun {_} => visit_forced p move t x f y r

end SupportAction425
