module
public import Mathlib.Data.Int.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Ring.Int
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Image
public import Mathlib.Tactic.Tauto
public import Mathlib.Tactic.Linarith
public import Mathlib.Algebra.BigOperators.Group.Finset.Lemmas
public import Mathlib.Tactic.NormNum

/-! Standalone statements. The corresponding proofs are in Triples. -/
@[expose] public section
namespace Triples
open Finset

section

def F (d z : ℤ) : ℤ :=
  if d ≤ 0 ∨ 3*d+2 ≤ z then 0
  else if 3*d ≤ z then d
  else if 3*d-2 ≤ z then 2*d-1
  else z + F (d-2) z
termination_by d.toNat
decreasing_by omega

variable {d z : ℤ}

end

section

def P (x y z : ℤ) : ℤ :=
  (x+y+2*z)*(x+y+2*z+1) + y*(y+1) + 2 * F (y-x) z

variable {x y z : ℤ}

end

section

def X (n : ℤ) := if n ≤ 1 then n else n/2-1
def Y (n : ℤ) := if n = 0 then 0 else 1-n%2
def Z (n : ℤ) := if n ≤ 1 then 0 else n%2

def After (x y z n r : ℤ) :=
  P (x - X n + X (n-r)) (y - Y n + Y (n-r)) (z - Z n + Z (n-r))

structure Fits (x y z n : ℤ) : Prop where
  hn : 0 ≤ n
  hx : X n ≤ x
  hy : Y n ≤ y
  hz : Z n ≤ z

variable {x y z n : ℤ}

end

section

variable {ι : Type*} {D : Finset ι} {n r : ι → ℤ} {x y z m : ℤ}

structure Table (D : Finset ι) (n : ι → ℤ) (x y z : ℤ) : Prop where
  nn : ∀ i ∈ D, 0 ≤ n i
  Xsum : ∑ i ∈ D, X (n i) = x
  Ysum : ∑ i ∈ D, Y (n i) = y
  Zsum : ∑ i ∈ D, Z (n i) = z

end

section

structure Graph (V : Type*) where
  Adj : V → V → Prop
  symm : ∀ {x y}, Adj x y → Adj y x
  loop : ∀ x, ¬Adj x x

variable {V ι : Type*} [DecidableEq V] [DecidableEq ι] {G : Graph V}
  {S I M : Finset V} {D : Finset ι} {c : V → ι} {i j : ι} {t : ℕ}

def Free (G : Graph V) (I : Finset V) : Prop := ∀ ⦃x⦄, x ∈ I → ∀ ⦃y⦄, y ∈ I → ¬G.Adj x y

/-- A finite Lister strategy guaranteeing at least t total points. -/
inductive Win (G : Graph V) : Finset V → ℕ → Prop
  | zero (S : Finset V) : Win G S 0
  | play {S M : Finset V} {t : ℕ} (sub : M ⊆ S) (ne : M.Nonempty)
      (next : ∀ I ⊆ M, I.Nonempty → Free G I → Win G (S \ I) (t-M.card)) :
      Win G S t

def Score (G : Graph V) (S : Finset V) (t : ℕ) : Prop :=
  Win G S t ∧ ∀ k, Win G S k → k ≤ t

def fiber (c : V → ι) (S : Finset V) (i : ι) := S.filter (fun v => c v = i)

def size (c : V → ι) (S : Finset V) (i : ι) : ℤ := (fiber c S i).card

def Colors (G : Graph V) (S : Finset V) (c : V → ι) (D : Finset ι) : Prop :=
  (∀ v ∈ S, c v ∈ D) ∧ (∀ i ∈ D, Free G (fiber c S i))

def Complete (G : Graph V) (S : Finset V) (c : V → ι) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, c u ≠ c v → G.Adj u v

end

section

variable {x y z d a : ℤ}

theorem correction_zero (d : ℤ) (hz : 0 ≤ z) :
    F d z = 0 ↔ z = 0 ∨ d ≤ 0 ∨ 3*d+2 ≤ z := by
  sorry

def tr (q : ℤ) := q*(q+1)

end

section

variable {x y z a : ℤ}

def Rare (y z : ℤ) : Prop :=
    (y=1 ∧ 1 ≤ z ∧ z ≤ 4) ∨ (y=3 ∧ 0 ≤ z ∧ z ≤ 1) ∨ (y=5 ∧ z=0)

end

section

variable {ι : Type*} {D : Finset ι} {n : ι → ℤ} {x y z N H : ℤ}

def Special (N H : ℤ) : Prop :=
  (N=5 ∧ H=2) ∨ (N=8 ∧ H=3) ∨ (N=11 ∧ H=4) ∨ (N=14 ∧ H=5) ∨
  (N=6 ∧ H=3) ∨ (N=9 ∧ H=4) ∨ (N=10 ∧ H=5)

instance (N H : ℤ) : Decidable (Special N H) := by unfold Special; infer_instance

/-- Twice the sharp bound. -/
def cap (N H : ℤ) : ℤ :=
  tr ((N+H)/2) + if (N+H)%2=0 then 0 else if Special N H then 4 else 2

end

section

variable {V ι : Type*} [DecidableEq V] [DecidableEq ι] {G : Graph V}
  {S I M : Finset V} {D : Finset ι} {c : V → ι} {i j : ι} {t : ℕ}
  {x y z : ℤ}

theorem coloring_bound (p : Colors G S c D) (q : Table D (size c S) x y z)
    (w : Win G S t) : 2*(t:ℤ) ≤ P x y z := by
  sorry

end

section

variable {V ι : Type*} [DecidableEq V] [DecidableEq ι] {G : Graph V}
  {S I M : Finset V} {D : Finset ι} {c : V → ι} {i j : ι} {t : ℕ}
  {x y z : ℤ}

theorem exact_score (p : Colors G S c D) (q : Table D (size c S) x y z)
    (h : Complete G S c) (sm : ∀ i ∈ D, size c S i ≤ 3) :
    ∃ t, Score G S t ∧ 2*(t:ℤ) = P x y z := by
  sorry

theorem order_bound (p : Colors G S c D) (ne : ∀ i ∈ D, 1 ≤ size c S i)
    (w : Win G S t) : 2*(t:ℤ) ≤ cap S.card D.card := by
  sorry

end

section

def apart : Graph (ℕ × ℕ) where
  Adj a b := a.1 ≠ b.1
  symm := fun h => Ne.symm h
  loop := fun _ h => h rfl

def how (x y i : ℕ) := if i < x then 1 else if i < x+y then 2 else 3

def vertices (x y z : ℕ) : Finset (ℕ × ℕ) :=
  (range (x+y+z)).biUnion fun i => (range (how x y i)).image (fun j => (i,j))

end

section

theorem sharp (N H : ℕ) (lo : H ≤ N) (hi : N ≤ 3*H) :
    ∃ S : Finset (ℕ × ℕ), ∃ D : Finset ℕ, S.card = N ∧ D.card = H ∧
      Colors apart S Prod.fst D ∧ Complete apart S Prod.fst ∧
      (∀ i ∈ D, 1 ≤ size Prod.fst S i ∧ size Prod.fst S i ≤ 3) ∧
      ∃ t, Score apart S t ∧ 2*(t:ℤ) = cap N H := by
  sorry

variable {V ι : Type*} [DecidableEq V] [DecidableEq ι] {G : Graph V}
  {S : Finset V} {D : Finset ι} {c : V → ι} {t : ℕ}

theorem compression (p : Colors G S c D)
    {x y z : ℕ} (q : Table D (size c S) x y z) (w : Win G S t) :
    Win apart (vertices x y z) t := by
  sorry

end

section

variable {V ι : Type*} [DecidableEq V] [DecidableEq ι] {G : Graph V}
  {S I M : Finset V} {D : Finset ι} {c : V → ι} {i j : ι} {t : ℕ}
  {x y z : ℤ}

variable {v : V} {L q : ℤ}

def Limit (G : Graph V) (S : Finset V) (L : ℤ) := ∀ t, Win G S t → 2*(t:ℤ) ≤ L

theorem add_vertex (hv : v ∈ S) (b : Limit G (S.erase v) L)
    (p : 0 ≤ q) (k : L+2 ≤ tr q) (w : Win G S t) :
    2*(t:ℤ) ≤ L+2*q := by
  sorry

end

section

variable {V ι : Type*} [DecidableEq V] [DecidableEq ι] {G : Graph V}
  {S I M : Finset V} {D : Finset ι} {c : V → ι} {i j : ι} {t : ℕ}
  {x y z : ℤ}

/-- Between two disjoint independent pairs there is a missing edge. -/
def NoSquare (G : Graph V) (S : Finset V) : Prop :=
  ∀ A ⊆ S, ∀ B ⊆ S, A.card = 2 → B.card = 2 → Free G A → Free G B →
    Disjoint A B → ∃ u ∈ A, ∃ v ∈ B, ¬G.Adj u v

end

section

variable {V ι : Type*} [DecidableEq V] [DecidableEq ι] {G : Graph V}
  {S I M : Finset V} {D : Finset ι} {c : V → ι} {i j : ι} {t : ℕ}
  {x y z : ℤ}

theorem even_deficit {a : ℤ} (h : 3 ≤ a) (p : Colors G S c D)
    (ne : ∀ i ∈ D, 1 ≤ size c S i) (ns : NoSquare G S)
    (n : (S.card:ℤ) = D.card+2*a) :
    Limit G S (tr ((D.card:ℤ)+a) - 2*max 1 ((D.card:ℤ)-a)) := by
  sorry

theorem even_range {a : ℤ} (h : 3 ≤ a) (p : Colors G S c D)
    (ne : ∀ i ∈ D, 1 ≤ size c S i) (ns : NoSquare G S)
    (n : (S.card:ℤ) = D.card+2*a) (d : tr a ≤ 2*D.card) (w : Win G S t) :
    2*(t:ℤ) ≤ ((D.card:ℤ)+1)*S.card := by
  sorry

theorem odd_range {a : ℤ} (p : Colors G S c D)
    (ne : ∀ i ∈ D, 1 ≤ size c S i) (n : (S.card:ℤ) = D.card+2*a+1)
    (big : 6 ≤ D.card) (d : a*(a-1)+1 ≤ (D.card:ℤ)) (w : Win G S t) :
    2*(t:ℤ) ≤ ((D.card:ℤ)+1)*S.card := by
  sorry

end

section

variable {V : Type*} [DecidableEq V] {G : Graph V} {S M I Q A B : Finset V}
  {x y z : V} {c : V → V} {a b h k n t : ℕ}

def Clique (G : Graph V) (S : Finset V) : Prop :=
  ∀ ⦃u⦄, u ∈ S → ∀ ⦃v⦄, v ∈ S → u ≠ v → G.Adj u v

/-- A tree of cliques of order h (treewidth h−1). The first bag is a
clique, and each further vertex is attached exactly to an old (h−1)-clique. -/
inductive KTree (G : Graph V) (h : ℕ) : Finset V → Prop where
 | start {S : Finset V} (size : S.card = h) (complete : Clique G S) : KTree G h S
 | step {S Q : Finset V} {x : V} (old : KTree G h S) (fresh : x ∉ S) (sub : Q ⊆ S)
     (size : Q.card + 1 = h) (face : Clique G Q)
     (link : ∀ y ∈ S, G.Adj x y ↔ y ∈ Q) : KTree G h (insert x S)

theorem tree_even (g : KTree G h S) (lo : 3 ≤ a) (n : S.card = h+2*a)
    (big : a*(a+1) ≤ 2*h) (w : Win G S t) : 2*t ≤ (h+1)*S.card := by
  sorry

theorem tree_odd (g : KTree G h S) (n : S.card = h+2*a+1)
    (big : 6 ≤ h) (l : a*a+1 ≤ h+a) (w : Win G S t) : 2*t ≤ (h+1)*S.card := by
  sorry

end

section

theorem closed_form (d z : ℤ) (hz : 0 ≤ z) :
    let b := z/3
    let r := z%3
    let k := (d-b)/2
    F d z = if d<b then 0 else k*z +
      if (d-b)%2=0 then (if r=2 then 0 else b)
      else (if r=0 then 3*b else 2*b+1) := by
  sorry

end

section

variable {V ι : Type*} [DecidableEq V] [DecidableEq ι] {G : Graph V}
  {S I M : Finset V} {D : Finset ι} {c : V → ι} {i j : ι} {t : ℕ}
  {x y z : ℤ}

theorem exists_score (G : Graph V) (S : Finset V) : ∃! t, Score G S t := by
  sorry

theorem recurrence (e : S.Nonempty) :
    Score G S t ↔
    (∀ M ⊆ S, M.Nonempty → ∃ I ⊆ M, I.Nonempty ∧ Free G I ∧
      ∃ u, Score G (S \ I) u ∧ M.card + u ≤ t) ∧
    (∃ M ⊆ S, M.Nonempty ∧ ∀ I ⊆ M, I.Nonempty → Free G I →
      ∃ u, Score G (S \ I) u ∧ t ≤ M.card + u) := by
  sorry

end

end Triples
