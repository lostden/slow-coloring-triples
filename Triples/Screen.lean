module
public import Triples.Decrease

/-! If every live choice misses the target, bound each mark count in turn. -/
@[expose] public section
namespace Triples

variable {x y z m n r : ℤ}

structure Bad (x y z m n r : ℤ) extends Fits x y z n where
  lo : 0 ≤ r
  hi : r ≤ n
  gap : 0 < r → P x y z < 2*m + After x y z n r

namespace Bad

lemma coarse (b : Bad x y z m n r) (w : m ≤ 2*x+2*y+3*z)
    (w' : m+n-r ≤ 2*x+2*y+3*z) :
    r ≤ 3 ∧ (n = 3 → r ≤ 2) := by
  have h := b.toFits
  have g := b.gap
  have l := b.hi
  have k : r ≤ 3 := by
    by_contra neg
    have a := g (by omega)
    by_cases eq : r = 4
    · subst r
      have := h.four (s := m) (by omega) w w'
      omega
    · have := h.five (r := r) (by omega) l
      omega
  refine ⟨k,?_⟩
  intro e
  by_contra neg
  obtain rfl : r = 3 := by omega
  have a := g (by omega)
  have := h.large (by omega)
  have := after3R x y z e
  have := leftR x y (z := z) (by omega)
  omega

lemma amount1 (b : Bad x y z m n r) (c : r ≤ 3 ∧ (n = 3 → r ≤ 2)) :
    r ≤ X n + 2*Y n + 2*Z n := by
  have := b.hi
  have := b.hn
  unfold X Y Z
  split_ifs <;> omega

lemma refine1 (b : Bad x y z m n r) (w : m ≤ x+2*y+2*z) :
    (n = 2 → r ≤ 1) ∧ (n = 4 → r ≤ 2) := by
  have h := b.toFits
  have := leftY x y h.nn.2.2
  have := b.hi
  constructor <;> intro e <;> by_contra neg
  · have := h.mono (r := 2) (s := r) (by omega) (by omega) (by omega)
    have := after2Y x y z e
    have := b.gap (by omega)
    omega
  · have := h.mono (r := 3) (s := r) (by omega) (by omega) (by omega)
    have := after3Y x y z e
    have := b.gap (by omega)
    omega

lemma amount2 (b : Bad x y z m n r) (c : r ≤ 3 ∧ (n = 3 → r ≤ 2))
    (e : (n = 2 → r ≤ 1) ∧ (n = 4 → r ≤ 2)) : r ≤ X n + Y n + 2*Z n := by
  have := b.hi
  have := b.hn
  unfold X Y Z
  split_ifs <;> omega

lemma refine2 (b : Bad x y z m n r) (w : m ≤ x+y+2*z) :
    (n = 3 → r ≤ 1) ∧ (n ≥ 5 ∧ n%2 = 1 → r ≤ 2) := by
  have h := b.toFits
  have := b.hi
  constructor <;> intro e <;> by_contra neg <;> have := h.large (by omega)
  · have := h.mono (r := 2) (s := r) (by omega) (by omega) (by omega)
    have := after2Z x y z e
    have := leftZ x y (z := z) (by omega)
    have := b.gap (by omega)
    omega
  · have := h.mono (r := 3) (s := r) (by omega) (by omega) (by omega)
    have := after3W x y z e
    have := leftW (x := x) (z := z) (by omega) y (by omega)
    have := b.gap (by omega)
    omega

lemma amount3 (b : Bad x y z m n r) (c : r ≤ 3 ∧ (n = 3 → r ≤ 2))
    (e : (n = 2 → r ≤ 1) ∧ (n = 4 → r ≤ 2))
    (f : (n = 3 → r ≤ 1) ∧ (n ≥ 5 ∧ n%2 = 1 → r ≤ 2)) :
    r ≤ X n + Y n + Z n := by
  have := b.hi
  have := b.hn
  unfold X Y Z
  split_ifs <;> omega

lemma ones (b : Bad x y z m n r) (e : (n = 2 → r ≤ 1) ∧ (n = 4 → r ≤ 2))
    (f : (n = 3 → r ≤ 1) ∧ (n ≥ 5 ∧ n%2 = 1 → r ≤ 2))
    (w : m ≤ x+y+z) (t : 0 < r) : 2 ≤ n ∧ r = 1 := by
  have := b.hi
  have h := b.toFits
  have := b.gap t
  have := leftA x y h.nn.2.2
  by_cases k : n = 1
  · have := h.mono (r := 1) (s := r) (by omega) (by omega) (by omega)
    have := after1A x y z k
    omega
  by_cases l : r ≥ 2
  · have := h.mono (r := 2) (s := r) (by omega) l (by omega)
    have := after2A x y z (n := n) (by omega)
    omega
  omega

end Bad

end Triples
