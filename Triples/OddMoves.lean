module
public import Triples.Projection
public import Triples.Decrease

/-! Strict gains when all color classes have odd size at least three. -/
@[expose] public section
namespace Triples

variable {x z n m r : ℤ}

lemma odd_five (h : Fits x 0 z n) (g : x+z ≥ 3) (k : 1 ≤ z)
    (odd : n%2=1) (u : 5 ≤ r) (v : r ≤ n) :
    2*(2*x+3*z) + After x 0 z n r < P x 0 z := by
  have c := h.mono (r := 5) (by omega) u v
  have := h.large (by omega)
  by_cases e : n = 5
  · have := after5O x 0 z e
    have := F_cross (0-x) k
    have := dropO x 0 z
    omega
  have := after5Q x 0 z (n := n) (by omega)
  have w := F_pair (0-x+3) (show 0 ≤ z-1 by omega)
  rw [show 0-x+3-2 = 0-x+1 by omega] at w
  have := F_cross (0-x) k
  have := dropQ x 0 z
  omega

lemma odd_big (h : Fits x 0 z n) (g : x+z ≥ 3) (k : 2 ≤ z)
    (odd : n%2=1) (u : 3 ≤ r) (v : r ≤ n)
    (w : m ≤ 2*x+3*z) (l : m+n-r ≤ 2*x+3*z) :
    2*m + After x 0 z n r < P x 0 z := by
  have a := h.nn.1
  have c := F_low (d := 0-x) (z := z-1) (.inl (by omega))
  have b := F_nn (0-x) (show 0 ≤ z by omega)
  by_cases k' : 5 ≤ r
  · have := odd_five h g (by omega) odd k' v
    omega
  by_cases i : n=3
  · have := after3R x 0 z i
    have := dropR x 0 z
    obtain rfl : r=3 := by omega
    omega
  by_cases j : r=4
  · subst r
    by_cases i5 : n=5
    · rw [after4R x 0 z i5]
      have := dropR x 0 z
      omega
    rw [after4L x 0 z (n := n) (by omega)]
    have := leftL x 0 (show 0 ≤ z by omega)
    omega
  obtain rfl : r=3 := by omega
  rw [after3W x 0 z (n := n) (by omega)]
  have := dropW x 0 z
  have := F_bound (d := 0-x+2) (show 0 ≤ (1:ℤ) by omega)
    (by omega) (show 0 ≤ z-1 by omega)
  omega

lemma odd_two (h : Fits x 0 z n) (k : 2 ≤ z) (u : 3 ≤ n) :
    2*(x+2*z) + After x 0 z n 2 ≤ P x 0 z := by
  by_cases e : n=3
  · rw [after2Z x 0 z e]
    have := leftZ x 0 (show 1 ≤ z by omega)
    omega
  have := h.large (by omega)
  rw [after2A x 0 z (n := n) (by omega)]
  have := dropA x 0 z
  have := F_low (d := 0-x+1) (z := z) (.inl (by omega))
  have := F_nn (0-x) (show 0 ≤ z by omega)
  omega

lemma odd_one (hx : 0 ≤ x) (g : x+z ≥ 3) (k : 2 ≤ z)
    (odd : n%2=1) (u : 3 ≤ n) :
    2*z + After x 0 z n 1 < P x 0 z := by
  rw [after1C x 0 z ⟨u,odd⟩]
  have := dropC x 0 z
  have := F_nn (0-x) (show 0 ≤ z by omega)
  have b : F (0-x+1) (z-1) ≤ 1 := by
    by_cases v : x=0
    · rw [show 0-x+1=1 by omega,F_one (by omega)]
      split_ifs <;> omega
    rw [F_low (.inl (by omega))]
    omega
  omega

lemma odd_split (hz : 3 ≤ z) : 4*z + P 0 2 (z-2) < P 0 0 z := by
  have e : P 0 0 z - P 0 2 (z-2) =
      2*(4*z-4+F (0-0) z-F (2-0) (z-2)) := by unfold P; ring
  have := F_nn (0-0) (show 0 ≤ z by omega)
  have := F_bound (d := 2-0) (show 0 ≤ (1:ℤ) by omega) (by omega)
    (show 0 ≤ z-2 by omega)
  omega

end Triples
