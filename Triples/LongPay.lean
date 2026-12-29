module
public import Triples.Long

/-! Thresholds paid by the long moves. -/
@[expose] public section
namespace Triples

variable {x y z : ℤ}

lemma leftV (hx : 2 ≤ x) (hy : 1 ≤ y) (hz : 0 ≤ z) :
    2*(x+y+z) + P (x-2) (y-1) (z+1) ≤ P x y z := by
  have := (F_step (y-x) (show 0 ≤ z+1 by omega)).2
  have := F_up (y-x) hz
  have := dropV x y z
  omega

lemma leftW (hx : 1 ≤ x) (y : ℤ) (hz : 1 ≤ z) :
    2*(x+y+2*z) + P (x-1) (y+1) (z-1) ≤ P x y z := by
  have := F_cross (y-x) hz
  have w := (F_step (y-x+1) (show 0 ≤ z-1 by omega)).2
  rw [show y-x+1+1 = y-x+2 by omega] at w
  have := dropW x y z
  omega

lemma leftL (x y : ℤ) (hz : 0 ≤ z) :
    2*(2*x+2*y+3*z-1) + P (x-2) y z ≤ P x y z := by
  have w := F_pair (y-x+2) hz
  rw [show y-x+2-2 = y-x by omega] at w
  have := dropL x y z
  omega

lemma leftM (x : ℤ) (hy : 1 ≤ y) (hz : 0 ≤ z) :
    2*(2*x+2*y+3*z) + P (x-1) (y-1) z ≤ P x y z := by
  have := dropM x y z
  omega

lemma leftN (hx : 3 ≤ x) (hy : 1 ≤ y) (hz : 0 ≤ z) :
    2*(2*x+2*y+3*z) + P (x-3) (y-1) (z+1) ≤ P x y z := by
  have := dropN x y z
  have w := F_pair (y-x+2) (show 0 ≤ z+1 by omega)
  rw [show y-x+2-2=y-x by omega] at w
  have := F_up (y-x) hz
  by_cases h : y-x+2 ≤ 0
  · have := F_low (z := z+1) (.inl h)
    have := F_nn (y-x) hz
    omega
  omega

lemma leftO (hx : 1 ≤ x) (hy : 0 ≤ y) (hz : 1 ≤ z) :
    2*(2*x+2*y+3*z) + P (x-1) y (z-1) ≤ P x y z := by
  have := F_cross (y-x) hz
  have := dropO x y z
  omega

lemma leftQ (hx : 2 ≤ x) (y : ℤ) (hz : 1 ≤ z) :
    2*(2*x+2*y+3*z) + P (x-2) (y+1) (z-1) ≤ P x y z := by
  have w := F_pair (y-x+3) (show 0 ≤ z-1 by omega)
  rw [show y-x+3-2 = y-x+1 by omega] at w
  have := F_cross (y-x) hz
  have := dropQ x y z
  omega

end Triples
