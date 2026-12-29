module
public import Triples.Potential

/-! Thresholds paid by the short moves. -/
@[expose] public section
namespace Triples

variable {x y z : ℤ}

lemma leftA (x y : ℤ) (hz : 0 ≤ z) :
    2*(x+y+z) + P (x-1) y z ≤ P x y z := by
  have := (F_step (y-x) hz).2
  have := dropA x y z
  omega

lemma leftB (x y : ℤ) (hz : 0 ≤ z) :
    2*y + P (x+1) (y-1) z ≤ P x y z := by
  have := F_order hz (y-x)
  have w := F_order hz (y-x-1)
  rw [show y-x-1-1=y-x-2 by omega] at w
  have := dropB x y z
  omega

lemma leftC (x y : ℤ) (hz : 1 ≤ z) :
    2*(x+z) + P x (y+1) (z-1) ≤ P x y z := by
  have := F_cross (y-x) hz
  have := dropC x y z
  omega

lemma leftD (x y : ℤ) (hz : 0 ≤ z) :
    2*min x y + P (x-1) (y-1) (z+1) ≤ P x y z := by
  have := F_up (y-x) hz
  have := dropD x y z
  omega

lemma leftY (x y : ℤ) (hz : 0 ≤ z) :
    2*(x+2*y+2*z) + P x (y-1) z ≤ P x y z := by
  have := F_order hz (y-x)
  have := dropY x y z
  omega

lemma leftZ (x y : ℤ) (hz : 1 ≤ z) :
    2*(x+y+2*z) + P (x+1) y (z-1) ≤ P x y z := by
  have := F_diagonal (y-x) hz
  have := dropZ x y z
  omega

lemma leftR (x y : ℤ) (hz : 1 ≤ z) :
    2*(2*x+2*y+3*z) + P x y (z-1) ≤ P x y z := by
  have := F_down (y-x) hz
  have := dropR x y z
  omega

lemma eitherBC (x y : ℤ) (hz : 1 ≤ z) :
    2*(y+z) + P (x+1) (y-1) z ≤ P x y z ∨
    2*(y+z) + P x (y+1) (z-1) ≤ P x y z := by
  have := F_reply (y-x) hz
  have := dropB x y z
  have := dropC x y z
  omega

end Triples
