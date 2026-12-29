module
public import Triples.Choice

/-! Twice the claimed score and the changes for the six moves on small classes plus one move on a larger class. -/
@[expose] public section
namespace Triples

def P (x y z : ℤ) : ℤ :=
  (x+y+2*z)*(x+y+2*z+1) + y*(y+1) + 2 * F (y-x) z

variable {x y z : ℤ}

lemma P_empty : P 0 0 0 = 0 := by simp [P]

lemma P_nn (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) : 0 ≤ P x y z := by
  have hp : 0 ≤ x+y+2*z := by omega
  have := Int.mul_nonneg hp (show 0 ≤ x+y+2*z+1 by omega)
  have := Int.mul_nonneg hy (show 0 ≤ y+1 by omega)
  have := F_nn (y-x) hz
  unfold P
  omega

lemma dropA (x y z : ℤ) :
    P x y z - P (x-1) (y) (z) =
    2*((x+y+2*z) + F (y-x) z - F (y-x+1) (z)) := by
  unfold P
  rw [show y-(x-1) = y-x+1 by omega]
  ring

lemma dropB (x y z : ℤ) :
    P x y z - P (x+1) (y-1) (z) =
    2*((y) + F (y-x) z - F (y-x-2) (z)) := by
  unfold P
  rw [show y-1-(x+1) = y-x-2 by omega]
  ring

lemma dropC (x y z : ℤ) :
    P x y z - P (x) (y+1) (z-1) =
    2*((x+2*z-1) + F (y-x) z - F (y-x+1) (z-1)) := by
  unfold P
  rw [show y+1-(x) = y-x+1 by omega]
  ring

lemma dropD (x y z : ℤ) :
    P x y z - P (x-1) (y-1) (z+1) =
    2*((y) + F (y-x) z - F (y-x) (z+1)) := by
  unfold P
  rw [show y-1-(x-1) = y-x by omega]
  ring

lemma dropY (x y z : ℤ) :
    P x y z - P (x) (y-1) (z) =
    2*((x+2*y+2*z) + F (y-x) z - F (y-x-1) (z)) := by
  unfold P
  rw [show y-1-(x) = y-x-1 by omega]
  ring

lemma dropZ (x y z : ℤ) :
    P x y z - P (x+1) (y) (z-1) =
    2*((x+y+2*z) + F (y-x) z - F (y-x-1) (z-1)) := by
  unfold P
  rw [show y-(x+1) = y-x-1 by omega]
  ring

lemma dropR (x y z : ℤ) :
    P x y z - P (x) (y) (z-1) =
    2*((2*(x+y+2*z)-1) + F (y-x) z - F (y-x) (z-1)) := by
  unfold P
  ring

end Triples
