module
public import Triples.Potential

/-! Changes when a larger class loses three to five vertices. -/
@[expose] public section
namespace Triples

lemma dropV (x y z : ℤ) :
    P x y z - P (x-2) (y-1) (z+1) =
    2*((x+2*y+2*z) + F (y-x) z - F (y-x+1) (z+1)) := by
  unfold P
  rw [show y-1-(x-2) = y-x+1 by omega]
  ring

lemma dropW (x y z : ℤ) :
    P x y z - P (x-1) (y+1) (z-1) =
    2*((2*(x+y+2*z)-2-y) + F (y-x) z - F (y-x+2) (z-1)) := by
  unfold P
  rw [show y+1-(x-1) = y-x+2 by omega]
  ring

lemma dropL (x y z : ℤ) :
    P x y z - P (x-2) (y) (z) =
    2*((2*(x+y+2*z)-1) + F (y-x) z - F (y-x+2) (z)) := by
  unfold P
  rw [show y-(x-2) = y-x+2 by omega]
  ring

lemma dropM (x y z : ℤ) :
    P x y z - P (x-1) (y-1) (z) =
    2*((2*(x+y+2*z)-1+y) + F (y-x) z - F (y-x) (z)) := by
  unfold P
  rw [show y-1-(x-1) = y-x by omega]
  ring

lemma dropN (x y z : ℤ) :
    P x y z - P (x-3) (y-1) (z+1) =
    2*((2*(x+y+2*z)-1+y) + F (y-x) z - F (y-x+2) (z+1)) := by
  unfold P
  rw [show y-1-(x-3) = y-x+2 by omega]
  ring

lemma dropO (x y z : ℤ) :
    P x y z - P (x-1) (y) (z-1) =
    2*((3*(x+y+2*z)-3) + F (y-x) z - F (y-x+1) (z-1)) := by
  unfold P
  rw [show y-(x-1) = y-x+1 by omega]
  ring

lemma dropQ (x y z : ℤ) :
    P x y z - P (x-2) (y+1) (z-1) =
    2*((3*(x+y+2*z)-4-y) + F (y-x) z - F (y-x+3) (z-1)) := by
  unfold P
  rw [show y+1-(x-2) = y-x+3 by omega]
  ring

end Triples
