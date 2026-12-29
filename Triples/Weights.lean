module
public import Triples.Small
public import Triples.LongPay

/-! Replace each live color class by a contribution to three counters. -/
@[expose] public section
namespace Triples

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

lemma weight_nn (h : 0 ≤ n) : 0 ≤ X n ∧ 0 ≤ Y n ∧ 0 ≤ Z n := by
  unfold X Y Z
  split_ifs <;> omega

lemma weight_mass (h : 0 ≤ n) :
    2*X n + 3*Y n + 4*Z n = n + (if n = 0 then 0 else 1) ∧
    n ≤ 2*X n + 2*Y n + 3*Z n ∧
    (n ≥ 1 → 1 ≤ X n + Y n + Z n) := by
  unfold X Y Z
  split_ifs <;> omega

lemma Fits.nn (h : Fits x y z n) : 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z := by
  obtain ⟨hn,hx,hy,hz⟩ := h
  have := weight_nn hn
  omega

lemma Fits.large (h : Fits x y z n) (lo : 2 ≤ n) :
    n/2-1 ≤ x ∧ 1-n%2 ≤ y ∧ n%2 ≤ z := by
  obtain ⟨_,hx,hy,hz⟩ := h
  simp only [X,Y,Z,ite_eq_right (show ¬n ≤ 1 by omega),
    ite_eq_right (show ¬n = 0 by omega)] at hx hy hz
  exact ⟨hx,hy,hz⟩

@[simp] lemma After_zero (x y z n : ℤ) : After x y z n 0 = P x y z := by
  simp [After]

lemma after1A (x y z : ℤ) (h : n = 1) :
    After x y z n 1 = P (x-1) (y) (z) := by
  unfold After
  congr 1 <;> simp only [X,Y,Z] <;> split_ifs <;> omega

lemma after1B (x y z : ℤ) (h : n = 2) :
    After x y z n 1 = P (x+1) (y-1) (z) := by
  unfold After
  congr 1 <;> simp only [X,Y,Z] <;> split_ifs <;> omega

lemma after1C (x y z : ℤ) (h : 3 ≤ n ∧ n%2 = 1) :
    After x y z n 1 = P (x) (y+1) (z-1) := by
  unfold After
  congr 1 <;> simp only [X,Y,Z] <;> split_ifs <;> omega

lemma after1D (x y z : ℤ) (h : 4 ≤ n ∧ n%2 = 0) :
    After x y z n 1 = P (x-1) (y-1) (z+1) := by
  unfold After
  congr 1 <;> simp only [X,Y,Z] <;> split_ifs <;> omega

lemma after2Y (x y z : ℤ) (h : n = 2) :
    After x y z n 2 = P (x) (y-1) (z) := by
  unfold After
  congr 1 <;> simp only [X,Y,Z] <;> split_ifs <;> omega

lemma after2Z (x y z : ℤ) (h : n = 3) :
    After x y z n 2 = P (x+1) (y) (z-1) := by
  unfold After
  congr 1 <;> simp only [X,Y,Z] <;> split_ifs <;> omega

lemma after2A (x y z : ℤ) (h : 4 ≤ n) :
    After x y z n 2 = P (x-1) (y) (z) := by
  unfold After
  congr 1 <;> simp only [X,Y,Z] <;> split_ifs <;> omega

lemma after3R (x y z : ℤ) (h : n = 3) :
    After x y z n 3 = P (x) (y) (z-1) := by
  unfold After
  congr 1 <;> simp only [X,Y,Z] <;> split_ifs <;> omega

lemma after3Y (x y z : ℤ) (h : n = 4) :
    After x y z n 3 = P (x) (y-1) (z) := by
  unfold After
  congr 1 <;> simp only [X,Y,Z] <;> split_ifs <;> omega

lemma after3W (x y z : ℤ) (h : 5 ≤ n ∧ n%2 = 1) :
    After x y z n 3 = P (x-1) (y+1) (z-1) := by
  unfold After
  congr 1 <;> simp only [X,Y,Z] <;> split_ifs <;> omega

lemma after3V (x y z : ℤ) (h : 6 ≤ n ∧ n%2 = 0) :
    After x y z n 3 = P (x-2) (y-1) (z+1) := by
  unfold After
  congr 1 <;> simp only [X,Y,Z] <;> split_ifs <;> omega

lemma after4M (x y z : ℤ) (h : n = 4) :
    After x y z n 4 = P (x-1) (y-1) (z) := by
  unfold After
  congr 1 <;> simp only [X,Y,Z] <;> split_ifs <;> omega

lemma after4R (x y z : ℤ) (h : n = 5) :
    After x y z n 4 = P (x) (y) (z-1) := by
  unfold After
  congr 1 <;> simp only [X,Y,Z] <;> split_ifs <;> omega

lemma after4L (x y z : ℤ) (h : 6 ≤ n) :
    After x y z n 4 = P (x-2) (y) (z) := by
  unfold After
  congr 1 <;> simp only [X,Y,Z] <;> split_ifs <;> omega

lemma after5O (x y z : ℤ) (h : n = 5) :
    After x y z n 5 = P (x-1) (y) (z-1) := by
  unfold After
  congr 1 <;> simp only [X,Y,Z] <;> split_ifs <;> omega

lemma after5M (x y z : ℤ) (h : n = 6) :
    After x y z n 5 = P (x-1) (y-1) (z) := by
  unfold After
  congr 1 <;> simp only [X,Y,Z] <;> split_ifs <;> omega

lemma after5Q (x y z : ℤ) (h : 7 ≤ n ∧ n%2 = 1) :
    After x y z n 5 = P (x-2) (y+1) (z-1) := by
  unfold After
  congr 1 <;> simp only [X,Y,Z] <;> split_ifs <;> omega

lemma after5N (x y z : ℤ) (h : 8 ≤ n ∧ n%2 = 0) :
    After x y z n 5 = P (x-3) (y-1) (z+1) := by
  unfold After
  congr 1 <;> simp only [X,Y,Z] <;> split_ifs <;> omega

end Triples
