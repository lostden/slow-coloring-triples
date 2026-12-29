module
public import Triples.Screen
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Ring.Int

/-! A profile of a position and a profile of a single round. -/
@[expose] public section
namespace Triples

open Finset
variable {ι : Type*} {D : Finset ι} {n r : ι → ℤ} {x y z m : ℤ}

structure Table (D : Finset ι) (n : ι → ℤ) (x y z : ℤ) : Prop where
  nn : ∀ i ∈ D, 0 ≤ n i
  Xsum : ∑ i ∈ D, X (n i) = x
  Ysum : ∑ i ∈ D, Y (n i) = y
  Zsum : ∑ i ∈ D, Z (n i) = z

lemma Table.fits (t : Table D n x y z) {i : ι} (hi : i ∈ D) :
    Fits x y z (n i) := by
  refine ⟨t.nn i hi,?_,?_,?_⟩
  · rw [← t.Xsum]
    exact single_le_sum (f := fun j => X (n j)) (fun j h => (weight_nn (t.nn j h)).1) hi
  · rw [← t.Ysum]
    exact single_le_sum (f := fun j => Y (n j)) (fun j h => (weight_nn (t.nn j h)).2.1) hi
  · rw [← t.Zsum]
    exact single_le_sum (f := fun j => Z (n j)) (fun j h => (weight_nn (t.nn j h)).2.2) hi

lemma Table.nonneg (t : Table D n x y z) : 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z := by
  rw [← t.Xsum,← t.Ysum,← t.Zsum]
  exact ⟨sum_nonneg (fun i h => (weight_nn (t.nn i h)).1),
    sum_nonneg (fun i h => (weight_nn (t.nn i h)).2.1),
    sum_nonneg (fun i h => (weight_nn (t.nn i h)).2.2)⟩

structure Round (D : Finset ι) (n r : ι → ℤ) (x y z m : ℤ) extends Table D n x y z where
  pos : 0 < m
  lo : ∀ i ∈ D, 0 ≤ r i
  hi : ∀ i ∈ D, r i ≤ n i
  total : ∑ i ∈ D, r i = m

lemma Round.bound (t : Round D n r x y z m) (a b c : ℤ)
    (g : ∀ i ∈ D, r i ≤ a*X (n i) + b*Y (n i) + c*Z (n i)) :
    m ≤ a*x + b*y + c*z := by
  have u := sum_le_sum g
  simp only [sum_add_distrib,← mul_sum,t.total,t.Xsum,t.Ysum,t.Zsum] at u
  exact u

lemma Round.size (t : Round D n r x y z m) : m ≤ 2*x+2*y+3*z :=
  t.bound 2 2 3 (fun i h => (t.hi i h).trans (weight_mass (t.nn i h)).2.1)

lemma Round.slack (t : Round D n r x y z m) {i : ι} (h : i ∈ D) :
    m + n i - r i ≤ 2*x+2*y+3*z := by
  have a := single_le_sum (s := D) (f := fun j => n j - r j)
    (fun j u => sub_nonneg.mpr (t.hi j u)) h
  rw [sum_sub_distrib,t.total] at a
  have b := sum_le_sum (s := D) (fun j u => (weight_mass (t.nn j u)).2.1)
  simp only [sum_add_distrib,← mul_sum,t.Xsum,t.Ysum,t.Zsum] at b
  omega

lemma Round.mark (t : Round D n r x y z m) : ∃ i ∈ D, 0 < r i := by
  by_contra! e
  have a := sum_nonpos e
  rw [t.total] at a
  exact (not_lt.mpr a) t.pos

end Triples
