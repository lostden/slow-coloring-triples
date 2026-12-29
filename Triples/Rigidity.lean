module
public import Triples.OddMoves
public import Triples.Table

/-! Equality forces all threes with exactly two marks in each part. -/
@[expose] public section
namespace Triples

open Finset
variable {ι : Type*} {D : Finset ι} {n r : ι → ℤ} {x z m : ℤ}

lemma rigid_marks (t : Round D n r x 0 z m) (g : x+z ≥ 3) (k : 2 ≤ z)
    (odd : ∀ i ∈ D, n i % 2 = 1 ∧ 3 ≤ n i)
    (cost : ∀ i ∈ D, 0 < r i → P x 0 z ≤ 2*m + After x 0 z (n i) (r i)) :
    x = 0 ∧ m = 2*z ∧ ∀ i ∈ D, n i = 3 ∧ r i = 2 := by
  have s : (D.card:ℤ) = z := by
    have h : ∑ i ∈ D, Z (n i) = ∑ _i ∈ D, (1:ℤ) := by
      refine sum_congr rfl ?_
      intro i hi
      unfold Z
      have := odd i hi
      split <;> omega
    rw [t.Zsum] at h
    simpa using h.symm
  have small : ∀ i ∈ D, r i ≤ 2 := by
    intro i hi
    by_contra neg
    have := cost i hi (by omega)
    have w := t.size
    have l := t.slack hi
    have := odd_big (m := m) (t.toTable.fits hi) g k (odd i hi).1 (by omega)
      (t.hi i hi) (by omega) (by omega)
    omega
  have a := sum_le_sum small
  simp only [t.total,sum_const,nsmul_eq_mul,s] at a
  have hx := t.toTable.nonneg.1
  have d : ∃ i ∈ D, r i = 2 := by
    by_contra! neg
    have b := sum_le_sum (s := D) (show ∀ i ∈ D, r i ≤ 1 by
      intro i hi
      have := small i hi
      have := neg i hi
      omega)
    simp only [t.total,sum_const,nsmul_eq_mul,s] at b
    obtain ⟨i,hi,u⟩ := t.mark
    have e := cost i hi u
    have := small i hi
    have := neg i hi
    rw [show r i = 1 by omega] at e
    have := odd_one hx g k (odd i hi).1 (odd i hi).2
    omega
  obtain ⟨i,hi,d⟩ := d
  have e := cost i hi (by omega)
  rw [d] at e
  have := odd_two (t.toTable.fits hi) k (odd i hi).2
  refine ⟨by omega,by omega,?_⟩
  intro j hj
  have := t.toTable.fits hj
  have w := this.large (by have := (odd j hj).2; omega)
  have f := (odd j hj).2
  have v := single_le_sum (s := D) (f := fun u => 2-r u)
    (fun u hu => sub_nonneg.mpr (small u hu)) hj
  rw [sum_sub_distrib,t.total,sum_const,nsmul_eq_mul,s] at v
  have := small j hj
  omega

end Triples
