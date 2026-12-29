module
public import Triples.Table

/-! Selecting the class for Painter. The last case couples one double and one odd class. -/
@[expose] public section
namespace Triples

open Finset
variable {ι : Type*} {D : Finset ι} {n r : ι → ℤ} {x y z m : ℤ}

lemma Round.screen (t : Round D n r x y z m)
    (bad : ∀ i ∈ D, Bad x y z m (n i) (r i)) :
    ∀ i ∈ D, 0 < r i → 2 ≤ n i ∧ r i = 1 := by
  have c := fun i h => (bad i h).coarse t.size (t.slack h)
  have w := t.bound 1 2 2 (by
    intro i h
    simpa using (bad i h).amount1 (c i h))
  simp only [one_mul] at w
  have e := fun i h => (bad i h).refine1 w
  have v := t.bound 1 1 2 (by
    intro i h
    simpa using (bad i h).amount2 (c i h) (e i h))
  simp only [one_mul] at v
  have f := fun i h => (bad i h).refine2 v
  have w' := t.bound 1 1 1 (by
    intro i h
    simpa using (bad i h).amount3 (c i h) (e i h) (f i h))
  simp only [one_mul] at w'
  exact fun i h => (bad i h).ones (e i h) (f i h) w'

lemma Round.finish (t : Round D n r x y z m)
    (bad : ∀ i ∈ D, Bad x y z m (n i) (r i))
    (one : ∀ i ∈ D, 0 < r i → 2 ≤ n i ∧ r i = 1) : False := by
  have hz := t.toTable.nonneg.2.2
  have w : m ≤ y+z := by
    have a := t.bound 0 1 1 (by
      intro i h
      have := one i h
      have := t.nn i h
      unfold X Y Z
      split_ifs <;> omega)
    omega
  have nodouble : ∀ i ∈ D, 0 < r i → n i ≠ 2 := by
    intro j hj u e
    have g := (bad j hj).gap u
    rw [(one j hj u).2,after1B x y z e] at g
    have := leftB x y hz
    have k : y < m := by omega
    rcases eitherBC x y (show 1 ≤ z by omega) with a|a
    · omega
    have a' := t.bound 0 1 0 (by
      intro i h
      by_cases p : 0 < r i
      · have f := one i h p
        by_cases v : n i % 2 = 1
        · have g' := (bad i h).gap p
          rw [f.2,after1C x y z (n := n i) (by omega)] at g'
          omega
        simp only [zero_mul,one_mul,zero_add,add_zero,Y]
        split <;> omega
      · have := weight_nn (t.nn i h)
        omega)
    omega
  have w' : m ≤ x+z := by
    have k := t.bound 1 0 1 (by
      intro i h
      have := nodouble i h
      have := one i h
      have := t.nn i h
      simp only [zero_mul,one_mul,add_zero,X,Z]
      split_ifs <;> omega)
    omega
  have noodd : ∀ i ∈ D, 0 < r i → n i % 2 = 0 := by
    intro i h p
    have f := one i h p
    have := (bad i h).toFits.large f.1
    by_contra neg
    have g := (bad i h).gap p
    rw [f.2,after1C x y z (n := n i) (by omega)] at g
    have := leftC x y (z := z) (by omega)
    omega
  have vx := t.bound 1 0 0 (by
    intro i h
    have := noodd i h
    have := nodouble i h
    have := one i h
    have := t.nn i h
    simp only [zero_mul,one_mul,add_zero,X]
    split <;> omega)
  have vy := t.bound 0 1 0 (by
    intro i h
    have := noodd i h
    have := one i h
    have := t.nn i h
    simp only [zero_mul,one_mul,zero_add,add_zero,Y]
    split <;> omega)
  obtain ⟨i,hi,u⟩ := t.mark
  have f := one i hi u
  have := nodouble i hi u
  have := noodd i hi u
  have g := (bad i hi).gap u
  rw [f.2,after1D x y z (n := n i) (by omega)] at g
  have := leftD x y hz
  omega

theorem painter_move (t : Round D n r x y z m) :
    ∃ i ∈ D, 0 < r i ∧ 2*m + After x y z (n i) (r i) ≤ P x y z := by
  by_contra! e
  have u := fun i h => Bad.mk (t.toTable.fits h) (t.lo i h) (t.hi i h) (e i h)
  exact t.finish u (t.screen u)

end Triples
