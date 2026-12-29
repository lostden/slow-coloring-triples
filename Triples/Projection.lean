module
public import Triples.Potential
public import Mathlib.Tactic.Linarith

/-! The cutoff and the first projection to the order and color count. -/
@[expose] public section
namespace Triples

variable {x y z d a : ℤ}

lemma F_bound {a d : ℤ} (ha : 0 ≤ a) (hd : d ≤ 2*a) (hz : 0 ≤ z) :
    F d z ≤ a*z := by
  by_cases h : a = 0
  · rw [F_low (d := d) (.inl (by omega)),h,zero_mul]
  · have w := F_bound (a := a-1) (d := d-2) (by omega) (by omega) hz
    rw [sub_mul,one_mul] at w
    have := F_pair d hz
    omega
termination_by a.toNat
decreasing_by omega

lemma F_positive {z : ℤ} (h : 1 ≤ z) (k : z ≤ 3*d+1) (l : 1 ≤ d) :
    0 < F d z := by
  by_cases r : z ≤ 3*d-3
  · rw [F_top (by omega) r]
    have := F_nn (d-2) (show 0 ≤ z by omega)
    omega
  · rw [F_edge (by omega) (by omega)]
    split_ifs <;> omega

theorem correction_zero (d : ℤ) (hz : 0 ≤ z) :
    F d z = 0 ↔ z = 0 ∨ d ≤ 0 ∨ 3*d+2 ≤ z := by
  constructor
  · intro h
    by_contra neg
    have := F_positive (z := z) (d := d) (by omega) (by omega) (by omega)
    omega
  · rintro (eq|e)
    · rw [eq,F_empty]
    · exact F_low e

lemma F_one (hz : 0 ≤ z) : F 1 z = if 1 ≤ z ∧ z ≤ 4 then 1 else 0 := by
  by_cases h : z=0
  · simp [h]
  rw [F_edge hz (by omega)]
  split_ifs <;> omega

lemma F_three (hz : 2 ≤ z) : F 3 z < 2*z := by
  by_cases h : z ≤ 6
  · rw [F_top (by omega) h, show (3:ℤ)-2=1 by omega,F_one (by omega)]
    split_ifs <;> omega
  rw [F_edge (by omega) (by omega)]
  split_ifs <;> omega

def tr (q : ℤ) := q*(q+1)

lemma tr_even (q : ℤ) : ∃ u : ℤ, tr q = 2*u := by
  by_cases h : q % 2 = 0
  · refine ⟨(q/2)*(q+1),?_⟩
    unfold tr
    rw [← mul_assoc,show 2*(q/2)=q by omega]
  · refine ⟨q*((q+1)/2),?_⟩
    unfold tr
    rw [mul_left_comm,show 2*((q+1)/2)=q+1 by omega]

lemma even_projection (hx : 0 ≤ x) (ha : 0 ≤ a) (hz : 0 ≤ z) :
    P x (2*a) z ≤ tr (x+3*a+2*z) ∧
    (P x (2*a) z = tr (x+3*a+2*z) → a=0 ∨ (a=1 ∧ x=0 ∧ z=0)) := by
  have h := F_bound ha (d := 2*a-x) (by omega) hz
  have eq : P x (2*a) z - tr (x+3*a+2*z) =
      2*(F (2*a-x) z - a*z) - a*(a-1) - 2*a*x - 2*(a*z) := by
    unfold P tr
    ring
  by_cases e : a=0
  · subst a
    simp only [zero_mul] at h eq
    omega
  have := Int.mul_nonneg ha (show 0 ≤ a-1 by omega)
  have := Int.mul_nonneg ha hz
  have := Int.mul_nonneg (show 0 ≤ 2*a by omega) hx
  refine ⟨by omega,?_⟩
  intro he
  have h1 : a=1 := by
    by_contra hn
    have := Int.mul_pos (show 0 < a by omega) (show 0 < a-1 by omega)
    omega
  subst a
  simp only [one_mul,mul_one] at eq h
  have h2 : P x (2:ℤ) z = tr (x+3+2*z) := by simpa using he
  ring_nf at eq h2 h
  omega

end Triples
