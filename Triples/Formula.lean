module
public import Triples.Projection

/-! A constant number of arithmetic operations, regardless of the number of color classes. -/
@[expose] public section
namespace Triples

lemma unroll (b r e : ℤ) (k : ℕ) (hb : 0 ≤ b) (hr : 0 ≤ r) (u : r ≤ 2)
    (he : e=0 ∨ e=1) :
    F (b+2*k+e) (3*b+r) =
      k*(3*b+r) + (if e=0 then (if r=2 then 0 else b)
                   else (if r=0 then 3*b else 2*b+1)) := by
  induction k with
  | zero =>
    simp only [Nat.cast_zero,mul_zero,zero_mul,add_zero,zero_add]
    by_cases h : e=1 ∧ r=0
    · rw [F_top (by omega) (by omega),F_low (d := b+e-2) (.inr (by omega))]
      split_ifs <;> omega
    rw [F_edge (by omega) (by omega)]
    split_ifs <;> omega
  | succ k ih =>
    rw [F_top (by omega) (by omega),show b+2*((k+1:ℕ):ℤ)+e-2 = b+2*k+e by omega,ih]
    rw [Nat.cast_succ]
    ring

theorem closed_form (d z : ℤ) (hz : 0 ≤ z) :
    let b := z/3
    let r := z%3
    let k := (d-b)/2
    F d z = if d<b then 0 else k*z +
      if (d-b)%2=0 then (if r=2 then 0 else b)
      else (if r=0 then 3*b else 2*b+1) := by
  dsimp only
  split
  · exact F_low (.inr (by omega))
  · have h := unroll (z/3) (z%3) ((d-z/3)%2) ((d-z/3)/2).toNat
      (by omega) (by omega) (by omega) (by omega)
    rw [show (((d-z/3)/2).toNat:ℤ)=(d-z/3)/2 by omega,
      show z/3+2*((d-z/3)/2)+(d-z/3)%2=d by omega,show 3*(z/3)+z%3=z by omega] at h
    exact h

end Triples
