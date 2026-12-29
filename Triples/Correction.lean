module
public import Mathlib.Data.Int.Basic
public import Mathlib.Tactic.Ring

/-! The correction term and its first few boundary values. -/
@[expose] public section
namespace Triples

def F (d z : ℤ) : ℤ :=
  if d ≤ 0 ∨ 3*d+2 ≤ z then 0
  else if 3*d ≤ z then d
  else if 3*d-2 ≤ z then 2*d-1
  else z + F (d-2) z
termination_by d.toNat
decreasing_by omega

variable {d z : ℤ}

lemma F_low (h : d ≤ 0 ∨ 3*d+2 ≤ z) : F d z = 0 := by
  rw [F, ite_eq_left h]

lemma F_top (hz : 0 ≤ z) (h : z ≤ 3*d-3) : F d z = z + F (d-2) z := by
  rw [F, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]

lemma F_edge (_hz : 0 ≤ z) (h : 3*d-2 ≤ z) :
    F d z = if 3*d+2 ≤ z ∨ d ≤ 0 then 0 else if 3*d ≤ z then d else 2*d-1 := by
  rw [F, ite_eq_left h]
  split_ifs <;> omega

lemma F_nn (d : ℤ) (h : 0 ≤ z) : 0 ≤ F d z := by
  by_cases v : 3*d-2 ≤ z
  · rw [F_edge h v]
    split_ifs <;> omega
  · rw [F_top h (by omega)]
    have := F_nn (d-2) h
    omega
termination_by d.toNat
decreasing_by omega

@[simp] lemma F_empty (d : ℤ) : F d 0 = 0 := by
  by_cases h : d ≤ 0
  · exact F_low (.inl h)
  · rw [F_top (by omega) (by omega), F_empty (d-2)]
    omega
termination_by d.toNat
decreasing_by omega

lemma F_gap {d z : ℤ} (hz : 0 ≤ z) (v : 3*d-4 ≤ z) :
    F d z = if 3*d-3 < z then
      (if 3*d+2 ≤ z ∨ d ≤ 0 then 0 else if 3*d ≤ z then d else 2*d-1)
      else z := by
  split
  · exact F_edge hz (by omega)
  · rw [F_top hz (by omega), F_low (d := d-2) (.inr (by omega))]
    omega

end Triples
