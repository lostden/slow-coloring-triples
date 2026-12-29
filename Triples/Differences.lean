module
public import Triples.Correction

/-! Four inequalities for neighboring correction terms. -/
@[expose] public section
namespace Triples

variable {d z : ℤ}

lemma F_step (d : ℤ) (hz : 0 ≤ z) :
    F d z ≤ F (d+1) z ∧ F (d+1) z ≤ F d z + z := by
  by_cases h : z ≤ 3*d-3
  · rw [F_top hz h, F_top (d := d+1) hz (by omega),
        show d+1-2 = d-2+1 by omega]
    have := F_step (d-2) hz
    omega
  rw [F_edge hz (by omega)]
  by_cases k : z ≤ 3*d
  · rw [F_top (d := d+1) hz (by omega), F_edge hz (by omega)]
    split_ifs <;> omega
  · rw [F_edge hz (by omega)]
    split_ifs <;> omega
termination_by d.toNat
decreasing_by omega

lemma F_order (h : 0 ≤ z) (d : ℤ) : F (d-1) z ≤ F d z := by
  simpa using (F_step (d-1) h).1

lemma F_pair (d : ℤ) (hz : 0 ≤ z) : F d z ≤ z + F (d-2) z := by
  by_cases h : z ≤ 3*d-3
  · exact (F_top hz h).le
  rw [F_edge hz (by omega)]
  have := F_nn (d-2) hz
  split_ifs <;> omega

lemma F_diagonal (d : ℤ) (hz : 1 ≤ z) : F (d-1) (z-1) ≤ F d z := by
  by_cases h : z ≤ 3*d-5
  · rw [F_top (d := d) (by omega) (by omega),
        F_top (d := d-1) (by omega) (by omega),
        show d-1-2 = d-2-1 by omega]
    have := F_diagonal (d-2) hz
    omega
  rw [F_gap (d := d) (by omega) (by omega), F_edge (d := d-1) (by omega) (by omega)]
  split_ifs <;> omega
termination_by d.toNat
decreasing_by omega

lemma F_cross (d : ℤ) (hz : 1 ≤ z) : F (d+1) (z-1) ≤ F d z + z-1 := by
  by_cases h : z ≤ 3*d+1
  · rw [F_top (d := d+1) (by omega) (by omega),show d+1-2=d-1 by omega]
    have := F_diagonal d hz
    omega
  rw [F_edge (d := d+1) (by omega) (by omega)]
  have := F_nn d (show 0 ≤ z by omega)
  split_ifs <;> omega

end Triples
