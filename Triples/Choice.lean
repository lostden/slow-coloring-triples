module
public import Triples.Differences

/-! Which of two one-mark replies pays, and how Lister forces a positive correction. -/
@[expose] public section
namespace Triples

variable {d z : ℤ}

lemma F_diag_up (d : ℤ) (hz : 1 ≤ z) :
    F d z ≤ max d 0 + F (d-1) (z-1) := by
  by_cases h : z ≤ 3*d-5
  · rw [F_top (d := d) (by omega) (by omega),
        F_top (d := d-1) (by omega) (by omega),
        show d-1-2 = d-2-1 by omega]
    have := F_diag_up (d-2) hz
    omega
  rw [F_gap (d := d) (by omega) (by omega), F_edge (d := d-1) (by omega) (by omega)]
  split_ifs <;> omega
termination_by d.toNat
decreasing_by omega

lemma F_up (d : ℤ) (hz : 0 ≤ z) : F d (z+1) ≤ F d z + max d 0 := by
  have := F_diag_up d (show 1 ≤ z+1 by omega)
  rw [show z+1-1=z by omega] at this
  have := F_order hz d
  omega

lemma F_down (d : ℤ) (hz : 1 ≤ z) : F d (z-1) ≤ F d z + z-1 := by
  have := (F_step d (show 0 ≤ z-1 by omega)).1
  have := F_cross d hz
  omega

lemma F_reply (d : ℤ) (hz : 1 ≤ z) :
    z + F (d-2) z ≤ F d z ∨ d+1-z + F (d+1) (z-1) ≤ F d z := by
  by_cases h : z ≤ 3*d-3
  · exact .inl (F_top (by omega) h).ge
  right
  rw [F_edge (d := d) (by omega) (by omega)]
  by_cases v : z ≤ 3*d+1
  · rw [F_top (d := d+1) (by omega) (by omega),
        F_edge (d := d+1-2) (by omega) (by omega)]
    split_ifs <;> omega
  · rw [F_edge (d := d+1) (by omega) (by omega)]
    split_ifs <;> omega

lemma F_attack (hz : 0 ≤ z) (h : 0 < F d z) :
    1 ≤ d ∧ 1 ≤ z ∧ F d z ≤ d+1-z + F (d+1) (z-1) := by
  have v : ¬(d ≤ 0 ∨ 3*d+2 ≤ z) := fun u => by rw [F_low u] at h; omega
  have w : z ≠ 0 := fun u => by rw [u,F_empty] at h; omega
  rw [F_top (d := d+1) (by omega) (by omega), show d+1-2=d-1 by omega]
  have := F_diag_up d (show 1 ≤ z by omega)
  omega

end Triples
