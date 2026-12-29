module
public import Triples.Projection

/-! The seven exceptional profiles for an odd rank. -/
@[expose] public section
namespace Triples

variable {x y z a : ℤ}

def Rare (y z : ℤ) : Prop :=
    (y=1 ∧ 1 ≤ z ∧ z ≤ 4) ∨ (y=3 ∧ 0 ≤ z ∧ z ≤ 1) ∨ (y=5 ∧ z=0)

lemma odd_projection (hx : 0 ≤ x) (ha : 0 ≤ a) (hz : 0 ≤ z) :
    P x (2*a+1) z ≤ tr (x+3*a+1+2*z)+4 ∧
    (tr (x+3*a+1+2*z)+2 < P x (2*a+1) z → x=0 ∧ Rare (2*a+1) z) := by
  have h := F_bound (show 0 ≤ a+1 by omega) (d := 2*a+1-x) (by omega) hz
  rw [add_mul,one_mul] at h
  have eq : P x (2*a+1) z - tr (x+3*a+1+2*z) =
      2 + 2*(F (2*a+1-x) z - (a*z+z)) + a*(3-a) - 2*(a*x) - 2*((a-1)*z) := by
    unfold P tr
    ring
  unfold Rare
  by_cases h0 : a=0
  · subst a
    by_cases e : x=0
    · subst x
      have q := F_one hz
      ring_nf at eq q ⊢
      simp only [true_and]
      split_ifs at q <;> omega
    have q := F_low (z := z) (d := 1-x) (.inl (by omega))
    ring_nf at eq q ⊢
    omega
  by_cases h1 : a=1
  · subst a
    by_cases e : x=0
    · subst x
      ring_nf at eq h ⊢
      simp only [true_and]
      by_cases v : z ≤ 1
      · omega
      have q := F_three (z := z) (by omega)
      ring_nf at q
      omega
    ring_nf at eq h ⊢
    omega
  by_cases h2 : a=2
  · subst a
    ring_nf at eq h ⊢
    simp only [true_and]
    omega
  have := Int.mul_nonneg ha hx
  have := Int.mul_nonneg (show 0 ≤ a-1 by omega) hz
  have := Int.mul_nonpos_of_nonneg_of_nonpos ha (show 3-a ≤ 0 by omega)
  omega

lemma rare_value (r : Rare y z) :
    P 0 y z = tr ((3*y+4*z)/2) + 4 := by
  unfold Rare at r
  rcases r with ⟨rfl,a,b⟩|⟨rfl,a,b⟩|⟨rfl,rfl⟩
  · have e : z=1 ∨ z=2 ∨ z=3 ∨ z=4 := by omega
    rcases e with rfl|rfl|rfl|rfl <;> decide +kernel
  · have e : z=0 ∨ z=1 := by omega
    rcases e with rfl|rfl <;> decide +kernel
  · decide +kernel

end Triples
