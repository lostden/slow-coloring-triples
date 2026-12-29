module
public import Triples.Table

/-! Matching lower strategy for parts of size at most three. -/
@[expose] public section
namespace Triples

open Finset
variable {ι : Type*} {D : Finset ι} {n : ι → ℤ} {x y z m k r : ℤ}

/-- Lister marks one in each double or triple when the correction is
positive. Otherwise take up to two in every part. -/
def takeN (x y z k : ℤ) : ℤ :=
  if 0 < F (y-x) z then Y k + Z k else X k + 2*Y k + 2*Z k

def fee (x y z : ℤ) : ℤ :=
  if 0 < F (y-x) z then y+z else x+2*y+2*z

lemma takeN_range (x y z : ℤ) (hk : 0 ≤ k) (hu : k ≤ 3) :
    0 ≤ takeN x y z k ∧ takeN x y z k ≤ k := by
  unfold takeN X Y Z
  split_ifs <;> omega

lemma Table.fee_total (t : Table D n x y z) :
    ∑ i ∈ D, takeN x y z (n i) = fee x y z := by
  unfold takeN fee
  split
  · simp only [sum_add_distrib,t.Ysum,t.Zsum]
  · simp only [sum_add_distrib,← mul_sum,t.Xsum,t.Ysum,t.Zsum]

lemma Table.fee_pos (t : Table D n x y z) {i : ι} (hi : i ∈ D) (u : 0 < n i) :
    0 < fee x y z := by
  have a := t.fits hi
  have b := t.nonneg
  have w := (weight_mass (t.nn i hi)).2.2 u
  obtain ⟨_,hx,hy,hz⟩ := a
  unfold fee
  split
  · rename_i h
    have := F_attack b.2.2 h
    omega
  omega

lemma lister_move (t : Fits x y z k) (hu : k ≤ 3)
    (lo : 0 < r) (hi : r ≤ takeN x y z k) :
    P x y z ≤ 2 * fee x y z + After x y z k r := by
  have a := t.nn
  have w := t.hn
  have b := (takeN_range x y z w hu).2
  have c := t.mono lo.le hi b
  apply le_trans _ (add_le_add_right c _)
  unfold takeN fee at *
  by_cases q : 0 < F (y-x) z
  · have h := F_attack a.2.2 q
    have := F_pair (y-x) a.2.2
    simp only [ite_eq_left q] at hi ⊢
    have v : k = 2 ∨ k = 3 := by
      unfold Y Z at hi
      split_ifs at hi <;> omega
    rcases v with eq|eq <;> subst k
    · rw [show Y 2+Z 2=1 by decide,after1B x y z rfl]
      have := dropB x y z
      omega
    · rw [show Y 3+Z 3=1 by decide,after1C x y z (n := 3) (by decide)]
      have := dropC x y z
      omega
  · have := F_nn (y-x) a.2.2
    simp only [ite_eq_right q] at hi ⊢
    have v : k = 1 ∨ k = 2 ∨ k = 3 := by
      unfold X Y Z at hi
      split_ifs at hi <;> omega
    rcases v with eq|eq|eq <;> subst k
    · rw [show X 1+2*Y 1+2*Z 1=1 by decide,after1A x y z rfl]
      have := F_nn (y-x+1) a.2.2
      have := dropA x y z
      omega
    · rw [show X 2+2*Y 2+2*Z 2=2 by decide,after2Y x y z rfl]
      have := F_nn (y-x-1) a.2.2
      have := dropY x y z
      omega
    · rw [show X 3+2*Y 3+2*Z 3=2 by decide,after2Z x y z rfl]
      have := t.large (by omega)
      have := F_nn (y-x-1) (show 0 ≤ z-1 by omega)
      have := dropZ x y z
      omega

end Triples
