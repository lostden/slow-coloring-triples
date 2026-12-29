module
public import Triples.Exceptions
public import Triples.Table

/-! The sharp bound as a function of order and number of nonempty colors. -/
@[expose] public section
namespace Triples

open Finset
variable {ι : Type*} {D : Finset ι} {n : ι → ℤ} {x y z N H : ℤ}

def Special (N H : ℤ) : Prop :=
  (N=5 ∧ H=2) ∨ (N=8 ∧ H=3) ∨ (N=11 ∧ H=4) ∨ (N=14 ∧ H=5) ∨
  (N=6 ∧ H=3) ∨ (N=9 ∧ H=4) ∨ (N=10 ∧ H=5)

instance (N H : ℤ) : Decidable (Special N H) := by unfold Special; infer_instance

/-- Twice the sharp bound. -/
def cap (N H : ℤ) : ℤ :=
  tr ((N+H)/2) + if (N+H)%2=0 then 0 else if Special N H then 4 else 2

lemma special_iff : Special N H ↔ ∃ y z, Rare y z ∧ N = 2*y+3*z ∧ H = y+z := by
  unfold Special Rare
  constructor
  · rintro (a|a|a|a|a|a|a)
    · exact ⟨1,1,by omega⟩
    · exact ⟨1,2,by omega⟩
    · exact ⟨1,3,by omega⟩
    · exact ⟨1,4,by omega⟩
    · exact ⟨3,0,by omega⟩
    · exact ⟨3,1,by omega⟩
    · exact ⟨5,0,by omega⟩
  · rintro ⟨y,z,r,u,v⟩
    omega

lemma Table.mass (q : Table D n x y z) (ne : ∀ i ∈ D, 1 ≤ n i)
    (s : ∑ i ∈ D, n i = N) (d : (D.card : ℤ) = H) :
    2*x+3*y+4*z = N+H ∧ y+z ≤ H ∧ H ≤ x+y+z := by
  have g : ∀ i ∈ D, 2*X (n i)+3*Y (n i)+4*Z (n i) = n i+1 := by
    intro i h
    have e := (weight_mass (q.nn i h)).1
    rw [ite_eq_right (show n i ≠ 0 by have := ne i h; omega)] at e
    exact e
  have l := sum_congr (s₁ := D) rfl g
  have u := sum_le_sum (s := D) (fun i h => (weight_mass (q.nn i h)).2.2 (ne i h))
  have v := sum_le_sum (s := D) (show ∀ i ∈ D, Y (n i)+Z (n i) ≤ (1:ℤ) by
    intro i h
    have := ne i h
    unfold Y Z
    split_ifs <;> omega)
  simp only [sum_add_distrib,← mul_sum,q.Xsum,q.Ysum,q.Zsum,s,sum_const,
    nsmul_eq_mul,mul_one,d] at l u v
  omega

lemma profile_cap (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (tot : 2*x+3*y+4*z = N+H) (lo : y+z ≤ H) (hi : H ≤ x+y+z) :
    P x y z ≤ cap N H := by
  unfold cap
  split
  · have e : y = 2*(y/2) := by omega
    have a := (even_projection hx (show 0 ≤ y/2 by omega) hz).1
    rw [← e,show x+3*(y/2)+2*z = (N+H)/2 by omega] at a
    omega
  · have e : y = 2*(y/2)+1 := by omega
    have a := odd_projection hx (show 0 ≤ y/2 by omega) hz
    rw [← e,show x+3*(y/2)+1+2*z = (N+H)/2 by omega] at a
    split
    · exact a.1
    · rename_i no
      by_contra! bad
      obtain ⟨r,l⟩ := a.2 bad
      exact no (special_iff.mpr ⟨y,z,l,by omega,by omega⟩)

end Triples
