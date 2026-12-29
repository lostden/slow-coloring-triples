module
public import Triples.Strict
public import Triples.Cone

/-! The estimate with no singleton colors. -/
@[expose] public section
namespace Triples

open Finset
variable {V ι : Type*} [DecidableEq V] [DecidableEq ι] {G : Graph V}
  {S I M : Finset V} {D : Finset ι} {c : V → ι} {i j : ι} {t : ℕ}
  {x y z : ℤ}

lemma paid_doubletons {a : ℤ} (hx : 0 ≤ x) (hz : 0 ≤ z)
    (ha : 1 ≤ a) (g : 3 ≤ x+a+z) :
    P x (2*a) z + 2*a ≤ tr (x+3*a+2*z) := by
  have b := F_bound (show 0 ≤ a by omega) (d := 2*a-x) (by omega) hz
  have eq : P x (2*a) z + 2*a - tr (x+3*a+2*z) =
      2*(F (2*a-x) z - a*z) - a*(2*(x+z)+a-3) := by unfold P tr; ring
  have := Int.mul_nonneg (show 0 ≤ a by omega) (show 0 ≤ 2*(x+z)+a-3 by omega)
  omega

lemma even_tr (q : ℤ) : tr q % 2 = 0 := by
  obtain ⟨r,e⟩ := tr_even q
  omega

lemma base_limit {a : ℤ} (h : 3 ≤ a)
    (p : Colors G S c D) (ne : ∀ i ∈ D, 2 ≤ size c S i)
    (ns : NoSquare G S) (n : (S.card:ℤ) = D.card+2*a) :
    Limit G S (tr ((D.card:ℤ)+a) - 2*max 1 ((D.card:ℤ)-a)) := by
  obtain ⟨x,y,z,q⟩ := make_table c S D
  have d := class_eq q ne
  have u := (q.mass (fun i h => (show (1:ℤ) ≤ 2 by omega).trans (ne i h)) p.total rfl).1
  obtain ⟨hx,hy,hz⟩ := q.nonneg
  intro t w
  by_cases k : y=0
  · subst y
    have b := odd_strict p q ne ns (by omega) w
    have eq : P x 0 z = tr ((D.card:ℤ)+a) := by
      rw [show (D.card:ℤ)+a=x+2*z by omega]
      unfold P tr
      rw [F_low (d := 0-x) (.inl (by omega))]
      ring
    have := even_tr ((D.card:ℤ)+a)
    omega
  have e : y=2*(y/2) := by omega
  have b := paid_doubletons hx hz (show 1 ≤ y/2 by omega) (by omega)
  rw [← e,show x+3*(y/2)+2*z = (D.card:ℤ)+a by omega] at b
  have := coloring_bound p q w
  omega

end Triples
