module
public import Triples.Square

/-! The odd-class rigidity obstruction in a graph without an induced four-cycle. -/
@[expose] public section
namespace Triples

open Finset
variable {V ι : Type*} [DecidableEq V] [DecidableEq ι] {G : Graph V}
  {S I M : Finset V} {D : Finset ι} {c : V → ι} {i j : ι} {t : ℕ}
  {x y z : ℤ}

lemma free_bound (h : Free G S) (w : Win G S t) : t ≤ S.card := by
  induction w with
  | zero => omega
  | @play S M t m e _ ih =>
    have v := ih M (by rfl) e (fun _ a _ b => h (m a) (m b))
      (fun _ a _ b => h (sdiff_subset a) (sdiff_subset b))
    have := card_sdiff_add_card_eq_card m
    omega

omit [DecidableEq V] in
lemma one_color (p : Colors G S c D) (d : D.card ≤ 1) : Free G S := by
  intro u a v b
  have h : c v = c u := card_le_one.mp d _ (p.1 _ b) _ (p.1 _ a)
  exact p.2 (c u) (p.1 _ a) (mem_filter.mpr ⟨a,rfl⟩) (mem_filter.mpr ⟨b,h⟩)

lemma odd_strict (p : Colors G S c D) (q : Table D (size c S) x 0 z)
    (ne : ∀ i ∈ D, 2 ≤ size c S i) (ns : NoSquare G S) (g : x+z ≥ 3)
    (w : Win G S t) : 2*(t:ℤ) < P x 0 z := by
  have d : (D.card:ℤ)=z := by simpa using class_eq q ne
  have n : (S.card:ℤ)=2*x+3*z := by
    have := (q.mass (fun i h => (show (1:ℤ) ≤ 2 by omega).trans (ne i h)) p.total d).1
    omega
  have ax := q.nonneg.1
  have az := q.nonneg.2.2
  have eq : P x 0 z = tr (x+2*z) := by
    unfold P tr
    rw [F_low (d := 0-x) (.inl (by omega))]
    ring
  by_cases l : z ≤ 1
  · have := free_bound (one_color p (by omega)) w
    have e : tr (x+2*z) = (x+2*z)*(x+2*z-3)+4*(x+2*z) := by unfold tr; ring
    have := Int.mul_nonneg (show 0 ≤ x+2*z by omega) (show 0 ≤ x+2*z-3 by omega)
    by_cases k : z=0
    · have j := p.total
      have v : D = ∅ := card_eq_zero.mp (by omega)
      rw [v,sum_empty] at j
      omega
    omega
  have odd : ∀ i ∈ D, size c S i % 2 = 1 ∧ 3 ≤ size c S i := by
    intro i hi
    have := (q.fits hi).large (ne i hi)
    have := ne i hi
    omega
  by_contra! v
  cases w with
  | zero =>
    have := Int.mul_pos (show 0 < x+2*z by omega) (show 0 < x+2*z+1 by omega)
    unfold tr at eq
    omega
  | @play _ M _ m e nxt =>
    obtain ⟨hx,a,b⟩ := rigid_marks (p.round q m e) g (by omega) odd
      (marked_inequality p q m v nxt)
    subst x
    have r := pair_reply p q m ns (by omega) b nxt
    have := odd_split (z := z) (by omega)
    omega

end Triples
