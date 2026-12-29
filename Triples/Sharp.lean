module
public import Triples.Realization

/-! An attained maximum and a graph version of the compression inequality. -/
@[expose] public section
namespace Triples

open Finset

lemma vertices_card (x y z : ℕ) :
    (vertices x y z).card = x+2*y+3*z := by
  have e := (vertices_colors x y z).total
  have k := vertices_sum x y z (fun v => v)
  simp only [mul_one] at k
  omega

theorem sharp (N H : ℕ) (lo : H ≤ N) (hi : N ≤ 3*H) :
    ∃ S : Finset (ℕ × ℕ), ∃ D : Finset ℕ, S.card = N ∧ D.card = H ∧
      Colors apart S Prod.fst D ∧ Complete apart S Prod.fst ∧
      (∀ i ∈ D, 1 ≤ size Prod.fst S i ∧ size Prod.fst S i ≤ 3) ∧
      ∃ t, Score apart S t ∧ 2*(t:ℤ) = cap N H := by
  obtain ⟨x,y,z,h,n,b⟩ := attain_profile (H := H) (N := N) (by omega) (by omega) (by omega)
  have a : (vertices x y z).card = N := by rw [vertices_card]; omega
  have d : (range (x+y+z)).card = H := by rw [card_range]; omega
  have p := vertices_colors x y z
  have c : Complete apart (vertices x y z) Prod.fst := fun _ _ _ _ v => v
  have g : ∀ i ∈ range (x+y+z), 1 ≤ size Prod.fst (vertices x y z) i ∧
      size Prod.fst (vertices x y z) i ≤ 3 := by
    intro i e
    rw [vertices_size _ _ _ _ e]
    unfold how
    split_ifs <;> omega
  obtain ⟨t,r,w⟩ := exact_score p (vertices_table x y z) c (fun i e => (g i e).2)
  have u := order_bound p (fun i e => (g i e).1) r.1
  rw [a,d] at u
  exact ⟨_,_,a,d,p,c,g,t,r,by omega⟩

variable {V ι : Type*} [DecidableEq V] [DecidableEq ι] {G : Graph V}
  {S : Finset V} {D : Finset ι} {c : V → ι} {t : ℕ}

theorem compression (p : Colors G S c D)
    {x y z : ℕ} (q : Table D (size c S) x y z) (w : Win G S t) :
    Win apart (vertices x y z) t := by
  apply multipartite_lower (vertices_colors x y z) (vertices_table x y z)
    (fun _ _ _ _ u => u) _ (coloring_bound p q w)
  intro i hi
  rw [vertices_size _ _ _ _ hi]
  unfold how
  split_ifs <;> omega

end Triples
