module
public import Triples.Game

/-! Passing between marks on actual vertices and integer profiles. -/
@[expose] public section
namespace Triples

open Finset
variable {V ι : Type*} [DecidableEq V] [DecidableEq ι] {G : Graph V}
  {S I M : Finset V} {D : Finset ι} {c : V → ι} {i j : ι} {t : ℕ}
  {x y z : ℤ}

lemma change_sum (a : I ⊆ S) (e : ∀ u ∈ I, c u = i) (hi : i ∈ D) (f : ℤ → ℤ) :
    ∑ j ∈ D, f (size c (S \ I) j) =
      (∑ j ∈ D, f (size c S j)) - f (size c S i) + f (size c S i-I.card) := by
  rw [← add_sum_erase D _ hi, ← add_sum_erase D (fun j => f (size c S j)) hi]
  have h : ∑ j ∈ D.erase i, f (size c (S \ I) j) =
      ∑ j ∈ D.erase i, f (size c S j) := by
    refine sum_congr rfl ?_
    intro j hj
    rw [sizes_remove a e j,ite_eq_right (mem_erase.mp hj).1,sub_zero]
  rw [h,sizes_remove a e i,ite_eq_left rfl]
  omega

omit [DecidableEq V] in
lemma size_nn (c : V → ι) (S : Finset V) (i : ι) : 0 ≤ size c S i := by
  unfold size
  omega

lemma Table.remove (q : Table D (size c S) x y z) (a : I ⊆ S)
    (e : ∀ u ∈ I, c u = i) (hi : i ∈ D) :
    Table D (size c (S \ I))
      (x - X (size c S i) + X (size c S i-I.card))
      (y - Y (size c S i) + Y (size c S i-I.card))
      (z - Z (size c S i) + Z (size c S i-I.card)) := by
  constructor
  · exact fun j _ => size_nn _ _ _
  · rw [change_sum a e hi X,q.Xsum]
  · rw [change_sum a e hi Y,q.Ysum]
  · rw [change_sum a e hi Z,q.Zsum]

omit [DecidableEq V] in
lemma Colors.round (p : Colors G S c D) (q : Table D (size c S) x y z)
    (a : M ⊆ S) (b : M.Nonempty) : Round D (size c S) (size c M) x y z M.card where
  toTable := q
  pos := by have := card_pos.mpr b; omega
  lo := fun i _ => size_nn _ _ _
  hi := fun i _ => size_mono c a i
  total := (p.sub a).total

lemma exists_marks (c : V → ι) (S : Finset V) (r : ι → ℤ)
    (a : ∀ i ∈ D, 0 ≤ r i) (b : ∀ i ∈ D, r i ≤ size c S i) :
    ∃ M ⊆ S, ∀ i ∈ D, size c M i = r i := by
  have h : ∀ i, ∃ M ⊆ fiber c S i, M.card = if i ∈ D then (r i).toNat else 0 := by
    intro i
    apply exists_subset_card_eq
    split
    · rename_i hi
      have v := b i hi
      unfold size at v
      omega
    · exact Nat.zero_le _
  choose g hg kg using h
  refine ⟨D.biUnion g,?_,?_⟩
  · intro v hv
    obtain ⟨i,_,e⟩ := mem_biUnion.mp hv
    exact fiber_sub (hg i e)
  · intro i hi
    have u : fiber c (D.biUnion g) i = g i := by
      ext v
      simp only [fiber,mem_filter,mem_biUnion]
      constructor
      · rintro ⟨⟨j,hj,w⟩,e⟩
        have eq := (mem_filter.mp (hg j w)).2
        rw [e] at eq
        exact eq.symm ▸ w
      · exact fun w => ⟨⟨i,hi,w⟩,(mem_filter.mp (hg i w)).2⟩
    unfold size
    rw [u,kg,ite_eq_left hi,Int.toNat_of_nonneg (a i hi)]

end Triples
