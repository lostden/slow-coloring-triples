module
public import Triples.Sharp
public import Triples.Trees
public import Triples.Formula

/-! Unique values and the full max-min equation from the strategy definition. -/
@[expose] public section
namespace Triples

open Finset
variable {V ι : Type*} [DecidableEq V] [DecidableEq ι] {G : Graph V}
  {S I M : Finset V} {D : Finset ι} {c : V → ι} {i j : ι} {t : ℕ}
  {x y z : ℤ}

theorem exists_score (G : Graph V) (S : Finset V) : ∃! t, Score G S t := by
  classical
  have p : Colors G S id S := by
    refine ⟨fun _ h => h,?_⟩
    intro i _ x a y b
    have l : x=i := (mem_filter.mp a).2
    have r : y=i := (mem_filter.mp b).2
    rw [l,r]
    exact G.loop _
  have ne : ∀ i ∈ S, 1 ≤ size id S i := by
    intro i a
    have := card_pos.mpr (show (fiber id S i).Nonempty from
      ⟨i,mem_filter.mpr ⟨a,rfl⟩⟩)
    unfold size
    omega
  let R := (range ((cap S.card S.card).toNat+1)).filter (Win G S)
  have nn : R.Nonempty := ⟨0,mem_filter.mpr ⟨mem_range.mpr (Nat.succ_pos _),.zero _⟩⟩
  have w := (mem_filter.mp (R.max'_mem nn)).2
  have b : ∀ t, Win G S t → t ≤ R.max' nn := by
    intro t h
    have := order_bound p ne h
    exact R.le_max' _ (mem_filter.mpr ⟨mem_range.mpr (by omega),h⟩)
  exact ⟨_,⟨w,b⟩,fun _ e => Nat.le_antisymm (b _ e.1) (e.2 _ w)⟩

theorem recurrence (e : S.Nonempty) :
    Score G S t ↔
    (∀ M ⊆ S, M.Nonempty → ∃ I ⊆ M, I.Nonempty ∧ Free G I ∧
      ∃ u, Score G (S \ I) u ∧ M.card + u ≤ t) ∧
    (∃ M ⊆ S, M.Nonempty ∧ ∀ I ⊆ M, I.Nonempty → Free G I →
      ∃ u, Score G (S \ I) u ∧ t ≤ M.card + u) := by
  constructor
  · rintro ⟨w,b⟩
    constructor
    · have l : Limit G S (2*t) := fun k z => by have := b k z; omega
      intro M a h
      obtain ⟨I,i,j,g,f⟩ := l.answer a h
      obtain ⟨u,r,_⟩ := exists_score G (S \ I)
      have := f _ r.1
      exact ⟨I,i,j,g,u,r,by omega⟩
    · cases w with
      | zero =>
        refine ⟨_,by rfl,e,?_⟩
        intro I _ _ _
        obtain ⟨u,r,_⟩ := exists_score G (S \ I)
        exact ⟨u,r,by omega⟩
      | @play S M t a h next =>
        refine ⟨M,a,h,?_⟩
        intro I i j g
        obtain ⟨u,r,_⟩ := exists_score G (S \ I)
        have := r.2 _ (next I i j g)
        exact ⟨u,r,by omega⟩
  · rintro ⟨q,M,a,h,next⟩
    constructor
    · apply Win.play a h
      intro I i j g
      obtain ⟨u,r,z⟩ := next I i j g
      exact r.1.weaken (by omega)
    · intro k w
      cases w with
      | zero => omega
      | @play S L t m n r =>
        obtain ⟨I,i,j,g,u,f,z⟩ := q L m n
        have := f.2 _ (r I i j g)
        omega

end Triples
