module
public import Triples.Position
public import Triples.Painter
public import Triples.Lister

/-! Transferring both inequalities to the actual slow-coloring game. -/
@[expose] public section
namespace Triples

open Finset
variable {V ι : Type*} [DecidableEq V] [DecidableEq ι] {G : Graph V}
  {S I M : Finset V} {D : Finset ι} {c : V → ι} {i j : ι} {t : ℕ}
  {x y z : ℤ}

theorem coloring_bound (p : Colors G S c D) (q : Table D (size c S) x y z)
    (w : Win G S t) : 2*(t:ℤ) ≤ P x y z := by
  induction w generalizing x y z with
  | zero S =>
    obtain ⟨a,b,d⟩ := q.nonneg
    simpa using P_nn a b d
  | @play S M t m e _ ih =>
    obtain ⟨i,d,u,v⟩ := painter_move (p.round q m e)
    let I := fiber c M i
    have a : I ⊆ M := fiber_sub
    have ne : I.Nonempty := card_pos.mp (by
      change 0 < ((I.card : ℕ) : ℤ) at u
      omega)
    have l : ∀ v ∈ I, c v = i := fun v hv => (mem_filter.mp hv).2
    have g := ih I a ne ((p.sub m).2 i d) (p.sub sdiff_subset)
      (q.remove (a.trans m) l d)
    change 2*(M.card:ℤ) + After x y z (size c S i) I.card ≤ P x y z at v
    unfold After at v
    omega

theorem multipartite_lower (p : Colors G S c D) (q : Table D (size c S) x y z)
    (h : Complete G S c) (sm : ∀ i ∈ D, size c S i ≤ 3)
    (goal : 2*(t:ℤ) ≤ P x y z) : Win G S t := by
  induction S using Finset.strongInductionOn generalizing x y z t with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with eq|ne
    · subst S
      have a := q.Xsum
      have b := q.Ysum
      have g := q.Zsum
      simp [size,fiber,X,Y,Z] at a b g
      rw [← a,← b,← g,P_empty] at goal
      obtain rfl : t = 0 := by omega
      exact .zero _
    obtain ⟨v,hv⟩ := ne
    have d := p.1 v hv
    have hpos : 0 < size c S (c v) := by
      unfold size
      have := card_pos.mpr (show (fiber c S (c v)).Nonempty from
        ⟨v,mem_filter.mpr ⟨hv,rfl⟩⟩)
      omega
    have ranges := fun i hi => takeN_range x y z (q.nn i hi) (sm i hi)
    obtain ⟨M,m,eq⟩ := exists_marks (D := D) c S (fun i => takeN x y z (size c S i))
      (fun i hi => (ranges i hi).1) (fun i hi => (ranges i hi).2)
    have mc : (M.card : ℤ) = fee x y z := by
      rw [← (p.sub m).total,← q.fee_total]
      exact sum_congr rfl eq
    have en : M.Nonempty := by
      have := q.fee_pos d hpos
      exact card_pos.mp (by omega)
    apply Win.play m en
    intro I u r f
    obtain ⟨v',hv'⟩ := r
    have a := u.trans m
    have e : ∀ w ∈ I, c w = c v' := by
      intro w hw
      by_contra neg
      exact f hw hv' (h w (a hw) v' (a hv') neg)
    have j := p.1 v' (a hv')
    have ub : (I.card : ℤ) ≤ takeN x y z (size c S (c v')) := by
      rw [← eq _ j]
      unfold size
      have h' : I ⊆ fiber c M (c v') := fun w hw => mem_filter.mpr ⟨u hw,e w hw⟩
      exact_mod_cast card_le_card h'
    have pos := card_pos.mpr (show I.Nonempty from ⟨v',hv'⟩)
    have less : S \ I ⊂ S := by
      refine ⟨sdiff_subset,fun no => ?_⟩
      exact (mem_sdiff.mp (no (a hv'))).2 hv'
    have l := lister_move (q.fits j) (sm _ j) (by omega) ub
    unfold After at l
    have next := q.remove a e j
    apply ih _ less (p.sub sdiff_subset) next (h.sub sdiff_subset)
      (fun i hi => (size_mono c sdiff_subset i).trans (sm i hi))
    have nn := next.nonneg
    have := P_nn nn.1 nn.2.1 nn.2.2
    omega

end Triples
