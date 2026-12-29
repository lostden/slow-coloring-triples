module
public import Triples.Rigidity
public import Triples.Extremal
public import Mathlib.Tactic.NormNum

/-! A response using two color classes. -/
@[expose] public section
namespace Triples

open Finset
variable {V ι : Type*} [DecidableEq V] [DecidableEq ι] {G : Graph V}
  {S I M : Finset V} {D : Finset ι} {c : V → ι} {i j : ι} {t : ℕ}
  {x y z : ℤ}

/-- Between two disjoint independent pairs there is a missing edge. -/
def NoSquare (G : Graph V) (S : Finset V) : Prop :=
  ∀ A ⊆ S, ∀ B ⊆ S, A.card = 2 → B.card = 2 → Free G A → Free G B →
    Disjoint A B → ∃ u ∈ A, ∃ v ∈ B, ¬G.Adj u v

omit [DecidableEq V] in
lemma NoSquare.sub (p : NoSquare G S) (h : M ⊆ S) : NoSquare G M :=
  fun a u b v => p a (u.trans h) b (v.trans h)

omit [DecidableEq V] in
lemma class_eq (q : Table D (size c S) x y z) (ne : ∀ i ∈ D, 2 ≤ size c S i) :
    (D.card:ℤ) = y+z := by
  have h : ∑ i ∈ D, (Y (size c S i)+Z (size c S i)) = ∑ _i ∈ D, (1:ℤ) := by
    refine sum_congr rfl ?_
    intro i hi
    have := ne i hi
    unfold Y Z
    split_ifs <;> omega
  rw [sum_add_distrib,q.Ysum,q.Zsum] at h
  simpa using h.symm

lemma marked_inequality (p : Colors G S c D) (q : Table D (size c S) x y z)
    (a : M ⊆ S) (val : P x y z ≤ 2*(t:ℤ))
    (nxt : ∀ I ⊆ M, I.Nonempty → Free G I → Win G (S \ I) (t-M.card))
    (i : ι) (hi : i ∈ D) (r : 0 < size c M i) :
    P x y z ≤ 2*(M.card:ℤ)+After x y z (size c S i) (size c M i) := by
  have m : (fiber c M i).Nonempty := card_pos.mp (by unfold size at r; omega)
  have e : ∀ u ∈ fiber c M i, c u = i := fun u h => (mem_filter.mp h).2
  have d := q.remove (fiber_sub.trans a) e hi
  have h := coloring_bound (p.sub sdiff_subset) d
    (nxt _ fiber_sub m ((p.sub a).2 i hi))
  unfold After
  change _ ≤ 2*(M.card:ℤ) + P _ _ _
  unfold size at *
  omega

lemma pair_reply (p : Colors G S c D) (q : Table D (size c S) 0 0 z)
    (a : M ⊆ S) (ns : NoSquare G S) (d : 2 ≤ D.card)
    (sizes : ∀ i ∈ D, size c S i = 3 ∧ size c M i = 2)
    (nxt : ∀ I ⊆ M, I.Nonempty → Free G I → Win G (S \ I) (t-M.card)) :
    2*((t-M.card:ℕ):ℤ) ≤ P 0 2 (z-2) := by
  obtain ⟨i,h,j,k,e⟩ := one_lt_card.mp d
  have dis : Disjoint (fiber c M i) (fiber c M j) := by
    apply disjoint_left.mpr
    intro u hi hj
    exact e ((mem_filter.mp hi).2.symm.trans (mem_filter.mp hj).2)
  have sz : ∀ r ∈ D, (fiber c M r).card = 2 := by
    intro r l
    have g := (sizes r l).2
    unfold size at g
    omega
  obtain ⟨u,ui,v,vj,nw⟩ := ns _ (fiber_sub.trans a) _ (fiber_sub.trans a)
    (sz i h) (sz j k) ((p.sub a).2 i h) ((p.sub a).2 j k) dis
  have cu := (mem_filter.mp ui).2
  have cv := (mem_filter.mp vj).2
  have au : u ∈ M := fiber_sub ui
  have av : v ∈ M := fiber_sub vj
  have uv : v ≠ u := fun h' => e (cu.symm.trans (by rw [← h',cv]))
  have f : Free G {u,v} := by
    intro r hr s hs
    rcases mem_insert.mp hr with rr|ha <;> rcases mem_insert.mp hs with ss|hb
    · rw [rr,ss]; exact G.loop _
    · rw [rr,mem_singleton.mp hb]; exact nw
    · rw [mem_singleton.mp ha,ss]; exact fun a => nw (G.symm a)
    · rw [mem_singleton.mp ha,mem_singleton.mp hb]; exact G.loop _
  have pair : ({u,v} : Finset V) ⊆ M := insert_subset_iff.mpr ⟨au,singleton_subset_iff.mpr av⟩
  have w := nxt _ pair (insert_nonempty _ _) f
  have uk : ({u}:Finset V) ⊆ S := singleton_subset_iff.mpr (a au)
  have eu : ∀ r ∈ ({u}:Finset V), c r = i := by simpa using cu
  have ev : ∀ r ∈ ({v}:Finset V), c r = j := by simpa using cv
  have vk : ({v}:Finset V) ⊆ S \ {u} :=
    singleton_subset_iff.mpr (mem_sdiff.mpr ⟨a av,mt mem_singleton.mp uv⟩)
  have sw : size c (S \ {u}) j = 3 := by
    rw [sizes_remove uk eu j,ite_eq_right e.symm,sub_zero,(sizes j k).1]
  have b := (q.remove uk eu h).remove vk ev k
  rw [sw,(sizes i h).1,card_singleton] at b
  have cc : (S \ {u}) \ {v} = S \ {u,v} := by
    ext r
    simp only [mem_sdiff,mem_insert,mem_singleton]
    tauto
  rw [cc] at b
  have g := coloring_bound (p.sub sdiff_subset) b w
  norm_num [X,Y,Z] at g
  convert g using 2
  ring

end Triples
