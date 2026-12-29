module
public import Triples.Dense

/-! Clique trees built in the standard recursive order and the two ranges for their scores. -/
@[expose] public section
namespace Triples

open Finset
variable {V : Type*} [DecidableEq V] {G : Graph V} {S M I Q A B : Finset V}
  {x y z : V} {c : V → V} {a b h k n t : ℕ}

def Clique (G : Graph V) (S : Finset V) : Prop :=
  ∀ ⦃u⦄, u ∈ S → ∀ ⦃v⦄, v ∈ S → u ≠ v → G.Adj u v

/-- A tree of cliques of order h (treewidth h−1). The first bag is a
clique, and each further vertex is attached exactly to an old (h−1)-clique. -/
inductive KTree (G : Graph V) (h : ℕ) : Finset V → Prop where
 | start {S : Finset V} (size : S.card = h) (complete : Clique G S) : KTree G h S
 | step {S Q : Finset V} {x : V} (old : KTree G h S) (fresh : x ∉ S) (sub : Q ⊆ S)
     (size : Q.card + 1 = h) (face : Clique G Q)
     (link : ∀ y ∈ S, G.Adj x y ↔ y ∈ Q) : KTree G h (insert x S)


omit [DecidableEq V] in
lemma no_pair (q : Clique G Q) (l : A ⊆ Q) (u : Free G A)
    (s : A.card = 2) : False := by
  obtain ⟨i,j,k,m,e⟩ := one_lt_card.mp (show 1 < A.card by omega)
  exact u j m (q (l j) (l m) e)

lemma KTree.square (g : KTree G h S) : NoSquare G S := by
  induction g with
  | start _ q =>
    intro A a B b r s u v _
    exact (no_pair q a u r).elim
  | @step S Q x _ _ _ _ q link ih =>
    intro A a B b r s u v dis
    by_cases i : x ∈ A
    · by_contra! neg
      have inc : B ⊆ Q := by
        intro y hy
        have g := neg x i y hy
        apply (link y _).mp g
        exact (mem_insert.mp (b hy)).resolve_left
          (fun e => disjoint_left.mp dis i (e ▸ hy))
      exact no_pair q inc v s
    by_cases j : x ∈ B
    · by_contra! neg
      have inc : A ⊆ Q := by
        intro y hy
        have g := G.symm (neg y hy x j)
        apply (link y _).mp g
        exact (mem_insert.mp (a hy)).resolve_left (fun e => i (e ▸ hy))
      exact no_pair q inc u r
    apply ih A _ B _ r s u v dis
    · intro y hy
      exact (mem_insert.mp (a hy)).resolve_left (fun e => i (e ▸ hy))
    · intro y hy
      exact (mem_insert.mp (b hy)).resolve_left (fun e => j (e ▸ hy))

lemma KTree.proper (g : KTree G h S) :
    ∃ c : V → V, (∀ u ∈ S, ∀ v ∈ S, G.Adj u v → c u ≠ c v) ∧ (S.image c).card = h := by
  induction g with
  | @start S e q =>
    refine ⟨id,?_,by simpa using e⟩
    intro x _ y _ a r
    change x = y at r
    subst y
    exact G.loop _ a
  | @step S Q x old f a e q link ih =>
    obtain ⟨c,p,count⟩ := ih
    have m : (Q.image c).card < (S.image c).card := by
      have inj : Set.InjOn c Q := by
        intro u i v j eq
        by_contra ne
        exact (p u (a i) v (a j) (q i j ne)) eq
      rw [card_image_of_injOn inj,count]
      omega
    obtain ⟨z,v,w⟩ := exists_mem_notMem_of_card_lt_card m
    let d := fun y => if y = x then z else c y
    have u : ∀ y ∈ S, d y = c y := by
      intro y i
      exact ite_eq_right (by rintro rfl; contradiction)
    have t : ∀ y ∈ S, G.Adj x y → d x ≠ d y := by
      intro y j r
      rw [u y j,show d x = z from ite_eq_left rfl]
      intro k
      exact w (mem_image.mpr ⟨y,(link y j).mp r,k.symm⟩)
    refine ⟨d,?_,?_⟩
    · intro r i s j l
      rcases mem_insert.mp i with rfl|k <;> rcases mem_insert.mp j with rfl|b
      · exact (G.loop _ l).elim
      · exact t _ b l
      · exact (t _ k (G.symm l)).symm
      · rw [u r k,u s b]
        exact p r k s b l
    · rw [image_insert,show d x = z from ite_eq_left rfl,image_congr u,
        insert_eq_of_mem v,count]

lemma KTree.colors (g : KTree G h S) :
    ∃ c : V → V, ∃ D : Finset V, Colors G S c D ∧
      (∀ i ∈ D, 1 ≤ size c S i) ∧ D.card = h := by
  obtain ⟨c,p,u⟩ := g.proper
  refine ⟨c,S.image c,⟨fun v a => mem_image_of_mem _ a,?_⟩,?_,u⟩
  · intro i _ v a w b l
    obtain ⟨a,e⟩ := mem_filter.mp a
    obtain ⟨b,f⟩ := mem_filter.mp b
    exact (p v a w b l) (e.trans f.symm)
  · intro i hi
    obtain ⟨v,j,rfl⟩ := mem_image.mp hi
    have := card_pos.mpr (show (fiber c S (c v)).Nonempty from
      ⟨v,mem_filter.mpr ⟨j,rfl⟩⟩)
    unfold size
    omega

theorem tree_even (g : KTree G h S) (lo : 3 ≤ a) (n : S.card = h+2*a)
    (big : a*(a+1) ≤ 2*h) (w : Win G S t) : 2*t ≤ (h+1)*S.card := by
  obtain ⟨c,D,p,u,k⟩ := g.colors
  have b : tr a ≤ 2*D.card := by
    unfold tr
    rw [k]
    exact_mod_cast big
  have r := even_range (a := a) (by omega) p u g.square (by omega) b w
  rw [k] at r
  exact_mod_cast r

theorem tree_odd (g : KTree G h S) (n : S.card = h+2*a+1)
    (big : 6 ≤ h) (l : a*a+1 ≤ h+a) (w : Win G S t) : 2*t ≤ (h+1)*S.card := by
  obtain ⟨c,D,p,u,k⟩ := g.colors
  have b : (a:ℤ)*(a-1)+1 ≤ D.card := by
    have v : (a:ℤ)*a+1 ≤ h+a := by exact_mod_cast l
    rw [mul_sub,mul_one,k]
    omega
  have r := odd_range p u (a := a) (by omega) (by omega) b w
  rw [k] at r
  exact_mod_cast r

end Triples
