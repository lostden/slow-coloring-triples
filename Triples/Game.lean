module
public import Triples.Table
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Image
public import Mathlib.Tactic.Tauto

/-! A finite graph game, color classes and deletion of one response. -/
@[expose] public section
namespace Triples

open Finset

structure Graph (V : Type*) where
  Adj : V → V → Prop
  symm : ∀ {x y}, Adj x y → Adj y x
  loop : ∀ x, ¬Adj x x

variable {V ι : Type*} [DecidableEq V] [DecidableEq ι] {G : Graph V}
  {S I M : Finset V} {D : Finset ι} {c : V → ι} {i j : ι} {t : ℕ}

def Free (G : Graph V) (I : Finset V) : Prop := ∀ ⦃x⦄, x ∈ I → ∀ ⦃y⦄, y ∈ I → ¬G.Adj x y

/-- A finite Lister strategy guaranteeing at least t total points. -/
inductive Win (G : Graph V) : Finset V → ℕ → Prop
  | zero (S : Finset V) : Win G S 0
  | play {S M : Finset V} {t : ℕ} (sub : M ⊆ S) (ne : M.Nonempty)
      (next : ∀ I ⊆ M, I.Nonempty → Free G I → Win G (S \ I) (t-M.card)) :
      Win G S t

def Score (G : Graph V) (S : Finset V) (t : ℕ) : Prop :=
  Win G S t ∧ ∀ k, Win G S k → k ≤ t

def fiber (c : V → ι) (S : Finset V) (i : ι) := S.filter (fun v => c v = i)

def size (c : V → ι) (S : Finset V) (i : ι) : ℤ := (fiber c S i).card

def Colors (G : Graph V) (S : Finset V) (c : V → ι) (D : Finset ι) : Prop :=
  (∀ v ∈ S, c v ∈ D) ∧ (∀ i ∈ D, Free G (fiber c S i))

def Complete (G : Graph V) (S : Finset V) (c : V → ι) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, c u ≠ c v → G.Adj u v

omit [DecidableEq V] in
lemma fiber_sub : fiber c S i ⊆ S := filter_subset _ _

omit [DecidableEq V] in
lemma fiber_mono (h : M ⊆ S) : fiber c M i ⊆ fiber c S i := by
  intro x hx
  obtain ⟨a,b⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨h a,b⟩

omit [DecidableEq V] in
lemma size_mono (c : V → ι) (h : M ⊆ S) (i : ι) : size c M i ≤ size c S i := by
  unfold size
  exact_mod_cast card_le_card (fiber_mono (c := c) (i := i) h)

omit [DecidableEq V] in
lemma Colors.sub (p : Colors G S c D) (h : M ⊆ S) : Colors G M c D :=
  ⟨fun _ m => p.1 _ (h m),fun _ a _ b _ d => p.2 _ a (fiber_mono h b) (fiber_mono h d)⟩

omit [DecidableEq V] in
lemma Colors.total (p : Colors G S c D) : ∑ i ∈ D, size c S i = S.card := by
  have h : S.card = ∑ i ∈ D, (fiber c S i).card := card_eq_sum_card_fiberwise p.1
  unfold size
  exact_mod_cast h.symm

omit [DecidableEq ι] [DecidableEq V] in
lemma Complete.sub (p : Complete G S c) (h : M ⊆ S) : Complete G M c :=
  fun u a v b => p u (h a) v (h b)

lemma sizes_remove (a : I ⊆ S) (e : ∀ u ∈ I, c u = i) (j : ι) :
    size c (S \ I) j = size c S j - (if j = i then (I.card : ℤ) else 0) := by
  unfold size
  split
  · rename_i h; subst j
    have eq : fiber c (S \ I) i = fiber c S i \ I := by
      ext v
      simp only [fiber,mem_filter,mem_sdiff]
      tauto
    have b : I ⊆ fiber c S i := fun u hu => mem_filter.mpr ⟨a hu,e u hu⟩
    have z := card_sdiff_add_card_eq_card b
    rw [eq]
    omega
  · rename_i h
    have eq : fiber c (S \ I) j = fiber c S j := by
      ext v
      simp only [fiber,mem_filter,mem_sdiff]
      exact ⟨fun q => ⟨q.1.1,q.2⟩,fun q => ⟨⟨q.1,fun k => h (q.2.symm.trans (e v k))⟩,q.2⟩⟩
    rw [eq,sub_zero]

end Triples
