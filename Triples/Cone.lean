module
public import Triples.Projection
public import Triples.Game

/-! Adding one vertex, with no assumption on its neighborhood. -/
@[expose] public section
namespace Triples

open Finset
variable {V ι : Type*} [DecidableEq V] [DecidableEq ι] {G : Graph V}
  {S I M : Finset V} {D : Finset ι} {c : V → ι} {i j : ι} {t : ℕ}
  {x y z : ℤ}

variable {v : V} {L q : ℤ}

def Limit (G : Graph V) (S : Finset V) (L : ℤ) := ∀ t, Win G S t → 2*(t:ℤ) ≤ L

lemma Limit.nn (u : Limit G S L) : 0 ≤ L := by
  have := u 0 (.zero _)
  omega

lemma Win.weaken {k : ℕ} (w : Win G S t) (a : k ≤ t) : Win G S k := by
  induction w generalizing k with
  | zero =>
    obtain rfl : k = 0 := by omega
    exact .zero _
  | play sub ne _ ih =>
    apply Win.play sub ne
    intro I i e f
    exact ih I i e f (by omega)

lemma Limit.answer (u : Limit G S L) (a : M ⊆ S) (e : M.Nonempty) :
    ∃ I ⊆ M, I.Nonempty ∧ Free G I ∧ Limit G (S \ I) (L - 2*M.card) := by
  by_contra neg
  have h := u.nn
  have w : Win G S ((L/2).toNat+1) := by
    apply Win.play a e
    intro I i j f
    have g : ¬ Limit G (S \ I) (L - 2*M.card) := fun q => neg ⟨I,i,j,f,q⟩
    unfold Limit at g
    push Not at g
    obtain ⟨k,w,b⟩ := g
    apply w.weaken
    omega
  have := u _ w
  omega

lemma drop_erase (S I : Finset V) (v : V) :
    (S \ I).erase v = S.erase v \ I := by
  ext w
  simp only [mem_erase,mem_sdiff]
  tauto

theorem add_vertex (hv : v ∈ S) (b : Limit G (S.erase v) L)
    (p : 0 ≤ q) (k : L+2 ≤ tr q) (w : Win G S t) :
    2*(t:ℤ) ≤ L+2*q := by
  induction w generalizing L q with
  | zero =>
    have := b.nn
    omega
  | @play S M t m e nxt ih =>
    have a : 1 ≤ q := by
      have := b.nn
      by_contra neg
      have : q = 0 := by omega
      rw [this] at k
      unfold tr at k
      omega
    by_cases u : v ∈ M ∧ (M.card:ℤ) ≤ q
    · have f : Free G {v} := by
        intro i r j s
        rw [mem_singleton.mp r,mem_singleton.mp s]
        exact G.loop _
      have z := nxt {v} (singleton_subset_iff.mpr u.1) (singleton_nonempty _) f
      rw [sdiff_singleton_eq_erase] at z
      have := b _ z
      omega
    have d : (M.erase v).Nonempty := by
      by_cases i : v ∈ M
      · have big : ¬ (M.card:ℤ) ≤ q := fun a => u ⟨i,a⟩
        have := card_erase_add_one i
        exact card_pos.mp (by omega)
      · rwa [erase_eq_of_notMem i]
    obtain ⟨I,i,j,f,g⟩ := b.answer (erase_subset_erase v m) d
    rw [← drop_erase] at g
    have r : v ∈ S \ I := mem_sdiff.mpr ⟨hv,fun h => (mem_erase.mp (i h)).1 rfl⟩
    have l := fun {q : ℤ} => ih I (i.trans (erase_subset v M)) j f (q := q) r g
    by_cases t' : v ∈ M
    · have big : ¬ (M.card:ℤ) ≤ q := fun a => u ⟨t',a⟩
      have := card_erase_add_one t'
      have z : tr (q-1) = tr q - 2*q := by unfold tr; ring
      have := l (q := q-1) (by omega) (by omega)
      omega
    · have := l (q := q) p (by omega)
      rw [erase_eq_of_notMem t'] at this
      omega

end Triples
