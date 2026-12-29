module
public import Triples.Base

/-! Sharp projection combined with removing and restoring a singleton color. -/
@[expose] public section
namespace Triples

open Finset
variable {V ι : Type*} [DecidableEq V] [DecidableEq ι] {G : Graph V}
  {S I M : Finset V} {D : Finset ι} {c : V → ι} {i j : ι} {t : ℕ}
  {x y z : ℤ}

lemma erase_one (p : Colors G S c D) (ne : ∀ i ∈ D, 1 ≤ size c S i) (_hi : i ∈ D)
    (e : size c S i = 1) :
    ∃ v ∈ S, Colors G (S.erase v) c (D.erase i) ∧
      ∀ j ∈ D.erase i, 1 ≤ size c (S.erase v) j := by
  obtain ⟨v,h⟩ : ∃ v, fiber c S i = {v} := card_eq_one.mp (by unfold size at e; omega)
  have hv := mem_filter.mp (show v ∈ fiber c S i by simp [h])
  refine ⟨v,hv.1,⟨?_,?_⟩,?_⟩
  · intro w u
    have a := mem_erase.mp u
    refine mem_erase.mpr ⟨?_,p.1 w a.2⟩
    intro g
    have b : w ∈ fiber c S i := mem_filter.mpr ⟨a.2,g⟩
    rw [h] at b
    exact a.1 (mem_singleton.mp b)
  · exact fun j k => (p.sub (erase_subset v S)).2 j (mem_erase.mp k).2
  · intro j k
    have a := mem_erase.mp k
    have b : ∀ w ∈ ({v}:Finset V), c w = i := by simpa using hv.2
    rw [← sdiff_singleton_eq_erase,sizes_remove (singleton_subset_iff.mpr hv.1) b j,
      ite_eq_right a.1,sub_zero]
    exact ne j a.2

theorem even_deficit {a : ℤ} (h : 3 ≤ a) (p : Colors G S c D)
    (ne : ∀ i ∈ D, 1 ≤ size c S i) (ns : NoSquare G S)
    (n : (S.card:ℤ) = D.card+2*a) :
    Limit G S (tr ((D.card:ℤ)+a) - 2*max 1 ((D.card:ℤ)-a)) := by
  induction D using Finset.strongInductionOn generalizing S with
  | _ D ih =>
    by_cases e : ∀ i ∈ D, 2 ≤ size c S i
    · exact base_limit h p e ns n
    push Not at e
    obtain ⟨i,hi,g⟩ := e
    have u := ne i hi
    obtain ⟨v,hv,l,k⟩ := erase_one p ne hi (by omega)
    have di := card_erase_add_one hi
    have sv := card_erase_add_one hv
    have r := ih (D.erase i) (erase_ssubset hi) l k (ns.sub (erase_subset v S)) (by omega)
    intro t w
    have b := add_vertex hv r (q := ((D.erase i).card:ℤ)+a) (by omega) (by omega) w
    have eq : tr ((D.card:ℤ)+a) =
        tr (((D.erase i).card:ℤ)+a)+2*((D.erase i).card+a+1) := by
      rw [show (D.card:ℤ) = (D.erase i).card+1 by omega]
      unfold tr
      ring
    omega

theorem even_range {a : ℤ} (h : 3 ≤ a) (p : Colors G S c D)
    (ne : ∀ i ∈ D, 1 ≤ size c S i) (ns : NoSquare G S)
    (n : (S.card:ℤ) = D.card+2*a) (d : tr a ≤ 2*D.card) (w : Win G S t) :
    2*(t:ℤ) ≤ ((D.card:ℤ)+1)*S.card := by
  have b := even_deficit h p ne ns n t w
  have eq : ((D.card:ℤ)+1)*S.card =
      tr ((D.card:ℤ)+a) - 2*((D.card:ℤ)-a) + (2*(D.card:ℤ)-tr a) := by
    rw [n]
    unfold tr
    ring
  omega

theorem odd_range {a : ℤ} (p : Colors G S c D)
    (ne : ∀ i ∈ D, 1 ≤ size c S i) (n : (S.card:ℤ) = D.card+2*a+1)
    (big : 6 ≤ D.card) (d : a*(a-1)+1 ≤ (D.card:ℤ)) (w : Win G S t) :
    2*(t:ℤ) ≤ ((D.card:ℤ)+1)*S.card := by
  have u := order_bound p ne w
  have sp : ¬Special S.card D.card := by unfold Special; omega
  rw [cap,ite_eq_right sp,ite_eq_right (by omega),
    show ((S.card:ℤ)+D.card)/2 = D.card+a by omega] at u
  have eq : ((D.card:ℤ)+1)*S.card =
      tr ((D.card:ℤ)+a)+2+((D.card:ℤ)-(a*(a-1)+1)) := by
    rw [n]
    unfold tr
    ring
  omega

end Triples
