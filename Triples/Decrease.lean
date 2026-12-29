module
public import Triples.Weights

/-! Taking additional marked vertices in one class is harmless. -/
@[expose] public section
namespace Triples

variable {x y z n r s : ℤ}

lemma Fits.one (h : Fits x y z n) (hn : 1 ≤ n) : After x y z n 1 ≤ P x y z := by
  obtain ⟨a,b,c⟩ := h.nn
  by_cases t : n = 1
  · rw [after1A x y z t]
    have := leftA x y c
    omega
  have := h.large (by omega)
  by_cases u : n = 2
  · rw [after1B x y z u]
    have := leftB x y c
    omega
  by_cases v : n%2=1
  · rw [after1C x y z (n := n) (by omega)]
    have := leftC x y (show 1 ≤ z by omega)
    omega
  rw [after1D x y z (n := n) (by omega)]
  have := leftD x y c
  omega

lemma Fits.after (h : Fits x y z n) (_u : 0 ≤ r) (v : r ≤ n) :
    Fits (x-X n+X (n-r)) (y-Y n+Y (n-r)) (z-Z n+Z (n-r)) (n-r) := by
  obtain ⟨_,a,b,c⟩ := h
  constructor <;> omega

lemma Fits.decrease (h : Fits x y z n) (u : 0 ≤ r) (v : r < n) :
    After x y z n (r+1) ≤ After x y z n r := by
  have w := (h.after u (by omega)).one (by omega)
  unfold After at *
  rw [show n-(r+1)=n-r-1 by omega]
  simpa only [add_sub_cancel_right] using w

lemma Fits.mono {s : ℤ} (h : Fits x y z n) (u : 0 ≤ r) (v : r ≤ s) (w : s ≤ n) :
    After x y z n s ≤ After x y z n r := by
  by_cases q : s = r
  · rw [q]
  have a := h.decrease (r := s-1) (by omega) (by omega)
  rw [show s-1+1=s by omega] at a
  exact a.trans (Fits.mono (s := s-1) h u (show r ≤ s-1 by omega) (by omega))
termination_by (s-r).toNat
decreasing_by omega

lemma Fits.five (h : Fits x y z n) (u : 5 ≤ r) (v : r ≤ n) :
    2*(2*x+2*y+3*z) + After x y z n r ≤ P x y z := by
  have := h.mono (r := 5) (by omega) u v
  have := h.nn
  have := h.large (by omega)
  by_cases a : n = 5
  · have := after5O x y z a
    have := leftO (x := x) (y := y) (z := z) (by omega) (by omega) (by omega)
    omega
  by_cases b : n = 6
  · have := after5M x y z b
    have := leftM x (y := y) (z := z) (by omega) (by omega)
    omega
  by_cases c : n%2=1
  · have := after5Q x y z (n := n) (by omega)
    have := leftQ (x := x) (z := z) (by omega) y (by omega)
    omega
  have := after5N x y z (n := n) (by omega)
  have := leftN (x := x) (y := y) (z := z) (by omega) (by omega) (by omega)
  omega

lemma Fits.four (h : Fits x y z n) (lo : 4 ≤ n) (w : s ≤ 2*x+2*y+3*z)
    (w' : s+n-4 ≤ 2*x+2*y+3*z) : 2*s + After x y z n 4 ≤ P x y z := by
  have := h.large (by omega)
  have := h.nn
  by_cases a : n = 4
  · rw [after4M x y z a]
    have := leftM x (y := y) (z := z) (by omega) (by omega)
    omega
  by_cases b : n = 5
  · rw [after4R x y z b]
    have := leftR x y (z := z) (by omega)
    omega
  rw [after4L x y z (n := n) (by omega)]
  have := leftL x y (z := z) (by omega)
  omega

end Triples
