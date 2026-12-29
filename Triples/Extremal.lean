module
public import Triples.Score
public import Triples.Ceiling

/-! Exact values and sharp profiles in the range between one and three vertices per color. -/
@[expose] public section
namespace Triples

open Finset
variable {V ι : Type*} [DecidableEq V] [DecidableEq ι] {G : Graph V}
  {S I M : Finset V} {D : Finset ι} {c : V → ι} {i j : ι} {t : ℕ}
  {x y z : ℤ}

theorem score_formula (p : Colors G S c D) (q : Table D (size c S) x y z)
    (h : Complete G S c) (sm : ∀ i ∈ D, size c S i ≤ 3) :
    Win G S t ↔ 2*(t:ℤ) ≤ P x y z :=
  ⟨coloring_bound p q,multipartite_lower p q h sm⟩

theorem exact_score (p : Colors G S c D) (q : Table D (size c S) x y z)
    (h : Complete G S c) (sm : ∀ i ∈ D, size c S i ≤ 3) :
    ∃ t, Score G S t ∧ 2*(t:ℤ) = P x y z := by
  have a := q.nonneg
  have nn := P_nn a.1 a.2.1 a.2.2
  have e : ∃ v, P x y z = 2*v := by
    obtain ⟨u,g⟩ := tr_even (x+y+2*z)
    obtain ⟨w,r⟩ := tr_even y
    refine ⟨u+w+F (y-x) z,?_⟩
    unfold tr at g r
    unfold P
    omega
  obtain ⟨v,hv⟩ := e
  have d : 2*(v.toNat:ℤ) = P x y z := by omega
  refine ⟨v.toNat,⟨(score_formula p q h sm).mpr d.le,?_⟩,d⟩
  intro k w
  have := coloring_bound p q w
  omega

omit [DecidableEq V] in
lemma make_table (c : V → ι) (S : Finset V) (D : Finset ι) :
    ∃ x y z, Table D (size c S) x y z :=
  ⟨_,_,_,fun i _ => size_nn c S i,rfl,rfl,rfl⟩

theorem order_bound (p : Colors G S c D) (ne : ∀ i ∈ D, 1 ≤ size c S i)
    (w : Win G S t) : 2*(t:ℤ) ≤ cap S.card D.card := by
  obtain ⟨x,y,z,q⟩ := make_table c S D
  obtain ⟨u,r,l⟩ := q.mass ne p.total rfl
  obtain ⟨a,b,k⟩ := q.nonneg
  exact (coloring_bound p q w).trans (profile_cap a b k u r l)

lemma attain_profile {N H : ℤ} (h : 0 ≤ H) (lo : H ≤ N) (hi : N ≤ 3*H) :
    ∃ x y z : ℕ, (x:ℤ)+y+z=H ∧ (x:ℤ)+2*y+3*z=N ∧
      cap N H ≤ P x y z := by
  by_cases sp : Special N H
  · obtain ⟨u,v,r,a,b⟩ := special_iff.mp sp
    have g := r
    unfold Rare at g
    have ku : (u.toNat : ℤ) = u := by omega
    have kv : (v.toNat : ℤ) = v := by omega
    refine ⟨0,u.toNat,v.toNat,by omega,by omega,?_⟩
    rw [Int.natCast_zero,ku,kv,rare_value r,cap,
      show N+H = 3*u+4*v by omega]
    split_ifs <;> omega
  unfold cap
  rw [ite_eq_right sp]
  by_cases eq : (N+H)%2=0
  · let z := ((N-H)/2).toNat
    let x := H.toNat-z
    have a : (z:ℤ)=(N-H)/2 := by unfold z; omega
    have b : (x:ℤ)=H-z := by unfold x; omega
    refine ⟨x,0,z,by omega,by omega,?_⟩
    rw [ite_eq_left eq,show (N+H)/2=(x:ℤ)+0+2*z by omega]
    have := F_nn (0-(x:ℤ)) (show 0 ≤ (z:ℤ) by omega)
    unfold tr P
    simp only [Int.natCast_zero,zero_add,zero_mul,add_zero] at *
    omega
  · let z := ((N-H)/2).toNat
    let x := H.toNat-z-1
    have a : (z:ℤ)=(N-H)/2 := by unfold z; omega
    have b : (x:ℤ)=H-z-1 := by unfold x; omega
    refine ⟨x,1,z,by omega,by omega,?_⟩
    rw [ite_eq_right eq,show (N+H)/2 = (x:ℤ)+1+2*z by omega]
    have := F_nn (1-(x:ℤ)) (show 0 ≤ (z:ℤ) by omega)
    unfold tr P
    simp only [Int.natCast_one,one_mul]
    omega

end Triples
