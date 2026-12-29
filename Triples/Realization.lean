module
public import Triples.Extremal
public import Mathlib.Algebra.BigOperators.Group.Finset.Lemmas

/-! Actual graphs with the prescribed small color classes. -/
@[expose] public section
namespace Triples

open Finset

def apart : Graph (ℕ × ℕ) where
  Adj a b := a.1 ≠ b.1
  symm := fun h => Ne.symm h
  loop := fun _ h => h rfl

def how (x y i : ℕ) := if i < x then 1 else if i < x+y then 2 else 3

def vertices (x y z : ℕ) : Finset (ℕ × ℕ) :=
  (range (x+y+z)).biUnion fun i => (range (how x y i)).image (fun j => (i,j))

lemma vertices_mem {x y z i j : ℕ} :
    (i,j) ∈ vertices x y z ↔ i < x+y+z ∧ j < how x y i := by
  simp [vertices]

lemma vertices_colors (x y z : ℕ) :
    Colors apart (vertices x y z) Prod.fst (range (x+y+z)) := by
  constructor
  · rintro ⟨i,j⟩ h
    exact mem_range.mpr (vertices_mem.mp h).1
  · intro i _ u a v b
    exact fun h => h ((mem_filter.mp a).2.trans (mem_filter.mp b).2.symm)

lemma vertices_size (x y z i : ℕ) (hi : i ∈ range (x+y+z)) :
    size Prod.fst (vertices x y z) i = how x y i := by
  have g : fiber Prod.fst (vertices x y z) i =
      (range (how x y i)).image (fun j => (i,j)) := by
    ext ⟨u,v⟩
    simp only [fiber,mem_filter,vertices_mem,mem_image,mem_range,Prod.mk.injEq]
    constructor
    · rintro ⟨⟨_,h⟩,rfl⟩
      exact ⟨v,h,rfl,rfl⟩
    · rintro ⟨j,h,rfl,rfl⟩
      exact ⟨⟨mem_range.mp hi,h⟩,rfl⟩
  have k : Function.Injective (fun j : ℕ => (i,j)) := by
    intro u v e
    exact (Prod.mk.inj e).2
  unfold size
  rw [g,card_image_of_injective _ k,card_range]

lemma vertices_sum (x y z : ℕ) (f : ℤ → ℤ) :
    ∑ i ∈ range (x+y+z), f (size Prod.fst (vertices x y z) i) =
      x*f 1 + y*f 2 + z*f 3 := by
  rw [sum_congr (s₂ := range (x+y+z)) (g := fun i => f (how x y i)) rfl
    (fun i hi => congrArg f (vertices_size x y z i hi))]
  rw [sum_range_add,sum_range_add]
  have a : ∑ i ∈ range x, f (how x y i) = ∑ _i ∈ range x, f 1 := by
    apply sum_congr rfl
    intro i hi
    rw [how,ite_eq_left (mem_range.mp hi)]
    rfl
  have b : ∑ i ∈ range y, f (how x y (x+i)) = ∑ _i ∈ range y, f 2 := by
    apply sum_congr rfl
    intro i hi
    have := mem_range.mp hi
    rw [how,ite_eq_right (by omega),ite_eq_left (by omega)]
    rfl
  have d : ∑ i ∈ range z, f (how x y (x+y+i)) = ∑ _i ∈ range z, f 3 := by
    apply sum_congr rfl
    intro i hi
    rw [how,ite_eq_right (by omega),ite_eq_right (by omega)]
    rfl
  rw [a,b,d]
  simp only [sum_const,card_range,nsmul_eq_mul]

lemma vertices_table (x y z : ℕ) :
    Table (range (x+y+z)) (size Prod.fst (vertices x y z)) x y z := by
  constructor
  · exact fun i _ => size_nn _ _ _
  · rw [vertices_sum,show X 1=1 by decide,show X 2=0 by decide,show X 3=0 by decide]
    simp
  · rw [vertices_sum,show Y 1=0 by decide,show Y 2=1 by decide,show Y 3=0 by decide]
    simp
  · rw [vertices_sum,show Z 1=0 by decide,show Z 2=0 by decide,show Z 3=1 by decide]
    simp

end Triples
