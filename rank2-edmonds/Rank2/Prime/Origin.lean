import Rank2.Prime.TaylorMat

/-! Reduction to the origin in the field of formal series fractions. Divisions are used only at a unit of the local ring. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Prime
open Rank2.Internal Transfer Pencil
open scoped PowerSeries

variable {K : Type} [Field K] {a b c d e f : K}
  {I J T : Type} {m : ℕ}

variable {x y : Ext K}

def At (x : Ext K) (a : K) := ∃ w : K⟦X⟧, emb K w = x ∧ PowerSeries.constantCoeff w = a

theorem Taylor.at_zero (h : Taylor x a b c) : At x a := by
  obtain ⟨w,rfl,h₁,_⟩ := h
  rw [PowerSeries.coeff_zero_eq_constantCoeff] at h₁
  exact ⟨_,rfl,h₁⟩

namespace At

theorem const (a : K) : At (inc K a) a := (Taylor.const a).at_zero
theorem zero (K : Type) [Field K] : At (0:Ext K) 0 := (Taylor.zero K).at_zero
theorem one (K : Type) [Field K] : At (1:Ext K) 1 := (Taylor.one K).at_zero

theorem unique (h : At x a) (h' : At x b) : a=b := by
  obtain ⟨w,hw,rfl⟩ := h
  obtain ⟨v,hv,rfl⟩ := h'
  rw [emb_inj K (hw.trans hv.symm)]

theorem nonzero (h : At x a) (ha : a ≠ 0) : x ≠ 0 :=
  fun e => ha (h.unique (e.symm ▸ zero K))

theorem add (h : At x a) (k : At y b) : At (x+y) (a+b) := by
  obtain ⟨w,rfl,rfl⟩ := h
  obtain ⟨v,rfl,rfl⟩ := k
  exact ⟨w+v,map_add _ _ _,map_add _ _ _⟩

theorem sub (h : At x a) (k : At y b) : At (x-y) (a-b) := by
  obtain ⟨w,rfl,rfl⟩ := h
  obtain ⟨v,rfl,rfl⟩ := k
  exact ⟨w-v,map_sub _ _ _,map_sub _ _ _⟩

theorem mul (h : At x a) (k : At y b) : At (x*y) (a*b) := by
  obtain ⟨w,rfl,rfl⟩ := h
  obtain ⟨v,rfl,rfl⟩ := k
  exact ⟨w*v,map_mul _ _ _,map_mul _ _ _⟩

theorem inv (h : At x a) (ha : a ≠ 0) : At (x⁻¹) a⁻¹ := by
  obtain ⟨w,rfl,rfl⟩ := h
  have hi := PowerSeries.mul_inv_cancel w ha
  refine ⟨w⁻¹,?_,?_⟩
  · exact (inv_eq_of_mul_eq_one_right (by rw [←map_mul,hi,map_one])).symm
  · exact (inv_eq_of_mul_eq_one_right (by rw [←map_mul,hi,map_one])).symm

theorem div (h : At x a) (k : At y b) (hb : b ≠ 0) : At (x/y) (a/b) := by
  rw [div_eq_mul_inv,div_eq_mul_inv]
  exact h.mul (k.inv hb)

theorem sum {x : I → Ext K} {a : I → K} (s : Finset I) (h : ∀ i ∈ s, At (x i) (a i)) :
    At (∑ i ∈ s, x i) (∑ i ∈ s, a i) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using zero K
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (by simp)).add (ih (fun j hj => h j (by simp [hj])))

end At

def AM (X : Matrix I J (Ext K)) (A : Matrix I J K) := ∀ i j, At (X i j) (A i j)

theorem TM.at_zero {X : Matrix I J (Ext K)} {A B C : Matrix I J K} (h : TM X A B C) : AM X A :=
  fun i j => (h i j).at_zero

theorem AM.mul [Fintype J] {X : Matrix I J (Ext K)} {A : Matrix I J K}
    {Y : Matrix J T (Ext K)} {B : Matrix J T K} (h : AM X A) (k : AM Y B) :
    AM (X*Y) (A*B) := fun i t => At.sum Finset.univ (fun j _ => (h i j).mul (k j t))

theorem AM.const (A : Matrix I J K) : AM (A.map (inc K)) A := (TM.const A).at_zero

theorem AM.submatrix {U V : Type} {X : Matrix I J (Ext K)} {A : Matrix I J K}
    (h : AM X A) (r : U → I) (l : V → J) : AM (X.submatrix r l) (A.submatrix r l) :=
  fun i j => h (r i) (l j)

end Rank2.Prime
