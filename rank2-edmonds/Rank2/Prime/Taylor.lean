import Rank2.Internal.PrimeContract
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.RingTheory.Localization.FractionRing

/-! The first three coefficients in a formal displacement. Work in the fraction field so that transfer statements apply without any characteristic restriction. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Prime
open Rank2.Internal Transfer Pencil Matrix
open scoped PowerSeries

variable {K : Type} [Field K] {a b c d e f : K}
  {I J T : Type} {m : ℕ}

abbrev Ext (K : Type) [Field K] := FractionRing K⟦X⟧
def emb (K : Type) [Field K] : K⟦X⟧ →+* Ext K := algebraMap _ _
def inc (K : Type) [Field K] : K →+* Ext K := (emb K).comp PowerSeries.C
def ind (K : Type) [Field K] := emb K PowerSeries.X

theorem emb_inj (K : Type) [Field K] : Function.Injective (emb K) :=
  IsFractionRing.injective _ _

def Taylor (z : Ext K) (a b c : K) : Prop :=
  ∃ u : K⟦X⟧, emb K u = z ∧ PowerSeries.coeff 0 u = a ∧
    PowerSeries.coeff 1 u = b ∧ PowerSeries.coeff 2 u = c

namespace Taylor
open PowerSeries
variable {z w : Ext K}

theorem const (a : K) : Taylor (inc K a) a 0 0 :=
  ⟨C a,rfl,by simp,by simp,by simp⟩

theorem var (K : Type) [Field K] : Taylor (ind K) 0 1 0 :=
  ⟨X,rfl,by simp [coeff_X],by simp [coeff_X],by simp [coeff_X]⟩

theorem zero (K : Type) [Field K] : Taylor (0 : Ext K) 0 0 0 := by
  simpa using const (0:K)

theorem one (K : Type) [Field K] : Taylor (1 : Ext K) 1 0 0 := by
  simpa using const (1:K)

theorem unique (hz : Taylor z a b c) (hw : Taylor z d e f) : a=d ∧ b=e ∧ c=f := by
  obtain ⟨x,hx,rfl,rfl,rfl⟩ := hz
  obtain ⟨y,hy,rfl,rfl,rfl⟩ := hw
  rw [emb_inj K (hx.trans hy.symm)]
  exact ⟨rfl,rfl,rfl⟩

theorem vanishing (hz : Taylor z a b c) (h : z = 0) : a=0 ∧ b=0 ∧ c=0 :=
  hz.unique (h.symm ▸ zero K)

theorem nonzero (hz : Taylor z a b c) (ha : a ≠ 0) : z ≠ 0 :=
  fun he => ha (hz.vanishing he).1

theorem add (hz : Taylor z a b c) (hw : Taylor w d e f) :
    Taylor (z+w) (a+d) (b+e) (c+f) := by
  obtain ⟨x,rfl,rfl,rfl,rfl⟩ := hz
  obtain ⟨y,rfl,rfl,rfl,rfl⟩ := hw
  exact ⟨x+y,map_add _ _ _,map_add _ _ _,map_add _ _ _,map_add _ _ _⟩

theorem sub (hz : Taylor z a b c) (hw : Taylor w d e f) :
    Taylor (z-w) (a-d) (b-e) (c-f) := by
  obtain ⟨x,rfl,rfl,rfl,rfl⟩ := hz
  obtain ⟨y,rfl,rfl,rfl,rfl⟩ := hw
  exact ⟨x-y,map_sub _ _ _,map_sub _ _ _,map_sub _ _ _,map_sub _ _ _⟩

theorem mul (hz : Taylor z a b c) (hw : Taylor w d e f) :
    Taylor (z*w) (a*d) (a*e+b*d) (a*f+b*e+c*d) := by
  obtain ⟨x,rfl,rfl,rfl,rfl⟩ := hz
  obtain ⟨y,rfl,rfl,rfl,rfl⟩ := hw
  refine ⟨x*y,map_mul _ _ _,?_,?_,?_⟩
  all_goals
    rw [coeff_mul]
    simp [Finset.Nat.sum_antidiagonal_succ,← add_assoc]

theorem sum (s : Finset I) {z : I → Ext K} {A B C : I → K}
    (h : ∀ i ∈ s, Taylor (z i) (A i) (B i) (C i)) :
    Taylor (∑ i ∈ s, z i) (∑ i ∈ s, A i) (∑ i ∈ s, B i) (∑ i ∈ s, C i) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using zero K
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (by simp)).add (ih (fun j hj => h j (by simp [hj])))

end Taylor

end Rank2.Prime
