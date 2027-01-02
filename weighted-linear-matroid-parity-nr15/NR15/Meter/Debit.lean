import NR15.Meter.Rule

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Meter

open NR53 NR53.Wedge NR53.Phys NR53.Front NR53.Repair NR53.Repair.Actual.Middle NR15.Ridge
open Finset
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n H k d t : ℕ} {i j : Fin n}
  {a b c : Deck F n} {p : Mouth.Scale} {f : Set (Fin n) → ℕ} {γ : Fin n → Bool}
  {δ : Fin n → ℕ} {z : Cabinet F} {S : Set (Fin n)}
  {u u₀ u₁ : Bank.Old F n} {χ : Fin n → Bool}
  {root : Fin n → Fin n} {M : (Fin n → F) →ₗ[F] (Fin n → F)}
  {r : Actual.Middle.Layer F n} {g : Bank.Page} {y : Slope.Panel F}
variable {x : Source F n} {Y E : Set (Fin n)} {J : ℕ}

def occupied (Y : Set (Fin n)) (u : Bank.Old F n) := ∑ i ∈ Y.toFinset, u.slots i

def debit (x : Source F n) (u : Bank.Old F n) :=
  (n+1+x.cap) * occupied x.hit u + x.cap * occupied Set.univ u

def unit (n H : ℕ) := n+1+H
def fee (H : ℕ) (S : Set (Fin n)) := unit n H + H * #S.toFinset

theorem bound (v : x.State u) :
    debit x u ≤ unit n x.cap * (#x.hit.toFinset*x.cap) + x.cap * (n*x.cap) := by
  have l (Y : Set (Fin n)) : occupied Y u ≤ #Y.toFinset*x.cap :=
    sum_le_card_nsmul _ _ _ (fun i _ => v.depth i)
  have j (Y : Set (Fin n)) (r : Y = Set.univ) : #Y.toFinset = n := by
    rw [← Set.ncard_eq_toFinset_card',r]; simp
  have h := j Set.univ rfl
  have e := l Set.univ
  rw [h] at e
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (l _)) (Nat.mul_le_mul_left _ e)

namespace Step
variable (s : Step x u u₁ g i)
include s

theorem monotone (j : Fin n) : u.slots j ≤ u₁.slots j := by
  rw [s.slots]
  split
  next e => rw [s.uniform e]; exact Nat.le_succ _
  exact le_rfl

theorem count (Y : Set (Fin n)) (U : Finset (Fin n))
    (y : U ⊆ Y.toFinset) (c : ∀ j ∈ U, j ∈ Slope.cell u i) :
    occupied Y u + #U ≤ occupied Y u₁ := by
  have b : #U = ∑ j ∈ U, (u₁.slots j - u.slots j) := by
    conv => lhs; rw [show #U = ∑ _j ∈ U, (1:ℕ) by simp]
    refine sum_congr rfl fun j v => ?_
    rw [s.slots,ite_eq_left (c j v),s.uniform (c j v),Nat.add_sub_cancel_left]
  unfold occupied
  rw [b]
  apply (Nat.add_le_add_left (sum_le_sum_of_subset y) _).trans
  rw [← sum_add_distrib]
  exact le_of_eq (sum_congr rfl (fun j _ => Nat.add_sub_of_le (s.monotone j)))

theorem charged : debit x u + fee x.cap (Slope.cell u i) ≤ debit x u₁ := by
  have h := s.count x.hit {i} (singleton_subset_iff.mpr (Set.mem_toFinset.mpr s.hot.hit))
    (by intro j v; rw [mem_singleton.mp v];exact (rfl : u.owner i = u.owner i))
  rw [card_singleton] at h
  have v₀ (Y : Set (Fin n)) (r : Y = Set.univ) (U : Finset (Fin n)) : U ⊆ Y.toFinset := fun j _ => Set.mem_toFinset.mpr (by rw [r];trivial)
  have h₁ := s.count Set.univ (Slope.cell u i).toFinset
    (v₀ _ rfl _) (fun j v => Set.mem_toFinset.mp v)
  have b := Nat.add_le_add (Nat.mul_le_mul_left (n+1+x.cap) h) (Nat.mul_le_mul_left x.cap h₁)
  rw [Nat.mul_add,Nat.mul_one,Nat.mul_add] at b
  unfold debit fee unit
  omega
end Step

end NR15.Meter
