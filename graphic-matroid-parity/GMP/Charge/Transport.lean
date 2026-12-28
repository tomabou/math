import GMP.Charge.Degree

/-!
# Paying a complete sequence of physical writes

On the last write, a batch records the tour edits and prepares
the new coordinates once. The printer's height-dependent part has
already been paid for by the coupons.
-/

namespace GMP.Charge

open GMP.Panels GMP.Queries GMP.Structures
open GMP.Panels.FrozenChart (batchWidth)
open GMP.Records.Estimate (budget)
open GMP.Records.Middle (threes)
open GMP.Search GMP.Search.Ordered.Input

variable {W E Y : Type} {n m k cap j c r b u p g f d d₀ a₀ : ℕ}
  {F : Thick.Device W E} {sys : Posts.System Tracks.Badge Y}
  {rate : ℕ → ℕ} {K : ℝ}

def ship (n k cap c : ℕ) := Delta.fee c * Press.width k cap true * Time.width n

def refresh (F : Thick.Device W E) (n k cap : ℕ) := F.cost n * (cap*(k+1)+1)

def change (F : Thick.Device W E) (n k cap c : ℕ) :=
  ship n k cap c + Press.width k cap true * Tracks.cost (Time.width n) +
    refresh F n k cap

def feeAt (F : Thick.Device W E) (n k cap c i : ℕ) :=
  if i < k then 102 else change F n k cap c + 998

def expense (F : Thick.Device W E) (n k cap c : ℕ) :=
  k*104 + (change F n k cap c + 1000)

theorem expense_eq (F : Thick.Device W E) (n k cap c : ℕ) :
    ∑ i ∈ Finset.range (k+1), (feeAt F n k cap c i + 2) = expense F n k cap c := by
  rw [Finset.sum_range_succ]
  have first : ∑ i ∈ Finset.range k, (feeAt F n k cap c i + 2) = k*104 := by
    calc
      _ = ∑ _ ∈ Finset.range k, 104 := Finset.sum_congr rfl fun i hi =>
        by rw [feeAt,ite_eq_left (Finset.mem_range.mp hi)]
      _ = _ := by simp
  rw [first,feeAt,ite_eq_right (lt_irrefl k)]
  rfl

theorem ship_le {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
    {t : UMP.HI.State (Node n m) Bit} {a : Frozen.Archive} {h : FrozenChart G s t k a}
    {B : h.Bag} (lt : B.days < cap) (c : ℕ) :
    FrozenChart.Printer.changes B true c ≤ ship n k cap c := by
  have bound : FrozenChart.Printer.multiple B true ≤ Press.turns true cap :=
    Press.turns_le lt true
  unfold FrozenChart.Printer.changes ship Press.width
  rw [← Nat.mul_assoc]
  gcongr

theorem refresh_le (F : Thick.Device W E) (n k : ℕ) (lt : d ≤ cap) :
    F.cost n * (d*(k+1)+1) ≤ refresh F n k cap := by
  unfold refresh
  gcongr

end GMP.Charge
