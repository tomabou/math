import NR15.Flag.ParcelClock
import NR15.Flag.ParcelTax

/-! Compute both the deadline vector and the actual raw
probe matrix in the chosen color mode. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Ordered.Bottom.Pass.Parcel
open NR53 NR53.Phys NR53.Phys.Bands NR53.Front NR53.Skew NR15.Run Finset Numerical Module
open NR15.Tier
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
    {ι : Type*} {T : ι → ℝ} {N R : ℕ}



open Sight Echo
variable {δ : ℝ} {u : Bool}

variable {n i j k t b l : ℕ}

abbrev Item (F : Type) := Port F × Grid F
variable {a : ι → Port F} (pos : 0 < δ) (ok : ∀ i, Echo.safe δ (call (a i)))
    (cap : ∀ i, size (a i).1.1 ≤ quota (a i).2.1.2.1)
    (w₀ : ∀ i, fee δ (a i) ≤ T i)

include pos ok w₀
theorem paid_raw : Paid F a (raw ∘ a) T := by
  have b : Budget T := fun i => (enough pos _ _ _).trans (w₀ i)
  have g := paid_call (a:=a) b (fun i => (flipped (p:=(a i).2.1) pos).trans (w₀ i))
  have e := g.seq (paid_reply pos ok (fun i => (flip_eval pos _).trans (w₀ i)))
  have d : Fixed F (fun z : Item F => D z.1.2.1) := by circuit
  have h : Fixed F (fun z : Item F => W z.1.2.1) := by circuit
  have y : Fixed F (fun z : (Item F × ℕ) × ℕ =>
      if z.1.2 < capacity z.1.1.1.2.1 then z.1.1.2 z.2 z.1.2
      else secondary z.1.1.1 z.1.2 z.2) := by
    have p : Fixed F (fun z : (Item F × ℕ) × ℕ => ((z.1.1.1,z.1.2),z.2)) := by circuit
    exact Fixed.by_test (t:=fun z => z.1.2 < capacity z.1.1.1.2.1) (by circuit)
      (show Fixed F (fun z : (Item F × ℕ) × ℕ => z.1.1.2 z.2 z.1.2) by circuit)
      (p.seq fixed_secondary)
  exact (Paid.input.pair e).seq
    (d.payRect h y _ b (fun i => area_covers ((covers (p:=(a i).2.1) pos).trans (w₀ i))))

include cap
theorem paid_output : Paid F a (output ∘ a) T := by
  have b : Budget T := fun i => (enough pos _ _ _).trans (w₀ i)
  have d : Fixed F (fun z : Port F => D z.2.1) := by circuit
  have v : Fixed F (fun z : Port F × ℕ => min (size z.1.1.1) (clock z.1 z.2)) := by circuit
  have y := d.payTab (Fixed.num 0) v a b
    (fun i => (area_covers ((covers (p:=(a i).2.1) pos).trans (w₀ i))).1)
  have z := Paid.input (F:=F) (a:=a) (T:=T)
  have q := z.fst.fst.seq (paid_table b (fun i =>
    (time (p:=(a i).2.1) pos (cap i)).trans (w₀ i)))
  exact (d.paid a b).pair (q.pair (y.pair (paid_raw pos ok w₀)))

end NR15.Flag.Ordered.Bottom.Pass.Parcel
