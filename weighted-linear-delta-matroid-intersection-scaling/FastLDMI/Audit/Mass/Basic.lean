import FastLDMI.Audit.History.Profile

/-! # Sum of the unsigned magnitudes of the physical price cells -/

open Finset LDMI Sum
namespace FastLDMI.Audit.Mass
open Polar
noncomputable section
variable {V K : Type} [Fintype V] {q r : V → ℤ} {a : ℕ}

def mass (q : V → ℤ) : ℤ := ∑ i, |q i|

theorem nonneg (q : V → ℤ) : 0 ≤ mass q :=
  sum_nonneg fun _ _ => abs_nonneg _

theorem entry (q : V → ℤ) (i : V) : |q i| ≤ mass q :=
  single_le_sum (f:=fun i => |q i|) (fun _ _ => abs_nonneg _) (mem_univ i)

theorem signed_sum (q : V → ℤ) :
    ∑ i : H V, max 0 (price q i) = mass q := by
  rw [Fintype.sum_sum_type,←sum_add_distrib]
  exact sum_congr rfl fun i _ =>
    show max 0 (q i) + max 0 (-q i) = |q i| by
      rcases le_total 0 (q i) with h|h
      · rw [abs_of_nonneg h];omega
      rw [abs_of_nonpos h];omega

theorem growth {a : ℕ} (h : History.jump q r ≤ a) :
    mass r ≤ mass q + 2 * (Fintype.card V : ℤ) * (a : ℤ) := by
  obtain ⟨σ,e⟩ := History.jump_spec q r
  have z (i : H V) : max 0 (price r (σ i)) ≤ max 0 (price q i) + a := by
    have p := e i
    omega
  have j := sum_le_sum (s:=univ) (fun i _ => z i)
  rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,
    Equiv.sum_comp σ (fun i => max 0 (price r i)),signed_sum,signed_sum] at j
  rw [show Fintype.card (H V) = Fintype.card V + Fintype.card V from Fintype.card_sum,Nat.cast_add,←two_mul] at j
  exact j

theorem preserves [DecidableEq V] [Field K] {A : Change V K}
    (h : Preserves q r A) : mass q = mass r := by
  apply le_antisymm
  · simpa only [Nat.cast_zero,mul_zero,add_zero] using growth (History.preserves h.inv).le
  simpa only [Nat.cast_zero,mul_zero,add_zero] using growth (History.preserves h).le

end
end FastLDMI.Audit.Mass
