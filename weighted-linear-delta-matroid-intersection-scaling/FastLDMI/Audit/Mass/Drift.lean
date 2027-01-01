import FastLDMI.Audit.Mass.Basic
import FastLDMI.Audit.Signed.Trip

/-! # Aggregate changes under a bounded arc of motion -/

open Finset LDMI Sum
namespace FastLDMI.Audit.Mass
open Polar
noncomputable section
variable {V K : Type} [Fintype V] {q r : V → ℤ} {a : ℕ}

open Arbor Gliding

theorem close (σ : Equiv.Perm V) (e : ℤ) (h : ∀ i, |r (σ i) - q i| ≤ e) :
    mass r ≤ mass q + Fintype.card V * e := by
  have a (i : V) : |r (σ i)| ≤ |q i| + e := by
    have v := abs_sub_abs_le_abs_sub (r (σ i)) (q i)
    have k := h i
    omega
  have z := sum_le_sum (s:=univ) (fun i _ => a i)
  rw [Equiv.sum_comp σ (fun i => |r i|),sum_add_distrib,sum_const,card_univ,nsmul_eq_mul] at z
  exact z

variable [Field K] [DecidableEq V]
  {P : Tier.Book V K} {Y : Tier.Bin V K} {R : V → Prop}
  {t : Finset V} {c θ j u : ℤ}
  {x y : Store V K} {L H : Polar.Change V K} {A : Matrix V V K}

theorem travel (p : Transit.Trip P Y R t c θ x L j y H A)
    (h : j ≤ u) (v : ∀ i, |x.q i - q i| ≤ u) :
    mass y.q ≤ mass q + Fintype.card V * (2*u) := by
  obtain ⟨h₀,σ,e⟩ := Signed.displacement p
  apply close σ
  intro i
  have a := abs_le.mp (v i)
  have b := abs_le.mp (e i)
  exact abs_le.mpr (by constructor <;> omega)


end
end FastLDMI.Audit.Mass
