import NR53.BandsPath
import NR53.SwapFamily

/-! A witness of a small enclosing cell reached after crossing a bounded total length of outer edges. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Period
open Phys Wedge
namespace Bound

inductive Sight {n : ℕ} (γ : Fin n → Bool) (cap : ℕ) (i : Fin n) :
    Spin.Structure (Fin n) → ℕ → Prop
  | here {a : Spin.Structure (Fin n)} {T : ℕ}
      (h : i ∈ a.zone) (lim : (Bands.rows γ a.zone).card ≤ cap) : Sight γ cap i a T
  | left {a b : Spin.Structure (Fin n)} {T : ℕ} (h : Sight γ cap i a T) :
      Sight γ cap i (.merge a b) T
  | right {a b : Spin.Structure (Fin n)} {T : ℕ} (h : Sight γ cap i b T) :
      Sight γ cap i (.merge a b) T
  | under {a : Spin.Structure (Fin n)} {T : ℕ} {t : ℤ} (u : t.toNat ≤ T)
      (h : Sight γ cap i a (T-t.toNat)) : Sight γ cap i (.stretchBy t a) T

theorem Sight.mem {n cap T : ℕ} {γ : Fin n → Bool} {i : Fin n}
    {a : Spin.Structure (Fin n)} (h : Sight γ cap i a T) : i ∈ a.zone := by
  induction h with
  | here h _ => exact h
  | left _ g => exact Or.inl g
  | right _ g => exact Or.inr g
  | under _ _ g => exact g

end Bound

end NR53.Branched.Rescan.Period
