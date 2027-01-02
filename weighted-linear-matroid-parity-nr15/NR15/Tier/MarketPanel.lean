import NR15.Tier.MarketPack
/-! One tall-times-wide matrix multiplication precedes the
applications of the per-part palettes. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Market
open NR53 NR53.Phys NR53.Wedge NR53.Wedge.Recover NR53.Branched
open NR53.Front Finset Matrix NR53.Skew NR53.Skew.Hubs Classical
open NR15.Root.Tags NR15.Tier.Deal NR15.Digit
open NR15.Tier.Wire.Reader (Image run cabinet)
variable {F : Type} [Field F] [DecidableEq F] {σ : ℝ}
namespace Desk
variable (α : Passes F σ) (β : SignedTerminal.Solver α) (h : 3/2 ≤ σ)

abbrev maps (d : Desk F) := d.atlas α β
abbrev shape (d : Desk F) : Panel.Box F :=
  (((d.black α β,d.R₀),Digit.height d.x,d.n),Atlas.X (d.atlas α β),Atlas.B (d.atlas α β))

theorem hR (d : Desk F) : Digit.height d.x ≤ d.R₀ := Nat.le_of_succ_le d.ht
theorem bR (d : Desk F) : d.black α β ≤ d.R₀ := (d.shallow α β).trans d.hR

include h

theorem pay_X :
    Paid F (maps α β) (fun d => Atlas.X (d.atlas α β)) (pay α β) := by
  apply Fixed.payRect (show Fixed F (Atlas.m (F:=F)) by circuit)
    (show Fixed F (Atlas.height (F:=F)) by circuit)
    ((show Fixed F (fun z : (Atlas F × ℕ) × ℕ =>
      ((z.1.1.1,Atlas.src z.1.1 z.1.2),z.2)) by circuit).seq fixed_point)
    _ (budget α β h)
  intro d
  exact ⟨d.covers α β h ((d.bR α β).trans d.rN),d.covers α β h (d.hR.trans d.rN),
    d.area α β h (d.bR α β) (d.hR.trans d.rN)⟩

theorem pay_B :
    Paid F (maps α β) (fun d => Atlas.B (d.atlas α β)) (pay α β) := by
  apply Fixed.payRect (show Fixed F (Atlas.height (F:=F)) by circuit)
    (show Fixed F (Atlas.width (F:=F)) by circuit)
    (show Fixed F (fun z : (Atlas F × ℕ) × ℕ => Atlas.tight z.1.1 z.1.2 z.2) by circuit)
    _ (budget α β h)
  intro d
  exact ⟨d.covers α β h (d.hR.trans d.rN),d.covers α β h d.nN,d.area α β h d.hR d.nN⟩

theorem pay_left :
    Paid F (maps α β) (fun d => d.left α β) (pay α β) := by
  have s := (show Fixed F (fun z : Atlas F =>
    ((Atlas.m z,6*Atlas.height z+4),Atlas.height z,Atlas.width z)) by circuit).paid
      (maps α β) (budget α β h)
  have c := Panel.paid (shape α β)
    (fun d => show 0 < d.R₀ by have := d.ht;omega) (fun d => d.hR)
  exact (s.pair ((pay_X α β h).pair (pay_B α β h))).seq
    (c.grow 2 (fun d => by rw [Nat.cast_ofNat];exact d.panel_charge α β h))

end Desk
end NR15.Tier.Market
