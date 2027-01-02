import NR15.Tier.MixBound
/-! Each physical axis still has its original owner. The small
parts replace their columns using the saved dictionary, and all
other parts retain the input columns. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Market
open NR53 NR53.Phys NR53.Wedge NR53.Wedge.Recover NR53.Branched
open NR53.Front Finset Matrix NR53.Skew NR53.Skew.Hubs Classical
open NR15.Root.Tags NR15.Tier.Deal NR15.Digit
open NR15.Tier.Wire.Reader (Image run cabinet)
variable {F : Type} [Field F] [DecidableEq F] {σ : ℝ}
open NR15.Flag.Ordered NR15.Root

abbrev Blend (F : Type) := (Vault F × ℕ) × Mixed.Display F
namespace Blend
variable (e : Blend F)
abbrev vault := e.1.1
abbrev n := Vault.n (vault e)
abbrev cut := Vault.m (vault e)
abbrev offset := Vault.off (vault e)
abbrev owner := boss (Vault.b (vault e))
abbrev packet := Vault.cell (vault e)
def on (k : ℕ) :=
  decide (offset e k ≠ 0) && decide (rows (packet e (owner e k)) ≤ e.1.2)
def shade (k : ℕ) := if on e k then Vault.dye (vault e) k else decide (k < cut e)
def shades := tab false (n e) (shade e)
def labels (k : ℕ) :=
  if on e k then Vault.cost (vault e) k else Mixed.labels e.2 k
def grade (k : ℕ) :=
  if on e k then Vault.grade (vault e) k else Mixed.rank e.2 k
def role (k : ℕ) :=
  if offset e k = 0 then 0 else if grade e k = 0 then 1 else 2
def route (u : Mem Bool) :=
  Tape.build (n e) (Vault.accepted (vault e) u) (shades e)
end Blend

namespace Hybrid
variable (b : Hybrid F) (α : Passes F σ) (β : SignedTerminal.Solver α)
def blend : Blend F := ((b.a.vault α β,b.a.gate),b.w)
abbrev slot := b.a.d.slot α β
abbrev on (k : Fin b.n) := Blend.on (b.blend α β) k.val

theorem off_slot (i : b.J) (y : b.Y α β i) :
    Blend.offset (b.blend α β) (b.slot α β i y).val = y.val+1 :=
  b.a.d.offset α β i y

theorem owner_slot (i : b.J) (y : b.Y α β i) :
    Blend.owner (b.blend α β) (b.slot α β i y).val = key i :=
  b.a.d.boss_slot α β i y

theorem on_slot (i : b.J) (y : b.Y α β i) :
    b.on α β (b.slot α β i y) = true ↔ b.a.Small i := by
  have e : Blend.packet (b.blend α β) (key i) = Cell.skeleton (b.a.d.box i) :=
    b.a.shell α β i
  rw [on,Blend.on,b.off_slot,b.owner_slot,e,Bool.and_eq_true,decide_eq_true_eq,
    decide_eq_true_eq,and_iff_right (Nat.succ_ne_zero _)]
  rfl

theorem off_unit (k : Fin b.n) (h : b.a.d.R.ofAxis k ∉ others b.a.d.R b.a.d.f) :
    b.on α β k = false := by
  have e : Blend.offset (b.blend α β) k.val = 0 := b.a.d.absent α β k h
  rw [on,Blend.on,e]
  simp

theorem costs {i : b.J} (h : b.a.Small i) (y : b.Y α β i) :
    Vault.cost (b.a.vault α β) (b.slot α β i y).val =
      (slips (b.a.d.data α β i) y.val).1 := by
  rw [Vault.cost]
  change (slips (Vault.saved (b.a.vault α β) (Blend.owner (b.blend α β) _))
    (Blend.offset (b.blend α β) _ - 1)).1 = _
  rw [b.owner_slot,b.off_slot,Nat.add_sub_cancel,b.a.saved α β h]

theorem point_slot {i : b.J} (h : b.a.Small i) (y : b.Y α β i) (j : ℕ) :
    Vault.point (b.a.vault α β) (b.slot α β i y).val j =
      Vault.point (b.a.d.vault α β) (b.slot α β i y).val j := by
  have w : boss (Vault.b (b.a.vault α β)) (b.slot α β i y).val = key i :=
    b.owner_slot α β i y
  have t : boss (Vault.b (b.a.d.vault α β)) (b.slot α β i y).val = key i :=
    b.owner_slot α β i y
  rw [Vault.point,Vault.point,w,t,b.a.saved α β h,b.a.d.saves]
  rfl

theorem shade_slot {i : b.J} (h : b.a.Small i) (y : b.Y α β i) :
    Blend.shade (b.blend α β) (b.slot α β i y).val =
      b.a.d.ink α β (b.slot α β i y) := by
  rw [Blend.shade,ite_eq_left ((b.on_slot α β i y).mpr h),← b.a.d.dye]
  change Vault.dye (b.a.vault α β) _ = _
  simp only [Vault.dye,b.point_slot α β h]
  rfl

end Hybrid
end NR15.Tier.Market

