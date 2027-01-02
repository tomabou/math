import NR15.Tier.MarketStored
import NR15.Tier.Action
/-! Multiply the black display on the left of the trimmed form. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Market
open NR53 NR53.Phys NR53.Wedge NR53.Wedge.Recover NR53.Branched
open NR53.Front Finset Matrix NR53.Skew NR53.Skew.Hubs Classical
open NR15.Root.Tags NR15.Tier.Deal NR15.Digit
open NR15.Root
open NR15.Tier.Wire.Reader (Image run cabinet)
variable {F : Type} [Field F] [DecidableEq F] {σ : ℝ}

namespace Atlas
variable (a : Atlas F)
abbrev board := (Vault.b a.1).2.2.2.1.2.1
abbrev height := Vault.m a.1
abbrev width := Vault.n a.1

def tight (i j : ℕ) :=
  if (board a).1.1.1.2 i + (board a).1.1.1.2 j = 0 then
    Front.edge (board a).1.1.1.1 i j else 0

def X := rectangle (m a) (height a) (fun i j => Vault.point a.1 (src a i) j)
def B := rectangle (height a) (width a) (tight a)
def left := Rect.multiply (X a) (B a) (m a) (height a) (width a)
end Atlas

namespace Desk
variable (d : Desk F) (α : Passes F σ) (β : SignedTerminal.Solver α)
abbrev trim := trimmed d.D (warehouse d.x).1.1.2
abbrev left := Atlas.left (d.atlas α β)

theorem tight (i j : Fin d.n) :
    Atlas.tight (d.atlas α β) i.val j.val = d.trim.B i j := by
  have h : entries d.n (cabinet (warehouse d.x)) = d.D.B :=
    (Phys.printed (z:=start (warehouse d.x) 0) d.c.stack.root.data).2
  rw [trim,trim_at]
  change (if (warehouse d.x).1.1.2 i.val + (warehouse d.x).1.1.2 j.val = 0 then
    entries d.n (cabinet (warehouse d.x)) i j else 0) = _
  rw [h]

theorem panel (u : d.Plain α β) (h : d.present α β u)
    (b : d.idAt α β u < d.black α β) (k : Fin d.n) :
    d.left α β (d.idAt α β u) k.val = (d.vectors α β u ᵥ* d.trim.B) k := by
  let e : Fin (Digit.height d.x) → Fin d.n := fun i => ⟨i.val,i.isLt.trans_le d.tall⟩
  have i : Function.Injective e := fun _ _ a => Fin.ext (congrArg (@Fin.val d.n) a)
  let a := d.atlas α β
  have m : d.idAt α β u < Atlas.m a := b
  have l : k.val < Atlas.width a := k.isLt
  rw [left,Atlas.left,Rect.multiply_in m l,NR53.dot,vecMul,dotProduct]
  apply Fintype.sum_of_injective _ i
  · intro j r
    have q : ¬ j.val < Digit.height d.x := fun g => r ⟨⟨_,g⟩,rfl⟩
    have y : d.ink α β (d.ref α β u) = true := (d.color_bij α β u h).mp b
    rw [← d.realize α β u h,d.white_zero α β _ y j q,zero_mul]
  intro j
  have t : j.val < Atlas.height a := j.isLt
  rw [Atlas.X,Atlas.B,rectangle_in _ m t,rectangle_in _ t l,d.reverse_id α β u h]
  exact congrArg₂ (· * ·)
    ((d.point α β _ (e j)).trans (congrFun (d.realize α β u h) _)) (d.tight α β (e j) k)

theorem table_entry (u v : d.Plain α β) (h : d.present α β u)
    (b : d.idAt α β u < d.black α β) :
    (∑ k : Fin d.n, d.left α β (d.idAt α β u) k.val * d.vectors α β v k) = d.matrix α β u v := by
  change _ = d.vectors α β u ⬝ᵥ d.trim.B *ᵥ d.vectors α β v
  rw [dotProduct_mulVec,dotProduct]
  exact sum_congr rfl fun k _ => congrArg (· * d.vectors α β v k) (d.panel α β u h b k)

end Desk
end NR15.Tier.Market
