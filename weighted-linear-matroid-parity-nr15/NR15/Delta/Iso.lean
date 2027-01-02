import NR15.Delta.Slice
import NR15.Delta.Block
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.High.Logbook

open NR53 NR15 Finset
open scoped Classical
open NR53.Front NR53.Phys NR53.Branched NR53.Branched.Refill
open NR53.Repair.Actual NR15.Canopy NR15.Cedar
variable {F : Type} [Field F] [DecidableEq F] {n k l a b t s : ℕ}
  {i j : Fin n} {f g : Replace.Packet F}
  {p q : Pile F} {x y : Cabinet F}
local notation "P" => Old.area n f

open NR53.Phys.Bands
local notation "U" => Prod.fst f

local notation "Q" => Old.area n g
local notation "V" => Prod.fst g
open NR53.Repair.Actual.Middle NR53.Branched.Rescan.Renew NR53.Wedge
variable {d r m : ℕ} {out : Raise.Done F} {labels : Mem ℕ} {v₀ : Grid F}
  {α : Spin.Structure (Fin n)} {π σ χ : Fin n → ℤ} {B : FamilyOut F (Fin n)}
  {A : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)} {θ : Bool}

open NR53.Wedge.Spin NR53.Wedge.Spin.Fold
variable {cap : Fin n → ℕ} {f' : Replace.Packet F} {μ : Fin n → Prop} {X Y : Refill.File F}

open NR53.Phys.Reader NR53.Repair.Actual.Forest
variable [NeZero n] {z : Cabinet F} {D : Tableau F} {r₀ p₀ h₀ : ℕ}
  {J : Selection p₀} {S : Selection r₀} {T : Mat F r₀ p₀}
  {τ : Reprice.Task (Ordinary.Name p₀ S) n} {c : Fin p₀ → ℤ}
  {L : Prices r₀ h₀} {l₀ : Ordinary.Answer} {v : Addr}


open NR53.Wedge.Spin.Fold NR53.Branched.Reduce.Peel NR53.Repair
variable {mp : Mem (ℕ × F × F)} {μ₀ : Fin n → Fin n} {xs : List (Slip F (Fin n))}
  {Z : Matrix (Fin n) (Fin n) F}

open NR53.Skew NR15.Filtered
variable {I J₀ : ℕ → Prop}


theorem Coupled.inside_iff (h : Coupled n f g k l) :
    inside f μ cap k ↔ inside g μ cap l := by
  have r : Reel.flagged f μ k ↔ Reel.flagged g μ l := by
    unfold Reel.flagged
    rw [h.area]
  apply and_congr _ r.not
  constructor
  · intro z
    exact ⟨h.right,fun i m => (congrArg (·+3) (h.count i (h.mem.mpr m))).symm.trans_le
      (z.2 _ (h.mem.mpr m))⟩
  intro z
  exact ⟨h.left,fun i m => (congrArg (·+3) (h.count i m)).trans_le (z.2 _ (h.mem.mp m))⟩

theorem common_product (x : Reel.Orderly n f) (y : Reel.Orderly n g)
    (u : Floors f g cap 3) (μ : Fin n → Prop) :
    productAt n f (inside f μ cap) = productAt n g (inside g μ cap) := by
  apply ordered_product x y u.left
  · intro k e h
    obtain ⟨i,m,_⟩ := u.left.named _ e
    obtain ⟨l,c⟩ := u.link e m (h.1.2 i m)
    exact ⟨_,c.inside_iff.mp h,c⟩
  intro l e h
  obtain ⟨i,m,_⟩ := u.right.named _ e
  obtain ⟨k,c⟩ := u.inverse m (h.1.2 i m) (by decide)
  exact ⟨_,c.inside_iff.mpr h,c⟩

namespace Floors
variable (u : Floors f g cap 3)
include u

theorem start : Uniform f cap := fun {_} h _ m w => ⟨h,u.uniform h m (by decide : 0 < 3) w⟩
theorem last : Uniform g cap := fun {_} h _ m w =>
  ⟨h,fun _ t => u.constant (by decide) m le_rfl w t⟩

end Floors


end NR15.Root.High.Logbook
