import NR15.Tier.YfResult
import NR15.Tier.XiClip
import NR15.Tier.WrFocus
import NR15.Tier.SrOrder
import NR15.Tier.SrCount
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Repair.Actual.Forest.Review
open Finset Matrix Module Skew Front Wedge Wedge.Spin Phys Classical
open Phys.Reader Branched Branched.Refill Postorder Postorder.Split Contacts.Remap Observed
variable {F : Type} [Field F] [DecidableEq F] {n m c l k o d i j a b : ℕ}
  {ι : Type*} {T : ι → ℝ} {Q : ι → ℕ}
  {y : Refill.File F} {vr : Fast.Ranges} {labels : Mem ℕ} {fees : Mem ℤ}
  {e : Fin m ↪ Fin n} {κ : Replace.Packet F}
variable {α β γ ω : Spin.Structure (Fin n)} {π P σ : Fin n → ℤ}
  {Y : FamilyOut F (Fin n)} {A : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {r₀ : Bool} {x z : Fin n}
variable [NeZero n] [NeZero m]
variable {v : Addresses} {w : Mem Bool} {g : Flip.Board F} {side : Fin n → Bool}
  {J : Matrix (Fin n) (Fin n) F}
variable {r p h : ℕ} {S : Selection r} {V U : Selection p} {book : Layout p S n}
  {τ : Reprice.Task (↥V) m} {w' : Fin p → ℤ} {L : Prices r h} {init : Fin n → ℤ}
  {mates : Mem ℕ}
open Gauge Wedge.Spin.Crop Phys.Uncut Phys.Uncut.Timeline.Track
variable {issuer : Issuer F} {δ : ℝ} {solver : Sparse.Input F → Sparse.Stage F}
  {result : Sparse.Stage F} {D : Data F}
open NR15.Small.Screen.Dual.Terminal NR15.Radius
open Branched.Reduce.Peel

open NR15.Small.Screen.Dual.Forecast.Sprint NR15.Vote
local notation "xp" => problem D j (Data.blocks D j) (Data.ids D j)
local notation "yp" => solver (problem D j (Data.blocks D j) (Data.ids D j))
local notation "μ₀" => fun (i : Fin n) => D.old n i ≠ D.start n i
local notation "μ₁" => fun (i : Fin m) => D.old n (e i) ≠ D.start n (e i)
local notation "Λ" => 8 * ((Data.demand D j : ℕ) : ℤ)
set_option maxHeartbeats 900000


open Branched.Rescan.Renew
namespace Focus
variable (f : Focus D book α J side j γ b (D.ids j) e)
include f

theorem bit_local :
    side ∘ e = rowBits m (xp).file.rows := by
  funext i
  have d := congrFun (f.order.tones f.ready.board) i
  change Branched.signs side (e i) = tones m (xp).file.rows i at d
  cases v₀ : side (e i) <;> cases v₁ : rowBits m (xp).file.rows i <;>
    simp [tones,Branched.signs,v₀,v₁] at d ⊢

theorem local_normal (u : Glue.RowFirst n D.lit)
    (s : side = rowBits n D.file.rows) (w : Normal n D.file) :
    Normal m (xp).file := by
  have m : StrictMono e := Glue.ranked_order u D.width f.ready.width f.order
  have x := f.extracted m
  have h := f.bit_local
  rw [s] at h
  exact ⟨f.cropped_wide w.wide,x.short h w.concise,x.ordered w.sorted,x.rated w.rated⟩

theorem quota (s : ∀ i, D.start n i ≤ D.old n i + 8) :
    Quota γ (fun _ => Λ) (D.old n) (D.start n) := by
  refine ⟨fun i _ => s i,?_⟩
  intro i _ S h
  have t : S.card ≤ D.demand j := by
    refine card_le_card_of_injOn Fin.val ?_ Fin.val_injective.injOn
    intro x v
    obtain ⟨p,_,r⟩ := h x v
    exact Data.delta_mem.mpr ⟨x.isLt.trans_eq f.ready.width.symm,r,(f.area _).mp p⟩
  exact mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr t) (by decide)

end Focus
end NR53.Repair.Actual.Forest.Review
