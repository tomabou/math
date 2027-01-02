import NR15.Tier.GaClip
import NR15.Tier.GaRoot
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

theorem resolution (u : Glue.RowFirst n D.lit) (h : HotSolves solver)
    (s : side = rowBits n D.file.rows) (w : Normal n D.file)
    (d₀ : Tinted n D.file.rows D.file.tape D.runs)
    (q : ∀ i, D.start n i ≤ D.old n i + 8) :
    ∃ (V : Selection p) (τ : Reprice.Task (↥V) m) (G : Matrix (Fin m) (Fin m) F),
      Placed book τ e ∧
      Sparse.Listed m (xp).file.rows (xp).file (xp).spans ∧
      Sparse.Listed m (xp).file.rows (yp).1.1.1 (yp).1.1.2 ∧
      Sparse.GaugeAt τ (yp).2 G ∧
      ∃ H H',
        Boundaries (Old.replay τ (xp).file H) (Old.replay τ (yp).1.1.1 H')
          (rowBits m (xp).file.rows) (xp).file.count (yp).1.1.1.count G
          (checkpoints (xp).spans.1) (μ₁) Λ := by
  obtain ⟨V,τ,l,t⟩ := f.task
  have a := f.input l t
  obtain ⟨P,Y,A,j₁,r⟩ := f.ready.kept
  obtain ⟨T,B,y,z,g⟩ := component f.root j₁ r f.ready.layout.closed
  have m₀ := f.quota q
  have odd : ∀ i, Branched.signs side i % 2 = 1 := by
    intro i
    unfold Branched.signs
    split <;> decide
  obtain ⟨_,_,_,o,x⟩ := a.hot_history m₀ h l f.full f.count g z y odd
  have k := Sparse.listed (y:=(xp).file) o.book a.extent.width a.valid
  have w₁ := m₀.limit f.full (xp).file.rows (e 0) (active e f.full.size 0)
  have w₂ := f.tinted (by rw [s];exact d₀)
  obtain ⟨_,_,v⟩ := x.revised o (f.local_normal u s w) w₁
    (μ:=μ₁) (fun _ t => (not_not.mp t).symm) k w₂
  obtain ⟨H,H',y,_⟩ := v.action
  exact ⟨_,_,_,l,k,v.fresh,v.map,H,H',y⟩

end Focus
end NR53.Repair.Actual.Forest.Review
