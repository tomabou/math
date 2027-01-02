import NR15.Tier.GdBooks
import NR15.Tier.GcMap
import NR15.Tier.HmCopy
import NR15.Tier.HnActive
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

open NR15.Log NR15.Filtered
variable {G G' : Matrix (Fin n) (Fin n) F} {op : Sparse.Diagonal F}
  {A₀ B₀ : Matrix (Fin m) (Fin m) F} {H H' : Form F (Fin m → F)}
  {κ' : Replace.Packet F}
local notation "patch" => hot_output solver D
local notation "newAt" => hot_shift solver D b
local notation "P₀" => Old.replay τ (Sparse.Input.file (xp)) H
local notation "P₁" => Old.replay τ (page (yp)) H'
local notation "check" => checkpoints (Prod.fst (Sparse.Input.spans (xp)))

open NR15.Reel

local notation "sizeAt" => offsetSize (hot_shift solver D) b γ
local notation "cutsAt" => cut (Prod.fst (Data.runs D)) j


namespace Focus
variable (f : Focus D book α J side j γ b (D.ids j) e)
include f

set_option maxHeartbeats 1800000 in
theorem local_cell (u : Glue.RowFirst n D.lit) (iss : Issuer F) (h : HotSolves solver)
    (s : side = rowBits n D.file.rows) (w : Normal n D.file)
    (d₀ : Tinted n D.file.rows D.file.tape D.runs)
    (q : ∀ i, D.start n i ≤ D.old n i + 8) (y : BasisMove book G)
    (a : ∀ i, Line (patch).2.2 G i) :
    NR15.Reel.Cell e (xp).file.rows G
      (NR15.Reel.full n D.file.tape b γ.nodes)
      (NR15.Reel.full n (patch).1.1 (newAt) (sizeAt))
      (marked D.file.tape (μ₀) b γ.nodes)
      (marked (patch).1.1 (μ₀) (newAt) (sizeAt))
      (issueLog solver D j) := by
  rw [issueLog,ite_eq_left f.accepted]
  have y₀ := f.global_into y
  by_cases c : D.cool j = true
  · rw [ite_eq_left c]
    have z := f.hot_cover (solver:=solver)
    have g := f.hot_length (solver:=solver)
    rw [f.hot_large c] at z g
    rw [g.trans f.copied.2]
    obtain ⟨_,_,_,k,_⟩ := f.ready.kept
    obtain ⟨_,_,t⟩ := f.root.tape k
    exact NR15.Reel.Cell.idle t f.full.size (z.copy f.copied.1)
      (fun i j => not_not.mpr (f.cold c i j)) (f.untouched iss h c a) y₀
  rw [ite_eq_right c]
  obtain ⟨_,τ,G₀,l,y₁,y₂,t,H,H',b₀⟩ := f.resolution u h s w d₀ q
  have v := f.global_rows iss h c t a
  rw [f.full.size] at v y₀
  have l' : (xp).file.count = γ.nodes := f.count
  rw [← l',(f.hot_stored iss h c).2]
  exact NR15.Reel.Cell.hot (f.map_old u) (f.map_new iss h c y₂) y₁ y₂
    f.order.bound (fun i => f.raised_axis i) b₀ v y₀

end Focus
end NR53.Repair.Actual.Forest.Review
