import NR15.Jetty.Tax
import NR15.Jetty.Focus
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
set_option maxHeartbeats 1450000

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



open NR15.Jetty
variable {toll : Fin n → ℕ}
local notation "freshAt" => fun (i : Fin n) => Prod.fst (Prod.snd (patch)) i.val



def Forecast (D : Data F) (solver : Sparse.Input F → Sparse.Stage F) (G : Matrix (Fin n) (Fin n) F)
    (side : Fin n → Bool) (toll : Fin n → ℕ) (j : ℕ) :=
  let k := cut D.runs.1 j
  NR15.Jetty.Pass D.file.tape (hot_output solver D).1.1 side
    (fun i : Fin n => D.old n i ≠ D.start n i) toll G (D.old n)
    (fun i => (hot_output solver D).2.1 i.val)
    (earlier D n j) 0 0 k (hot_shift solver D k)

theorem Prepared.stable (t : Prepared D book α J side)
    (u : Glue.RowFirst n D.lit) (iss : Issuer F) (h : HotSolves solver)
    (s : side = rowBits n D.file.rows) (w : Normal n D.file)
    (d₀ : Tinted n D.file.rows D.file.tape D.runs)
    (q : ∀ i, D.start n i ≤ D.old n i + 8)
    (a : ∀ i, Line (patch).2.2 G i)
    {owner : Fin n → Fin n} (p₀ : ∀ i : Fin n, D.heads i.val = (owner i).val) :
    NR15.Jetty.Pass D.file.tape (patch).1.1 side (μ₀) (tollAt owner (μ₀)) G (D.old n) (freshAt)
      (earlier D n D.size) 0 0 D.file.count (patch).1.1.1 := by
  suffices Forecast D solver G side (tollAt owner (μ₀)) D.size by
    unfold Forecast at this
    have a₀ : cut D.runs.1 D.size = D.file.count := t.directory.indexed.partition.last
    dsimp only at this
    rw [a₀,(t.hot_maps (solver:=solver)).2.2] at this
    exact this
  apply t.combine
  · unfold Forecast
    rw [t.directory.indexed.partition.zero]
    dsimp only
    rw [(t.hot_maps (solver:=solver)).2.1]
    exact NR15.Jetty.Pass.empty
  intro m _ γ j b e f z
  unfold Forecast at z ⊢
  dsimp only at z ⊢
  rw [f.slots.first] at z
  rw [f.prefix_eq,f.slots.last,f.times]
  exact z.snoc (f.pass u iss h s w d₀ q a (f.taxes p₀)
    (z.left.blank f.disjoint_prefix) (z.right.blank f.disjoint_prefix)) f.disjoint_prefix


end NR53.Repair.Actual.Forest.Review
