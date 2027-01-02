import NR15.Tier.InLight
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



open NR53.Repair.Actual.Middle.Veil.Prefixes

open NR53.Repair.Actual.Middle.Veil.Pinnacle.Express
variable {gate : Set (Fin n) → Bool → Prop}


theorem Prepared.light (t : Prepared D book α J side) (f₁ : allWarm D α)
    (u : Glue.RowFirst n D.lit) (iss : Issuer F) (h : HotSolves solver)
    (s : side = rowBits n D.file.rows) (w : Normal n D.file)
    (d₀ : Tinted n D.file.rows D.file.tape D.runs)
    (q : ∀ i, D.start n i ≤ D.old n i + 8)
    (r₀ : y.tape = (patch).1.1)
    (prices : ∀ i : Fin n, y.table.2 i.val = (patch).2.1 i.val)
    (p : Light.Balanced side gate) (i : Fin n) :
    amount n y.tape side gate i ≤ amount n D.file.tape side gate i := by
  let M := fun k => Tiled n y (hot_shift solver D (cut D.runs.1 k)) (earlier D n k) ∧
    March.credit y.tape side gate i 0 (hot_shift solver D (cut D.runs.1 k)) ≤
      March.credit D.file.tape side gate i 0 (cut D.runs.1 k)
  have v : M D.size := by
    apply t.combine
    · dsimp only [M]
      rw [t.directory.indexed.partition.zero,(t.hot_maps (solver:=solver)).2.1]
      exact ⟨Tiled.blank ..,by simp [March.credit]⟩
    intro m _ γ j b e f z
    have r := f.not_cool f₁
    have a := f.normal_out u h s w d₀ q
    obtain ⟨v,g⟩ := f.hot_stored iss h r
    dsimp only [M] at z ⊢
    rw [f.slots.first] at z
    rw [f.prefix_eq,f.slots.last,f.times,g]
    have de := Glue.ranked_order u D.width f.ready.width f.order
    have op := z.1.extract f.disjoint_prefix (by rw [r₀];exact v.tape) a de
      (fun i => (prices _).trans (v.prices i))
    refine ⟨z.1.grow f.disjoint_prefix op a,?_⟩
    rw [March.credit_add,March.credit_add,Nat.zero_add,Nat.zero_add]
    exact Nat.add_le_add z.2 (f.charge_step h q p i de op)
  dsimp only [M] at v
  have k : cut D.runs.1 D.size = D.file.count := t.directory.indexed.partition.last
  rw [k,(t.hot_maps (solver:=solver)).2.2,← r₀] at v
  simpa only [March.credit,Middle.Veil.Pinnacle.Express.amount,Refill.File.count,Nat.zero_add] using v.2

end NR53.Repair.Actual.Forest.Review
