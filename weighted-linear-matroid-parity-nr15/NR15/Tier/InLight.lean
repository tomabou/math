import NR15.Tier.ImLight
import NR15.Tier.IlLight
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


namespace Focus

theorem lit (f : Focus D book α J side j γ b (D.ids j) e)
    (h : HotSolves solver) (q : ∀ i, D.start n i ≤ D.old n i + 8)
    (u : Light.Balanced side gate) (i : Fin m) :
    Middle.Veil.Pinnacle.Express.amount m (page (yp)).tape (side ∘ e) (pulled e gate) i ≤
      Middle.Veil.Pinnacle.Express.amount m (xp).file.tape (side ∘ e) (pulled e gate) i := by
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

  have d := balanced_pulled u e
  rw [f.colors] at d ⊢
  exact x.lit o _ d i

theorem charge_step (f : Focus D book α J side j γ b (D.ids j) e)
    (h : HotSolves solver) (q : ∀ i, D.start n i ≤ D.old n i + 8)
    (u : Light.Balanced side gate) (i : Fin n) (s : StrictMono e)
    (d : Extract y (page (yp)) e k) :
    March.credit y.tape side gate i k (page (yp)).count ≤
      March.credit D.file.tape side gate i b γ.nodes := by
  rw [show γ.nodes = (xp).file.count from f.count.symm]
  by_cases p : i ∈ Set.range e
  · obtain ⟨j,rfl⟩ := p
    rw [credit_pulled d,credit_pulled (f.extracted s)]
    exact f.lit h q u j
  rw [credit_blank d _ _ _ p]
  exact Nat.zero_le _

end Focus
end NR53.Repair.Actual.Forest.Review
