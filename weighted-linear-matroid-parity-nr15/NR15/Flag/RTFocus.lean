import NR15.Flag.RTEach
import NR15.Tier.GaProof
import NR15.Tier.SrOrder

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



open NR15.Flag.RT


def revisedOn (D : Data F) (e : Fin m ↪ Fin n) : Finset (Fin m) :=
  univ.filter (fun i => D.old n (e i) ≠ D.start n (e i))

def Sensing (D : Data F) (book : Layout p S n) (J : Matrix (Fin n) (Fin n) F)
    (j : ℕ) (e : Fin m ↪ Fin n) : Prop :=
  ∀ {V : Selection p} {τ : Reprice.Task (↥V) m}, Placed book τ e →
  ∀ H₀, physical H₀ = J.submatrix e e →
    Seen (Recording.label τ) (revisedOn D e) ((D.old n) ∘ e) H₀
      (Old.replay τ (localInput D j).file H₀) (localInput D j).file.count

theorem Focus.sensed (f : Focus D book α J side j γ b (D.ids j) e)
    (u : Glue.RowFirst n D.lit) (h : HotSolves solver)
    (s : side = rowBits n D.file.rows) (w : Normal n D.file)
    (q : ∀ i, D.start n i ≤ D.old n i + 8) (v : Sensing D book J j e) :
    Each (page (solver (localInput D j))).tape (revisedOn D e) := by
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
  refine each_history x o (fun i => q (e i)) ?_ (f.local_normal u s w).wide (v l)
  exact fun i p => mem_filter.mpr ⟨mem_univ _,p⟩

end NR53.Repair.Actual.Forest.Review

