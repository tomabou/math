import NR15.Tier.UdPiece
import NR53.TieLabGlueFinal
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
  {r₀ : Bool} {x z : Fin n} {heads : Mem ℕ} {lit : Mem Bool}
variable [NeZero n]
variable {v : Addresses} {w : Mem Bool} {g : Flip.Board F} {side : Fin n → Bool}
  {J : Matrix (Fin n) (Fin n) F}
variable [NeZero m] {r p h : ℕ} {S : Selection r} {V U : Selection p} {book : Layout p S n}
  {τ : Reprice.Task (↥V) m} {w' : Fin p → ℤ} {L : Prices r h} {init : Fin n → ℤ}
  {mates : Mem ℕ}
open Gauge Wedge.Spin.Crop Phys.Uncut Phys.Uncut.Timeline.Track
variable {issuer : Issuer F} {δ : ℝ} {solver : Sparse.Input F → Sparse.Stage F}
  {result : Sparse.Stage F}
variable {D : Data F}

open Branched.Rescan.Renew

open NR15.Small.Screen.Dual.Forecast.Sprint
theorem Focus.hot_execute (f : Focus D book α J side j γ b v e)
    (issuer : Issuer F) (g : HotSolves solver) (q : Placed book τ e)
    (t : Tolls τ (D.start n ∘ e)) :
    let x := problem D j (D.blocks j) v
    Permit m v.1.2 x (solver x) ∧ Report m v.1.2 (solver x) := by
  obtain ⟨_,_,_,h,u⟩ := f.ready.kept
  obtain ⟨_,_,d,r⟩ := f.root.kept h u
  obtain ⟨a,_,_,_,z⟩ := (f.input q t).hot_result issuer g q f.full f.count
    (f.root.close f.ready.layout.closed) r d (Branched.sign_odd _)
  exact ⟨a,report z⟩

theorem Focus.hot_trace (f : Focus D book α J side j γ b v e)
    (issuer : Issuer F) (g : HotSolves solver) :
    let x := problem D j (D.blocks j) v
    Permit m v.1.2 x (solver x) ∧ Report m v.1.2 (solver x) := by
  obtain ⟨_,_,q,t⟩ := f.task
  exact f.hot_execute issuer g q t

theorem Ready.hot_trace (z : Ready D) (u : j ∈ D.used) (issuer : Issuer F) (g : HotSolves solver) :
    Permit (D.cols j) (D.height j) (localInput D j) (solver (localInput D j)) ∧
      Report (D.cols j) (D.height j) (solver (localInput D j)) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,q⟩ := z
  obtain ⟨_,_,_,f⟩ := q.focus (Data.live.mp u).1 (Data.live.mp u).2
  let : NeZero (D.ids j).1.1 := ⟨f.nonempty.ne'⟩
  exact f.hot_trace issuer g

theorem Focus.hot_ordered (f : Focus D book α J side j γ b (D.ids j) e)
    (issuer : Issuer F) (g : HotSolves solver) :
    let p := page (solver (localInput D j))
    Restitch.Ordering p m (Glue.order p m) := by
  obtain ⟨_,_,q,t⟩ := f.task
  obtain ⟨_,_,_,h,u⟩ := f.ready.kept
  obtain ⟨_,_,d,r⟩ := f.root.kept h u
  obtain ⟨_,_,_,_,z⟩ := (f.input q t).hot_result issuer g q f.full f.count
    (f.root.close f.ready.layout.closed) r d (Branched.sign_odd _)
  exact ordered_result z



end NR53.Repair.Actual.Forest.Review
