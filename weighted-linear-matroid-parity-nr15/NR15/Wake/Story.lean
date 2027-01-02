import NR15.Wake.Timeline
import NR15.Wind.Origin
import NR15.Bay.Give
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Bay

open NR53 NR53.Phys NR53.Front NR53.Branched NR53.Branched.Restart
open NR53.Substitute.Pool NR15.Flag NR15.Tier NR15.Tier.Market NR15.Cedar Finset
open NR15.Root.High NR15.Flag.Aux.Epoch
open scoped Classical symmDiff
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {δ : ℝ}
  {t : Digit.Stage F} {s y : Digit.Frame F} {u : Ordinary.Answer}
  {b m n h k N M D G H Q g j c : ℕ} {o : Root.Output} {grid : Grid F}
open NR15.Pier NR15.Pier.Item NR15.Root.High.Glide
open NR53.Phys.Reader NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Middle
open NR53.Branched.Rescan.Renew NR53.Wedge NR53.Phase
variable {x : Attempt F c}


open NR53.Repair.Actual.Forest NR15.Flag.Aux
namespace Run
variable (q : Run x)
abbrev landing := Regrade.bottom (hot F) q.u q.D q.floor (matrix x) q.group (labels x)
abbrev lowStart := Journal.levels (wide₁ x) q.landing.state

theorem origin : Regrade.Origin (wide₁ x) q.out :=
  q.trip.origin (printer F) (hot_solves F)

theorem seen : Frost.Snapshot q.landing.state q.base.1 := by
  obtain ⟨_,r⟩ := (q.trip.floor.good 0 (fun _ _ => 0)).holds
  obtain ⟨_,e,_⟩ := r.table
  exact Snow.base e q.window.1.fst
end Run

structure Proof (a : Return δ k x) (key : Mem ℕ) (fare : ℕ) : Prop where
  steps : Regrade.Recovery a.q.z.source a.q.goal a.q.book a.q.u a.q.entry a.q.landing a.b
    a.q.k a.q.len key fare
  tick : Flake.noted_run δ (((a.q.book,a.q.k),a.q.base),wide₁ x,a.q.lowStart) (a.z,key)
    (a.T + a.q.k * (wide₁ x:ℝ))

structure Continuation (δ : ℝ) (k : ℕ) (x : Attempt F c) where
  a : Return δ k x
  key : Mem ℕ
  fare : ℕ
  pay : Proof a key fare

theorem continue_at (x : Attempt F c) (h : 0 ≤ δ) (p : 4352 ≤ k) :
    Nonempty (Continuation δ k x) := by
  obtain ⟨q⟩ := active x
  have i := (sized (t₁ x)).cost h k
  obtain ⟨b,z,T,key,fare,r,s,w,c₀,e,v,m,d⟩ :=
    Regrade.timeline q.trip h q.shape q.window.1 q.window.2
      (le_trans zero_le_one i) (Dues.exp (t₁ x) h x.room p)
  exact ⟨⟨⟨q,b,z,T,r,s,w,c₀,e,d⟩,key,fare,v,m⟩⟩


end NR15.Bay
