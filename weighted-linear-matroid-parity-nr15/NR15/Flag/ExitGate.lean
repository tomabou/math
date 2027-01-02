import NR15.Flag.ExitMass
import NR15.Anchor.BoardEnd
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 900000
set_option maxRecDepth 6000
noncomputable section
namespace NR15.Stairs.Gangway

open NR53 NR53.Branched NR53.Branched.UpperFile NR53.Phys
open NR53.Wedge Spin Spin.Deferred Spin.Deferred.Nested Wedge.Recover
open NR53.Wedge.Spin.Deferred.Ledger Ledger.Masks Ledger.Masks.Palette Ledger.Columns
open NR15.Root NR15.Root.Mid NR15.Root.Pivot NR15.Root.Cargo
open NR53.Wedge.Spin.Deferred.Nested.Cut
open NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Forest
open Finset Matrix Module Skew
open scoped Classical symmDiff
open NR15.Root.Solo NR15.Root.Solo.Relaunch NR53.Branched.Rescan.Period
open NR15.Flag NR15.Flag.Macro NR15.Flag.Macro.Migrate NR15.Digit
open NR15.Tenure NR15.Payments NR15.Flag.Lobby
variable {F : Type} [Field F] [DecidableEq F] {n p k r i m j j₀ : ℕ}
  {h : Pitch} {N H a b M : ℕ} {t : Stage F} {X : t.Snapshot} {S₀ : Selection t.rows}
  {L : Port.Book F} {u : Port.Data F} {E clocks : Mem ℕ} {deck : Deck F}
  {ι : Type*} {δ : ℝ} {T : ι → ℝ} {y : Bunch F}


open NR15.Terrain NR15.Tune NR15.Ages NR15.Flag.Tail NR15.Mid
open NR15.Tier.Study (radius span)
variable {a : Design} {w d : ℕ}


open NR15.Anchor NR15.Ride NR15.Flag.StaticCost NR15.Run
variable {τ : Tools F δ} {K : Selection t.pairs}

def Leaving (τ : Tools F δ) (a : Design) (t : Stage F) (w n d : ℕ) (y : Bunch F) (b : Port.Book F) :=
  let h := pitch a t w d
  let s := home t h n y b
  s.Cleared δ τ.opening τ.constant (3*fullPay a δ t) ∧
    Unloading n t.pairs h.N h.H h.a h.b (s.exit τ.opening).2.1.1.1

theorem pass_out (v : Floor a t w n d)
    (f : Fresh (a.P (radius t)) a.d clocks) (s : Stack.Safe a.d m y.2.2)
    (l : m ≤ w/4+1) :
    Pop.Permit (pitch a t w d) n t.pairs t.rows (bid a t w) clocks y :=
  ⟨fun _ i => v.pop i,f,fun _ _ _ i => pop_safe v.toSite s l i⟩


variable [NeZero n] {task : Reprice.Task (Ordinary.Name t.pairs S₀) n}
theorem deactivate (τ : Tools F δ) (v : Floor a t w n d)
    (dim : n = 2*(t.pairs+S₀.card)) (low : S₀.card ≤ d)
    (q : Well t L K) (u : Seat t (pitch a t w d) 0 clocks task y L K)
    (f : Fresh (a.P (radius t)) a.d clocks) (s : Stack.Safe a.d m y.2.2)
    (l : m ≤ w/4+1) :
    Leaving τ a t w n d y L ∧
    Discharged t n S₀ (shadow t L K) (Anchor.finish τ t (pitch a t w d) n y L) := by
  obtain ⟨e,x,c,h,z,g⟩ := departure τ q u (pass_out v f s l) dim v.rank v.rows low
  refine ⟨⟨?_,z⟩,g⟩
  have cost := back_fee τ.pos τ.small v h s l x
  intro k r
  obtain ⟨u,w,b⟩ := c k r
  exact ⟨u,w,b.trans cost⟩

end NR15.Stairs.Gangway

