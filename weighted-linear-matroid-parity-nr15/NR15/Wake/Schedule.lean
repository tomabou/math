import NR15.Wake.Story
import NR15.Jet.Table
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Jet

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
open NR15.Bay NR53.Repair.Actual.Forest NR53.Phys.Uncut
variable {x : Attempt F c} {Y : Type} {a : I → Y} {T : I → ℝ} {E : I → ℕ}
  {X : I → Attempt F c} {A : ∀ i, Return δ k (X i)}
variable (r : ∀ i, Fits (A i) (T i) (E i))
include r

theorem record (p : 0 < δ) {Y : I → Mem ℕ} {U : I → ℕ}
    (f : ∀ i, Bay.Proof (A i) (Y i) (U i))
    (h : ∀ i, (A i).T + (A i).q.k * (wide₁ (X i):ℝ) ≤ T i) :
    Paced F (instanceIn X) Y T E := by
  have w := combined r p
  have s := w.fst.fst.fst.snd.snd
  have y := (s.fst.fst.pair (s.snd.fst.snd.pair w.snd.fst)).pair w.snd.snd
  have g := y.seq (((loaded (fun i => (A i).q)).mono (fun i => (r i).reading)).cap
    (fun i => (r i).time))
  have b := w.fst.fst.snd.fst.snd
  have z := s.fst.fst.fst
  have a := (z.pair g.fst).thenPaid (Journal.pay_levels _ (budget r)
    (fun i => (Nat.cast_le.mpr (room_low _)).trans (r i).space))
  have l : Paced F (instanceIn X) (fun i => (A i).q.lowStart) T E :=
    a.congr (fun i => ((A i).q.seen.levels _).symm)
  have t := ((b.snd.pair b.fst).pair g).pair (z.pair l)
  exact (t.thenPaid (((Flake.pay_noted_run p).paid (fun i => (f i).tick)).mono h)).snd

end NR15.Jet
