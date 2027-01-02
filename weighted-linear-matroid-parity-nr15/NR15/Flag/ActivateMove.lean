import NR15.Flag.Activate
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


theorem activate
    (v : Port.Ready t X S₀ u) (o : Port.Ordered u) (c : Port.Monochrome u)
    (b₀ : strongmono u.1.2.2.1.width S₀ u) (e : w = X.live.card)
    (le : w ≤ a.n*radius t) (gt : cutoff (radius t) < w) :
    let n := u.1.2.2.1.width
    let z := enter a t w u
    Enabled a t w u ∧ Port.view t u.2 = X ∧ n = 2*(t.pairs+S₀.card) ∧
    Floor a t w n z.1 ∧ S₀.card ≤ z.1 ∧ z.2.2.2 = Stack.empty ∧
    ∃ _ : NeZero n, ∃ task : Reprice.Task (Ordinary.Name t.pairs S₀) n,
      Anchor.Seat t (pitch a t w z.1) 0 Ages.fresh task z.2 u.2 X.chosen := by
  let n := u.1.2.2.1.width
  let d := (startAt a t w u).1
  let h := pitch a t w d
  obtain ⟨nz,dim,sub⟩ := admit v
  have ex : S₀.Nonempty :=
    (card_pos.mp ((Nat.zero_le _).trans_lt (gt.trans_eq e))).mono sub
  have site : Site a t w n := ⟨gt,by omega,dim.trans_le (Terrain.length_bound _)⟩
  obtain ⟨q,y,s,r,x⟩ := entry v o c dim site.top site.room.2.1 (Terrain.black a t)
  have floor : Floor a t w n d := site.floor dim r s b₀
  obtain ⟨task,f⟩ := board (clocks:=Ages.fresh) (h:=h) y rfl
  have fresh : Fresh h.P h.d Ages.fresh := fun _ _ => Nat.zero_le _
  obtain ⟨prep,l⟩ := Lift.balance_down f.bare (floor.steps (le_refl _)) fresh ex
    (Nat.zero_le _) (le_refl _)
  rw [Nat.sub_self] at l
  refine ⟨⟨q,floor,prep⟩,x,dim,floor,b₀,fresh_enter ..,nz,task,?_⟩
  dsimp only [Anchor.Seat]
  rw [x]
  exact l

end NR15.Stairs.Gangway

