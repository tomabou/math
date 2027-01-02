import NR15.Anchor.Link
import NR15.Anchor.BoardStart
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Anchor


open NR53 NR53.Snapshot NR53.Branched NR53.Forest NR15.Digit NR15.Flag NR15.Flag.Tail NR15.Mid
open NR15.Tier.Study (span radius radius_bound)
open Finset NR15.Stairs NR15.Root.Cargo
open NR53.Wedge NR53.Wedge.Spin NR53.Wedge.Spin.Deferred NR53.Wedge.Spin.Deferred.Nested
open NR53.Phase NR53.Substitute.Pool NR15.Boundary NR15.Ride
open scoped Classical symmDiff
variable {F : Type} [Field F] [DecidableEq F] {ι : Type*} {δ : ℝ}
  {t : Stage F} {n d q k j i p r f u : ℕ}
  {V W : t.Snapshot} {X Y Z K J H : Selection t.pairs} {S S₀ : Selection t.rows}
  {b z : Port.Book F} {h : Pitch} {clocks : Mem ℕ} {y : Bunch F} {m : Chart.Marks F}
  {ν : ℤ}
local notation "A" => t.array.matrix
local notation "R" => radius t
local notation "cost₀" => markedCost t.charge V.marks
open NR15.Root.Solo.Relaunch NR15.Payments NR15.Stairs.Gangway
open NR15.Flag.StaticCost NR15.Flag.Lookahead
set_option maxHeartbeats 1800000
set_option maxRecDepth 5000
set_option quotPrecheck false
variable [NeZero n] {task : Reprice.Task (Ordinary.Name t.pairs S₀) n}
  {a : Tools F δ} {x : Mem Bool} {B : ℕ}
local notation "V₀" => shadow t b K
local notation "mask₀" => oldMark t.pairs x

theorem clear_board (u : Settled h (h.d+1) clocks task A cost₀ V.dual Y V.live y m
    (2*V.amount t.charge)) :
    Tight A cost₀ V.dual V.chosen V.live Y V.live := by
  obtain ⟨I,i₀,i₁,k,O,D,book,side,j,g,_,state,account⟩ := u
  obtain ⟨Z,small,visible,_⟩ := tight state account (Subset.refl _)
  have plain := (state.work.chain.bare (by omega)).clear state.work.live.config.stock
  have eq : Y = Z := Finset.ext (fun i => visible i (plain _))
  exact eq.symm ▸ small

theorem healthy (q : Well t b K)
    (u : Settled h (h.d+1) clocks task A (markedCost t.charge (V₀).marks)
      (V₀).dual (mask₀) (V₀).live y b.2.2.2 (2*(V₀).amount t.charge)) :
    Same t (V₀) (Port.view t (insertMark b x)) ∧
      Well t b (mask₀) := by
  have e := clear_board (V:=(V₀)) u
  have r := close (V:=(V₀)) e
  exact ⟨r,compatible r q.prepared e.basis,q.simple⟩

end NR15.Anchor
