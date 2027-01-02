import NR15.Anchor.Tone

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


/-- The book keeps the displayed selection. The hidden completion K occurs only
in the proof of the last equality. -/
def Seat (t : Stage F) (h : Pitch) (i : ℕ) (clocks : Mem ℕ) {S₀ : Selection t.rows}
    {n : ℕ} [NeZero n] (task : Reprice.Task (Ordinary.Name t.pairs S₀) n)
    (y : Bunch F) (b : Port.Book F) (K : Selection t.pairs) :=
  let V := Port.view t b
  Settled h i clocks task t.array.matrix (markedCost t.charge V.marks) V.dual V.chosen V.live
    y b.2.2.2 (Nested.account (markedCost t.charge V.marks) V.dual K V.live 0)


variable [NeZero n] {task : Reprice.Task (Ordinary.Name t.pairs S₀) n}

theorem Seat.trimmed (s : Seat t h i clocks task y b K) :
    Seat t h i clocks task y (trim t b) K := renewed (t:=t) (b:=b) (K:=K) s

theorem Seat.sub (s : Seat t h i clocks task y b K) : (Port.view t b).live ⊆ S₀ := by
  obtain ⟨I,i₁,i₂,k,O,D,book,side,j,g,e,x,_⟩ := s
  exact x.work.live.config.legs.sub

theorem account_zero (V : t.Snapshot) :
    Nested.account (markedCost t.charge V.marks) V.dual V.chosen V.live 0 =
      2*V.amount t.charge := by unfold Nested.account Snapshot.amount;exact add_zero _

theorem Seat.balance (s : Seat t h i clocks task y b K) :
    let V := shadow t b K
    Settled h i clocks task A (markedCost t.charge V.marks) V.dual (Port.view t b).chosen V.live
      y b.2.2.2 (2*V.amount t.charge) := by
  dsimp only
  rw [← account_zero (t:=t) (shadow t b K)]
  exact s

theorem Seat.replace (s : Seat t h i clocks task y b K)
    (e : (shadow t b K).amount t.charge = (shadow t b J).amount t.charge) :
    Seat t h i clocks task y b J := by
  have x := s.balance
  dsimp only at x
  rw [e,← account_zero (t:=t) (shadow t b J)] at x
  exact x


end NR15.Anchor
