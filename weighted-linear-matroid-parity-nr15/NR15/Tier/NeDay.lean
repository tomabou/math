import NR15.Tier.NcDay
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


open NR15.Flag.Macro.Migrate
open NR53.Wedge.Spin.Deferred.Ledger NR53.Branched.Rescan.Period NR15.Root.Mid NR15.Root
variable {I : Type} [Fintype I] [DecidableEq I] [NeZero n]
  {task : Reprice.Task (Ordinary.Name t.pairs S₀) n}
  {O : Parent F I n k (mates (Branched.layout task))} {D : I → Act F n}
  {book : Binder F} {side : EntryData F} {E : Mem ℕ} {deck : Deck F}
  {g : Part F n} {w : Fin t.pairs → ℤ}


open NR15.Flag.Lookahead NR15.Root.Solo NR15.Root.Solo.Relaunch NR15.Tune
open NR15.Tenure NR15.Marks NR15.Terrain
variable {a : Design} {ℓ w₀ j₀ T₀ k₀ L₁ B₀ : ℕ} {gate : Set (Fin n) → Prop}
    {clocks₁ : Mem ℕ} {x₀ y₀ j₁ : Mem Bool} {out : Direct.Storage F}

variable {g₁ : Part F n} {solver : Tools F δ}
local notation "U₀" => shadow t b K
local notation "X₀" => (Snapshot.chosen (Port.view t b))
local notation "Z₀" => (Snapshot.marks (Port.view t b))
local notation "S₁" => (Snapshot.live (Port.view t b))
local notation "c₀" => markedCost t.charge (Z₀)
local notation "D₀" => (Snapshot.dual (Port.view t b))


def Progress (h : Pitch) (i : ℕ) (clocks₁ : Mem ℕ)
    (task : Reprice.Task (Ordinary.Name t.pairs S₀) n)
    (b : Port.Book F) (K J Y : Selection t.pairs) (out : Direct.Storage F) (f T q : ℕ) :=
  let z := afterOpen b out
  let V := shadow t b K
  (Port.view t z).chosen = Y ∧
  (T < Lookahead.count (Port.view t b).chosen J V.marks →
    T ≤ distance V.marks (Port.view t z).marks) ∧
  ∃ K₁ W H, Ages.Opened t f V (Port.view t b).chosen Y W H q ∧
    shadow t z K₁ = Tail.observed W H ∧ Well t z K₁ ∧
    Seat t h i clocks₁ task out.1 z K₁

set_option maxHeartbeats 1250000 in
theorem opening_result
    (well : Well t b K)
    (r : RunAt h i clocks task A c₀ D₀ O D Y S₁ book side j g deck E m)
    (value : Nested.account c₀ D₀ Y S₁ (O.due D) = 2*(U₀).amount t.charge)
    (prev : Lookahead.Visible (Branched.layout task) g.shape X₀ J)
    (stable : Lookahead.Stable X₀ J Y)
    (pos : 0 < (S₁).card) (size : (S₁).card ≤ w₀)
    (stop : Lookahead.count X₀ Y Z₀ ≤ f * max (R*cap R w₀*q) (Lookahead.count X₀ J Z₀))
    (mx : oldMark t.pairs out.2.1 = Y)
    (z : oldMark t.pairs out.2.2.1 = align Y Z₀ (select (R*cap R w₀*q) X₀ J Z₀))
    (init : out.1.1 = liveAt g₁ book side)
    (sr : RunAt h i clocks₁ task A (markedCost t.charge (oldMark t.pairs out.2.2.1))
      D₀ O D Y S₁ book side j g₁ out.1.2.1 out.1.2.2 out.2.2.2) :
    Progress (t:=t) h i clocks₁ task b K J Y out f (R*cap R w₀*q) q := by
  obtain ⟨K₁,s,p,read,pay⟩ := revealed (V:=U₀) (T₀:=R*cap R w₀*q) r value well.prepared prev
  obtain ⟨new,ok⟩ := observed_after (Y:=Y) well p read z
  let H := select (R*cap R w₀*q) X₀ J Z₀
  have dv : distance (U₀).marks (Tail.observed (Tail.exchange U₀ K₁ S₁) H).marks =
      distance Z₀ (align Y Z₀ H) :=
    congrArg (distance (Z₀)) (Tail.visible _ _ _ _ read).symm
  refine ⟨mx,?_,K₁,_,_,⟨s,p,read,?_⟩,new,ok,?_⟩
  · intro hot
    change _ ≤ distance Z₀ (oldMark t.pairs out.2.2.1)
    rw [z]
    exact adjustment stable hot
  · erw [dv]
    exact selection_bound (V:=U₀) pos size stable stop
  unfold Seat
  dsimp only
  rw [view_afterOpen mx rfl]
  refine ⟨I,inferInstance,inferInstance,k,O,D,book,side,j,g₁,init,sr,?_⟩
  change Nested.account (markedCost t.charge (oldMark t.pairs out.2.2.1)) D₀ Y S₁ (O.due D) =
    Nested.account (markedCost t.charge (oldMark t.pairs out.2.2.1)) D₀ K₁ S₁ 0
  rw [z]
  exact pay

end NR15.Anchor
