import NR15.Tier.NbDay
import NR15.Root.MdPopLanding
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


theorem selection_bound
    (pos : 0 < V.live.card) (size : V.live.card ≤ w₀)
    (st : Lookahead.Stable X J Y)
    (stop : Lookahead.count X Y V.marks ≤ f * max (R * cap R w₀ * q) (Lookahead.count X J V.marks)) :
    let U := select (R * cap R w₀ * q) X J V.marks
    Ages.Amount.Count R V.live.card f (candidates X Y V.marks).card
      (distance V.marks (align Y V.marks U)) q := by
  have r : Tail.side R w₀ ≤ Tail.side R V.live.card :=
    Nat.add_le_add_right (Nat.div_le_div_left size pos) _
  have u : cap R w₀ ≤ cap R V.live.card := Nat.mul_le_mul r r
  exact Ages.Amount.Count.partial ((st.guarded stop).trans
    (Nat.mul_le_mul_left _ (max_le_max (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ u)) le_rfl)))

theorem adjustment
    (st : Lookahead.Stable X J Y)
    (good : T₀ < Lookahead.count X J Z) :
    T₀ ≤ distance Z (align Y Z (select T₀ X J Z)) := by
  rw [st.observed,ite_eq_left good]
  exact good.le

variable {K₀ : Selection t.pairs}

theorem observed_after
    (well : Well t b K)
    (ok : Prepared A t.charge (Tail.exchange (shadow t b K) K₀ (shadow t b K).live))
    (read : Y ∩ H = K₀ ∩ H)
    (z : oldMark t.pairs out.2.2.1 = align Y (shadow t b K).marks H) :
    let u := afterOpen b out
    let W := Tail.exchange (shadow t b K) K₀ (shadow t b K).live
    shadow t u K₀ = Tail.observed W H ∧ Well t u K₀ := by
  have r : shadow t (afterOpen b out) K₀ =
      Tail.observed (Tail.exchange (shadow t b K) K₀ (shadow t b K).live) H := by
    have h := z.trans (Tail.visible _ _ _ _ read)
    unfold Tail.observed Tail.exchange
    dsimp only
    rw [← h]
    rfl
  exact ⟨r,by
    constructor
    · erw [r]
      exact Ride.observe ok _
    exact well.simple⟩

end NR15.Anchor
