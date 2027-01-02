import NR15.Tier.NbDay
import NR15.Tier.NdDay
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

variable {g₁ : Part F n} {solver : Tools F δ}
local notation "U₀" => shadow t b K
local notation "X₀" => (Snapshot.chosen (Port.view t b))
local notation "Z₀" => (Snapshot.marks (Port.view t b))
local notation "S₁" => (Snapshot.live (Port.view t b))
local notation "c₀" => markedCost t.charge (Z₀)
local notation "D₀" => (Snapshot.dual (Port.view t b))

local notation "h₀" => Terrain.pitch a t w₀ d
local notation "T₁" => a.target (radius t) w₀ ℓ
local notation "B₁" => Terrain.bid a t w₀
local notation "P₁" => a.P (radius t)
local notation "x₄" => choice y y₀ b
local notation "Y₀" => oldMark t.pairs y₀
local notation "J₁" => oldMark t.pairs j₁
local notation "k₁" => 2*distance (Snapshot.chosen (Port.view t b)) (oldMark t.pairs y₀)
local notation "L₂" => Pop.totalCost (Terrain.pitch a t w₀ d) i
  (distance (Snapshot.chosen (Port.view t b)) (oldMark t.pairs y₀))


theorem inspectable
    (floor : Floor a t w₀ n d)
    (above : i < a.d) (reach : i+1 ≤ ℓ+a.D)
    (small : distance X₀ Y₀ ≤ a.upper R)
    (stable : Lookahead.Stable X₀ J₁ Y₀)
    (hot : (T₁) < eligible t.pairs b.1.1 j₁ b.2.2.1) :
    Restore.Conditions (h₀) n t.pairs i (B₁) := by
  rw [eligible_eq] at hot
  have e : (T₁) ≤ Lookahead.count X₀ J₁ Z₀ := hot.le
  exact floor.restore above
    (floor.congested ((e.trans stable.count_le).trans Lookahead.within) small reach)

theorem minimum (floor : Floor a t w₀ n d) (i : ℕ) :
    StaticCost.Shape (h₀).N (h₀).H ((h₀).width (i+1)) ∧ t.pairs ≤ (h₀).N := by
  have v := floor.limit (d:=d) (i+1)
  exact ⟨⟨v.active.trans_le v.small,by dsimp only [Terrain.pitch];have := v.room;omega,v.active⟩,floor.names_le⟩

theorem passage_room (u : h.Valid) (alive : NR15.Tenure.Fresh h.P h.d clocks)
    (above : i < h.d) : h.time clocks (i+1) + 2*h.span i ≤ h.height (i+1) := by
  have x := u.lapse (i:=i+1) alive above
  have y := u.next i
  unfold Pitch.span
  omega

theorem slept :
    Restore.effort h t.pairs i T₀ b.1.1 j₁ b.2.2.1 =
      if T₀ < Lookahead.count X₀ J₁ Z₀ then h.P^i else 0 := by
  rw [Restore.effort,eligible_eq]; rfl

end NR15.Anchor
