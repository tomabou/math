import NR15.Anchor.Book
import NR15.Anchor.Tint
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

open NR15.Root.Solo NR15.Root.Solo.Relaunch NR15.Root.Solo.Direct NR15.Stairs.Gangway
variable {x out : Storage F}

set_option quotPrecheck false
local notation "V₀" => Ride.shadow t b K
local notation "J₀" => (Port.view t b).chosen
local notation "J₁" => oldMark t.pairs out.2.1
local notation "Z₀" => (Port.view t b).marks
local notation "Z₁" => oldMark t.pairs out.2.2.1
local notation "S₁" => (Port.view t b).live
local notation "b₁" => recover t b out
local notation "fee₀" => markedCost t.charge (Z₀)
local notation "fee₁" => markedCost t.charge (Z₁)

theorem success
    (v : RunAt h 0 clocks task A fee₁ (Port.view t b).dual O D J₁ S
      book side j g out.1.2.1 out.1.2.2 out.2.2.2)
    (e : out.1.1 = liveAt g book side)
    (a : AgreeOn task J₀ J₁ g.shape.hidden)
    (l : Nested.account fee₀ (Port.view t b).dual J₁ S (O.due D) =
      Nested.account fee₀ (Port.view t b).dual K S₁ 0)
    (eq : Z₁ = align J₁ Z₀ (changed J₀ J₁))
    (sub : S ⊆ S₁) (less : S.card + 2 = (S₁).card) (size : S₁ ⊆ S₀) :
    ∃ K₁, Win t V₀ J₀ b₁ K₁ ∧ Seat t h 0 clocks task out.1 b₁ K₁ ∧
      (Port.view t b₁).live.card + 2 = (S₁).card := by
  have price : Nested.account fee₀ (Port.view t b).dual J₁ S (O.due D) = 2*(V₀).amount t.charge :=
    l.trans (account_zero (t:=t) V₀)
  have w := v
  rw [eq] at w
  obtain ⟨K₁,q,match₁,paid⟩ := verdict (V:=V₀) w a price sub
  dsimp only at paid
  change Nested.account (markedCost t.charge (align J₁ Z₀ (changed J₀ J₁))) _ _ _ _ =
    Nested.account (markedCost t.charge (align J₁ Z₀ (changed J₀ J₁))) _ _ _ _ at paid
  erw [← eq] at paid
  have x : Settled h 0 clocks task A fee₁ (Port.view t b).dual J₁ S out.1 out.2.2.2
      (Nested.account fee₁ (Port.view t b).dual K₁ S 0) :=
    ⟨I,inferInstance,inferInstance,k,O,D,book,side,j,g,e,v,paid⟩
  have r₀ := refresh (x:=out) (b:=b) x.crew sub size rfl rfl
  refine ⟨K₁,?_,install x r₀,by rw [r₀];exact less⟩
  change Win t (Ride.shadow t b K) J₀ b₁ K₁
  constructor
  · rw [r₀];exact q
  · rw [r₀];exact (show S.card < (S₁).card by omega)
  · dsimp only;rw [r₀];exact match₁
  · unfold Ride.shadow
    rw [r₀]
    change panel (t:=t) (Port.view t b) K₁ S Z₁ =
      panel (t:=t) (Port.view t b) K₁ S (align K₁ Z₀ (changed J₀ J₁))
    erw [eq,NR15.Flag.Tail.visible _ _ _ _ match₁]


end NR15.Anchor
