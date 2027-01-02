import NR15.Anchor.Pivot
import NR15.Tier.LmDay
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

open NR15.Payments
variable {ℓ : ℕ}

theorem victory
    (a : Won h clocks task A t.charge (Port.view t b).dual O D J₀ S₁ j (storage y b) out ℓ)
    (r : Nested.account fee₀ (Port.view t b).dual J₀ S₁ (O.due D) =
      Nested.account fee₀ (Port.view t b).dual K S₁ 0)
    (size : S₁ ⊆ S₀) :
    ∃ task' : Reprice.Task (Ordinary.Name t.pairs S₀) n, ∃ K₁,
      Win t V₀ J₀ b₁ K₁ ∧ Seat t h 0 clocks task' out.1 b₁ K₁ ∧
      (Port.view t b₁).live.card + 2 = (S₁).card ∧ out.1.2.2 = Stack.direct y.2.2 ∧
      ℓ ≤ 2*distance J₀ (Port.view t b₁).chosen + 2*((2*(h.H*h.H))/h.a) := by
  obtain ⟨e,v,D',z,S',init,w,bump,fixed,eq,sub,less,align₁,fee⟩ := a
  have c : out.1.1 = liveAt z out.1.1.2.1 out.1.1.2.2 := Prod.ext init.symm rfl
  obtain ⟨K₁,u₁,u₂,u₃⟩ :=
    success (out:=out) (b:=b) (K:=K) w c fixed (eq.trans r) align₁ sub less size
  exact ⟨_,K₁,u₁,u₂,u₃,bump,fee⟩


end NR15.Anchor
