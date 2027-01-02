import NR15.Anchor.Won
import NR15.Anchor.Link
import NR15.Anchor.Tools
import NR15.Tier.LnDay
import NR15.Ride.Done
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

theorem fail (q : Failed task A t.charge (Port.view t b).dual O D J₀ S₁ g b.2.2.1)
    (r : Nested.account fee₀ (Port.view t b).dual J₀ S₁ (O.due D) =
      Nested.account fee₀ (Port.view t b).dual K S₁ 0)
    (pos : 0 < (S₁).card) : Boundary.Idle t V₀ := by
  obtain ⟨K₁,z,e,_,emp⟩ := q
  have l := paid (V:=V₀) (S:=S₁) (Subset.refl _) z (e.trans (r.trans (account_zero (t:=t) V₀)))
  exact block_transfer (close (V:=V₀) l) ⟨pos,emp⟩

variable {δ₁ : ℝ} {a : Tools F δ₁} {B : ℕ}

def Result (t : Stage F) (h : Pitch) (clocks : Mem ℕ) (n : ℕ) [NeZero n]
    (S₀ : Selection t.rows) (y : Bunch F) (b : Port.Book F) (K : Selection t.pairs)
    (out : Storage F) (ℓ : ℕ) : Prop :=
  ∃ task' : Reprice.Task (Ordinary.Name t.pairs S₀) n, ∃ K₁,
    let V := Ride.shadow t b K
    let z := recover t b out
    Win t V (Port.view t b).chosen z K₁ ∧ Seat t h 0 clocks task' out.1 z K₁ ∧
      (Port.view t z).live.card+2 = (Port.view t b).live.card ∧
      out.1.2.2 = NR15.Payments.Stack.direct y.2.2 ∧
      ℓ ≤ 2*distance (Port.view t b).chosen (Port.view t z).chosen + 2*((2*(h.H*h.H))/h.a)

set_option maxHeartbeats 1700000 in
theorem act (a : Tools F δ₁) (s : Seat t h 0 clocks task y b K)
    (sz : Size h n t.pairs t.rows) (ha : 0 < h.a)
    (c : 4*h.a+14 ≤ B) (u : h.H ≤ B*h.width 0)
    (v : h.H ≤ B*B) (r : h.far 0+2 ≤ B)
    (bound : y.2.2 0 ≤ h.H*h.H/4) (valid : h.Valid)
    (fresh : NR15.Tenure.Fresh h.P h.d clocks) (pos : 0 < (S₁).card) :
    let z := single a t h n y b
    let ℓ := load a t h n y b
    admitted a t h n B y b ∧ ℓ ≤ 2*h.rows ∧
      if z.1 then Result t h clocks n S₀ y b K z.2 ℓ
      else ℓ = 0 ∧ Boundary.Idle t V₀ := by
  have size := s.sub
  obtain ⟨I,k₁,k₂,k,O,D,book,side,j,g,e,q,x⟩ := s
  obtain ⟨p,z,w⟩ := Direct.descend (p:=t.pairs) (ex:=a.ex) (x₄:=storage y b) (w₁:=t.charge) e q rfl
    sz ha c u v r bound valid fresh a.issuer a.hot a.pos a.roof
  refine ⟨p,z,?_⟩
  unfold single load
  split at w
  next h₁ => erw [ite_eq_left h₁];exact victory w x size
  next h₁ => erw [ite_eq_right h₁];exact ⟨w.2.1,fail w.2.2 x pos⟩


end NR15.Anchor
