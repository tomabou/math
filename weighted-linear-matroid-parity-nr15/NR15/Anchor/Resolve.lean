import NR15.Split.Settled
import NR15.Ride.Consume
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

theorem witness (x : RunAt h i clocks task A w V.dual O D J S book side j g deck E m) :
    ∃ K, Completed A K S ∧ Nested.account w V.dual K S 0 = Nested.account w V.dual J S (O.due D)
      ∧ VisibleEq (Branched.layout task) g.shape J K := by
  have e := x.work.live.config
  obtain ⟨K,z,v,y,_⟩ := History.correct (a:=(Branched.layout task).restrict e.legs.sub) (O.historic e.stock) e.history
  exact ⟨K,z,v,y⟩

theorem paid (sub : S ⊆ V.live) (k : Completed A K S)
    (e : Nested.account cost₀ V.dual K S 0 = 2*V.amount t.charge) :
    Tight A cost₀ V.dual V.chosen V.live K S := by
  unfold Nested.account Snapshot.amount at e
  rw [add_zero] at e
  exact ⟨k,sub,sub_eq_zero.mpr (mul_left_cancel₀ (by decide : (2:ℤ) ≠ 0) e)⟩

theorem tight (x : RunAt h i clocks task A cost₀ V.dual O D J S book side j g deck E m)
    (eq : Nested.account cost₀ V.dual J S (O.due D) = 2*V.amount t.charge)
    (sub : S ⊆ V.live) :
    ∃ K, Tight A cost₀ V.dual V.chosen V.live K S ∧ VisibleEq (Branched.layout task) g.shape J K ∧
      Nested.account cost₀ V.dual K S 0 = Nested.account cost₀ V.dual J S (O.due D) := by
  obtain ⟨K,z,v,y⟩ := witness x
  exact ⟨K,paid sub z (v.trans eq),y,v⟩


end NR15.Anchor
