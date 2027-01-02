import NR15.Anchor.Resolve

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

theorem close (e : Tight A cost₀ V.dual V.chosen V.live K V.live) :
    Same t V (exchange V K V.live) := by
  refine ⟨rfl,?_,rfl,rfl,rfl⟩
  exact (sub_eq_zero.mp e.exactCost).symm

theorem compatible (s : Same t V W) (x : Prepared A t.charge V)
    (p : Completed A W.chosen W.live) : Prepared A t.charge W := by
  have y : Tight A cost₀ V.dual V.chosen V.live W.chosen W.live := by
    refine ⟨p,s.live.symm.subset,sub_eq_zero.mpr ?_⟩
    have c := s.amount.symm
    unfold Snapshot.amount at c
    rw [← s.marks,← s.dual] at c
    exact c
  have f := x.valid.exchange y
  refine ⟨?_,?_,?_,?_⟩
  · unfold Snapshot.valid;rw [← s.marks,← s.dual];exact f
  · rw [← s.live,← s.dual];exact x.coherent
  · rw [← s.dual];exact x.nested
  · rw [← s.nodes,← s.dual];exact x.enough

theorem share (s : Same t V W)
    (x : Settled h i clocks task A cost₀ V.dual J V.live y m (2*V.amount t.charge)) :
    Settled h i clocks task A (markedCost t.charge W.marks) W.dual J W.live y m
      (2*W.amount t.charge) := by
  rw [← s.marks,← s.dual,← s.live,← s.amount]
  exact x

theorem exposed (r : RunAt h i clocks task A cost₀ V.dual O D J V.live book side j
    g deck E m) (x : Nested.account cost₀ V.dual J V.live (O.due D) = 2*V.amount t.charge)
    (a : Prepared A t.charge V) :
    ∃ K, Same t V (exchange V K V.live) ∧ Prepared A t.charge (exchange V K V.live) ∧
      VisibleEq (Branched.layout task) g.shape J K ∧
      Nested.account cost₀ V.dual K V.live 0 = Nested.account cost₀ V.dual J V.live (O.due D) := by
  obtain ⟨K,q,u,v⟩ := tight r x (Subset.refl _)
  have e := close (V:=V) q
  exact ⟨K,e,compatible e a q.basis,u,v⟩


end NR15.Anchor
