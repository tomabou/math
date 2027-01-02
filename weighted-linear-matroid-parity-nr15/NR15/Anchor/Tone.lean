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


theorem recast (x : RunAt h i clocks task A w V.dual O D J S book side j g deck E m)
    (l : W.dual.price = V.dual.price) :
    RunAt h i clocks task A w W.dual O D J S book side j g deck E m := by
  have c := x.work.live
  have b := c.config
  have f := b.history
  refine ⟨⟨⟨⟨b.legs,b.stock,?_⟩,c.ready,c.given,c.check,c.sorted,c.margin⟩,
    x.work.chain,x.work.safe⟩,x.tag,x.inner⟩
  exact ⟨f.space,f.build,f.odd,f.uniform,f.legal,f.outside,
    ⟨f.prices.pair,fun j => by rw [l];exact f.prices.solo j⟩,f.real⟩

theorem transfer (x : Settled h i clocks task A w V.dual J S y m (Nested.account w V.dual K S 0))
    (l : W.dual.price = V.dual.price) :
    Settled h i clocks task A w W.dual J S y m (Nested.account w W.dual K S 0) := by
  obtain ⟨I,k₁,k₂,k,O,D,book,side,j,g,e,r,v⟩ := x
  refine ⟨I,k₁,k₂,k,O,D,book,side,j,g,e,recast r l,?_⟩
  unfold Nested.account potential at v ⊢
  omega

theorem renewed (x : Settled h i clocks task A (markedCost t.charge (shadow t b K).marks)
    (shadow t b K).dual J (Port.view t b).live y b.2.2.2
    (Nested.account (markedCost t.charge (shadow t b K).marks) (shadow t b K).dual K
      (Port.view t b).live 0)) :
    let z := trim t b
    Settled h i clocks task A (markedCost t.charge (shadow t z K).marks)
      (shadow t z K).dual J (Port.view t z).live y z.2.2.2
      (Nested.account (markedCost t.charge (shadow t z K).marks) (shadow t z K).dual K
        (Port.view t z).live 0) := by
  apply transfer (V:=shadow t b K) (W:=shadow t (trim t b) K) x
  obtain ⟨f,e,_⟩ := folds t b K
  rw [e];rfl


end NR15.Anchor
