import NR15.Anchor.Costs
import NR15.Anchor.Resolve
import NR15.Split.Masked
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

theorem overlap (a : AgreeOn task X J g.shape.hidden)
    (v : VisibleEq (Branched.layout task) g.shape J K) :
    J ∩ changed X J = K ∩ changed X J := by
  ext l
  simp only [mem_inter]
  by_cases u : (Branched.layout task).leg (l,false) ∈ g.shape.hidden
  · have e := a l u
    simp [NR15.Flag.Tail.changed,e]
  · exact and_congr_left' (v l u)

theorem verdict (s : RunAt h i clocks task A
    (markedCost t.charge (align J V.marks (changed X J))) V.dual O D J S book side j g deck E m)
    (a : AgreeOn task X J g.shape.hidden)
    (price : Nested.account cost₀ V.dual J S (O.due D) = 2*V.amount t.charge)
    (sub : S ⊆ V.live) :
    ∃ K, Tight A cost₀ V.dual V.chosen V.live K S ∧ J ∩ changed X J = K ∩ changed X J ∧
      let w₁ := markedCost t.charge (align J V.marks (changed X J))
      Nested.account w₁ V.dual J S (O.due D) = Nested.account w₁ V.dual K S 0 := by
  obtain ⟨K,z,e,v⟩ := witness (V:=V) s
  have b := overlap (g:=g) a v
  have r := (repaint (c:=t.charge) (D:=V.dual) (T:=S) (ν:=O.due D) (Z₀:=V.marks) b).mp e.symm
  exact ⟨K,paid sub z (r.symm.trans price),b,e.symm⟩


end NR15.Anchor
