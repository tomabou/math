import NR15.Root.HiSignalGate
import NR15.Root.HiStatic
import NR15.Root.HiDuration
import NR15.Cedar.Result
import NR15.Crest.Reset

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.High
open NR53 NR53.Branched Finset NR15.Tier NR15.Tier.Market NR15.Digit NR15.Flag.Aux.Epoch
open scoped Classical

namespace Glide
open NR15.Flag NR53.Forest NR53.Phys NR53.Phys.Uncut
variable {F : Type} [Field F] [DecidableEq F]
  {t : Stage F} {x : Digit.Frame F} {s : Search.Labels} {K W : Grid F} {p : Mouth.Scale}
  {j c b : ℕ} {δ : ℝ} {v : Body F}
local notation "Z" => Station.freshen t x
local notation "U" => Station.gridAt t x
local notation "A" => t.array.matrix
local notation "S" => Snapshot.live (t.read x)
local notation "D" => Snapshot.dual (t.read x)
local notation "B" => Snapshot.chosen (t.read x)
local notation "L" => markedCost t.charge (Snapshot.marks (t.read x))


structure Stable (t : Stage F) (x : Digit.Frame F) : Prop where
  dim : Digit.width (Station.freshen t x) = Digit.width x
  rows : Digit.height (Station.freshen t x) = Digit.height x
  by_price : Situated t (Station.freshen t x)
  by_mass : Logbook.MeasuredBy (Digit.width x) (Branched.start (warehouse x) 0)
    (Branched.start (warehouse (Station.freshen t x)) 0)

set_option maxHeartbeats 1500000 in
theorem stable (a : Renew.Allowed t x x.1.1) (p : Situated t x) : Stable t x := by
  let _ := Crest.width_pos a.initial
  have e : (warehouse x).1.1.1.1.1 = Digit.width x := rfl
  have m : Masks x.1.1 B S := Renew.masks t x.1.1
  have q : Tight A L D B S B S := a.changes
  obtain ⟨_,_,_,_,v⟩ := Logbook.source a.initial.full m q e
  exact ⟨v.dimensions.1,v.dimensions.2,
    Logbook.dispatch_local a.initial.full a.initial.ordered m q e p,
    Logbook.stationary_measure a.initial.full a.initial.ordered m q e a.sums⟩

theorem stable_legal (a : Renew.Allowed t x x.1.1) :
    Cedar.Canonical (warehouse Z) ∧ Cedar.Unique (warehouse Z) := by
  have m : Masks x.1.1 B S := Renew.masks t x.1.1
  have q : Tight A L D B S B S := a.changes
  exact ⟨Cedar.renewed a.initial.full a.initial.ordered m q,
    Cedar.unique_renewed a.initial.full a.initial.ordered m q⟩

end Glide
end NR15.Root.High
