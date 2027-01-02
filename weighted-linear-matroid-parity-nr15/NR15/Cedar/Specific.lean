import NR15.Cedar.Distinct
import NR15.Cedar.Station
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Cedar

open NR53 NR53.Front NR53.Phys NR53.Phys.Reader NR53.Phys.Reader.Collect NR53.Branched
open NR53.Branched.Refill NR53.Branched.Restart NR53.Wedge NR53.Repair.Actual Old NR15.Canopy
open NR53.Wedge.Spin NR15.Vote
open scoped Classical symmDiff
variable {F : Type} [Field F] [DecidableEq F] {n m d o b r p h : ℕ}
  {A : Mat F r p} {w : Fin p → ℤ} {J K : Selection p}
  {S T : Selection r} {L : Prices r h}
  {τ : Reprice.Task (Ordinary.Name p S) n}
  {i j k : Fin n} {x : Tableau F}
  {t : Replace.Packet F} {π s q : Fin n → ℤ}
  {P₀ : FamilyOut F (Fin n)}
  {A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {α : Spin.Structure (Fin n)}
  {l u : Ordinary.Answer} {v : Addr}
  {z : Depot F} {d₀ : Packing.IndexStack F} {a : Layout p S n}
  {c : Mem F} {e : Fin m ↪ Fin n}
  {y : Refill.File F} {pack : Package F}
variable {R : Restart.Request F} {ν : Reprice.Task (Ordinary.Name p S) m}

set_option maxHeartbeats 1100000 in
theorem dist_station
    (z₀ : Placed ν a e (copy R).1 (copy R).2.1 (copy R).2.2)
    (arc : Archived a α q R.2.1 true R.2.2)
    (u₀ : ∀ [NeZero n], Distinct n R.2.2) :
    ∀ [NeZero (refresh R).1.width], Distinct (refresh R).1.width (refresh R).1.tape := by
  intro w
  let x := (copy R).1
  let y := (refresh R).1
  have r : y.width = m := z₀.assigned.size
  have f : Crop.Slots e (orderTag n R.2.2) (orderTag m y.tape) := z₀.assigned.slots
  have g := z₀.maps.includes arc.sites
  obtain ⟨_,_,_,p₀,_⟩ := arc.stored
  have v := p₀.taped.span
  rw [Nat.zero_add,← arc.length] at v
  have u : ∀ k < R.2.2.1, Old.area n R.2.2 k ⊆ Set.range e :=
    fun k d i a => g (v.inside k (Nat.zero_le _) d i a)
  have d₀ := legal p₀ arc.length
  haveI : NeZero m := ⟨fun g => w.out (r.trans g)⟩
  haveI : NeZero n := ⟨fun g => Nat.ne_of_gt (e 0).isLt.pos g⟩
  change Distinct y.width y.tape
  rw [r]
  exact Distinct.crop u₀ d₀ f u


end NR15.Cedar
