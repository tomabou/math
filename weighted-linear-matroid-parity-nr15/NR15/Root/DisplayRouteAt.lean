import NR15.Root.DisplayRoute
import NR15.Root.DisplayHit

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Display
open NR53 NR15.Run NR15.Root.Hollow NR15.Root.Fieldwork Finset NR15.Root.Flag
open NR15.Root.Index (Job)
open NR15.Root.DNS NR15.Root.DNS.Spine NR15.Root.DNS.RangeCheck NR15.DP NR53.Skew Matrix Module Schur
open Hall Pipe
variable {F I : Type} [Field F] [DecidableEq F] [Fintype I] [DecidableEq I]
  {ι : I → ℕ} {χ : I → Bool} {W S U : Finset I} {K : Matrix I I F}
  {x y : I} {f : I → F} {h : I → I} {ρ : I → ℕ} {u : Flag.Note I F}
  {L N : Flag.Sequence I F} {A : Wires.Result F} {e : ℕ → Role I F}
  {B C : Gate.Board} {D : Port.Factors F} {z z' : Carrier.Notes F}
  {R V T H J E P : Finset ℕ} {i j k l m n a t b : ℕ} {r g : ℕ → ℕ}
open Carrier
variable {α β : Bool}  {p q Z : ℕ}

variable {Y : Cards F} {s : Stack} {G : Lamps} {X₀ : Rotor F}

@[simp] theorem route_extent : Gate.extent (steer X₀) = X₀.2.1.1 := rfl
@[simp] theorem route_sources : Gate.sources (steer X₀) = Gate.sources X₀.1.1.1 := rfl
theorem in_steer : i ∈ Gate.rows (steer X₀) ↔ i < X₀.2.1.1 ∧ hold X₀ i = true := by
  rw [Gate.row,route_extent]
  refine and_congr_right fun h => ?_
  exact iff_of_eq (congrArg (fun x => x = true) (tab_in false (hold X₀) h))

theorem ticked : change X₀ i = true ↔ i < X₀.2.1.1 ∧ turn X₀ i = true := by
  unfold change
  by_cases e : i < X₀.2.1.1
  · rw [tab_in _ _ e,and_iff_right e]
  rw [tab_out _ _ (le_of_not_gt e)]; simp [e]

theorem route_place (v : i ∈ Gate.rows (steer X₀)) :
    (steer X₀).2.2 i = nextAt X₀ i := tab_in _ _ (in_steer.mp v).1

theorem route_names (v : i ∈ Gate.rows (steer X₀)) :
    Gate.outgoing (steer X₀) i = Gate.outgoing X₀.1.1.1 i ∧
    Gate.hue (steer X₀) i = Gate.hue X₀.1.1.1 i ∧
    Gate.family (steer X₀) i = Gate.family X₀.1.1.1 i ∧
    Gate.born (steer X₀) i = Gate.born X₀.1.1.1 i ∧
    Gate.expiry (steer X₀) i = X₀.2.1.2.2 := by
  simp only [Gate.outgoing,Gate.hue,Gate.family,Gate.born,Gate.expiry,route_place v,
    nextAt,Gate.place,and_self]

theorem route_in (v : i ∈ Gate.rows (steer X₀)) :
    ((steer X₀).2.2 i).1.1 =
      if turn X₀ i then changeAt X₀ i else (X₀.1.1.1.2.2 i).1.1 := by
  rw [route_place v]
  rfl

theorem route_tag (v : i ∈ Gate.rows (steer X₀)) :
    kind (record X₀) i = kind X₀.1.1.2 i ∧
    key (record X₀) i = key X₀.1.1.2 i ∧
    reprAt (record X₀) i = reprAt X₀.1.1.2 i ∧
    blockAt (record X₀) i = blockAt X₀.1.1.2 i := by
  simp only [kind,key,reprAt,blockAt,record,tab_in _ _ (in_steer.mp v).1,cardAt]
  split <;> simp

end NR15.Root.Display
