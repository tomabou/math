import NR53.BandsWalk
import NR53.ThinShift

/-! The initial signed chart satisfies the ordered stack invariant and contains no recorded internal frame. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched
open Finset Matrix Skew Skew.Hubs Wedge Front
variable {F : Type} [Field F] {r p h n : ℕ} {A : Mat F r p} {J K : Selection p}
  {S T : Selection r} {w : Fin p → ℤ} {L L' : Prices r h}
  {U H : Type} [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin n)} {f : Fin n → Prop} {m : Fin n → Fin n}
  {g : ↥S → Fin n} {i j : ↥S} {M : ℕ}
variable [DecidableEq F] {live : Mem Bool}
open Phys
variable {τ : Reprice.Task (Ordinary.Name p S) n}
  {C : Matrix (Fin n) (Fin n) F} {s : Fin n → ℤ}
open scoped symmDiff
variable {V Y : Selection p} {Z : Selection r} {x : Fin n}
variable {a : Layout p S n} {π : Fin n → ℤ}
open Ordinary
variable {l : Answer} {o : Switch}
open Phase
variable {d : ℕ} {side : Fin n → Bool}
variable {N : Family F (Fin n) (Name p S)} {B : Hubs N (Name p S)}
  {e : LocalAxes J S ≃ Fin r} {place : End p S → Fin n}
  {y : Ordinary.Key F} {b : Mem ℕ} {Y : Mat F r p}

def anchored (z : Depot F) := Bands.Ordered z.1.1.1.1.1 (start z 0)

theorem anchor_seed (q : SignedChart Y e w L B place f y.1) : anchored (seed y) := by
  rw [anchored,show (seed y).1.1.1.1.1 = n from q.layout.length]
  exact Bands.initial q.layout q.toPhysical.old_tags (fun _ => rfl)

theorem anchor_init {x : Launch.Task F} {c : Fin x.1.pairs → ℤ} (a : Launch.Starts x c) :
    anchored (fieldAt x).1 := by
  obtain ⟨f,t⟩ := Legs.correct (Launch.data x) (Launch.start x).dual a.pos (fun i => rfl) a.weak
  have h := (Legs.initial_correct (Launch.data x) (Launch.start x).dual a.pos (fun i => rfl) a.weak).1
  let s := Legs.solved (Launch.data x)
  have valid : Valid s := (same_completed f.plane _ _).mpr h.basis
  obtain ⟨o⟩ := valid.order
  have p := Order.physical s.1 o valid
  let u := (Legs.beginTable (Launch.data x)).2.1
  let v := (Legs.beginTable (Launch.data x)).2.2
  have w := signed_price (x:=(post s u v).1) f t h p o.place.surjective (o.flat _).input (o.pivot_cost u v)
  exact anchor_seed (y:=post s u v) w

end NR53.Branched
