import NR53.NeedleSkip
import NR53.UncutBoardStep
import NR53.BranchesPaid
import NR53.FixedLogic

/-! An executable test for skipping an idle command. It reads the next instruction, the window and two scalar counters, never the set of required indices. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Phys
open Finset Matrix Skew Skew.Hubs Front Wedge Classical
variable {F : Type} [Field F] {n : ℕ}
  {p s r : Fin n → ℤ} {h h' : Fin n → Pile F} {j i k : Fin n} {L G : Set (Fin n)}
  {a b root : Fin n → Fin n} {A B C : Matrix (Fin n) (Fin n) F} {c : Fin n → F}
  {u v : Fin n → Fin n → F} {x y : Fin n → F}
  {M N : (Fin n → F) →ₗ[F] (Fin n → F)}
variable {U H : Type} {D : Family F (Fin n) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin n)}
  {o : H → Prop} {t : ℕ}
variable [Fintype U] {E : R.Resolution}
variable [DecidableEq F] {z : Cabinet F} {f : Grid F} {b₀ m : ℕ}
namespace Uncut
open Front.Look
variable {v₀ : Held.Frame F} {b₁ : Pocket F} {w : Look R z P}
  {X : Type} {j₀ : ℕ}
open Held.Online Held.Online.Sweep
variable {d e : Held.Offset F} {α : Fin n → Fin n} {g₀ : Fin n → F}
  {v₁ : Held.Frame F} {r₀ : Tops F} {t₀ : ℕ}
open Held.Online.Flex
variable {p₀ u₀ : Mem ℕ} {g₁ : Mem Bool}
open Bands
variable {β : Fin n → Fin n} {slot : Mem ℕ}
open Held.Online.Flex.Mass
open Stages
open Windows.Pending (span)
variable {J : Issuer F} {Q S : Tape F} {l k₀ fee : ℕ}
variable {a₀ : Batch R z P} {i₀ i₁ : ℕ} {q q' : Command F} {g : Mem Bool}
variable {K₀ N₀ T₀ s₀ : ℕ}
open Alarm.Pilot (fetch message)
variable {δ : ℝ}
namespace Timeline
open Alarm
variable {p₁ : Alarm.Relay.Scan F} {c₀ : ℕ}
namespace Track
variable {a₃ : Track F}
variable {g₃ : Device F}
variable {I : Type*} {A₃ : I → Track F} {j₃ k₃ : I → ℕ} {q₃ : I → Tape F} {T : I → ℝ}
variable {L₁ : Finset ℕ}
open Windows.Pending (stamp fixed_stamp)

def usesDesk (z : BoardOne F) :=
  let q := z.1.2
  let m := retag z.2.1.1 q
  !(!(decide (Held.Online.tag q < 4)) && decide (z.2.1.2 = stamp z.1.1 (marker m)))

theorem fixed_usesDesk : Fixed F (usesDesk (F:=F)) := by
  have x := Fixed.var (F:=F) (X:=BoardOne F)
  have q := x.fst.snd
  have b := fixed_retag x.snd.fst.fst q
  have u := fixed_stamp x.fst.fst (fixed_marker b)
  exact ((q.fst.fst.snd.lt (.num 4)).neg.both (x.snd.fst.snd.eq u)).neg

theorem usesDesk_at (a : Track F) (j : ℕ) (b : j < a.pos a.stops) :
    usesDesk (a.delivery j) = true ↔ j ∈ a.required := by
  have p := a.tick_next j
  change a.tickAt (j+1) = stamp a.window (marker (retag (bulks a.tape j) (a.tape j))) at p
  simp only [required,liveCells,liveSet,boundaries,mem_union,mem_filter,mem_range,b,true_and]
  change (!(!(decide (Held.Online.tag (a.tape j) < 4)) && decide (a.tickAt j =
    stamp a.window (marker (retag (bulks a.tape j) (a.tape j)))))) = true ↔ _
  rw [← p]
  by_cases e : Held.Online.tag (a.tape j) < 4 <;> simp [e]

def checked (a : Track F) (δ : ℝ) (j : ℕ) :=
  if j ∈ a.required then a.cell δ j else 1

theorem checked_one (a : Track F) (δ : ℝ) (j : ℕ) : 1 ≤ a.checked δ j := by
  unfold checked
  split
  · exact one_price
  exact le_rfl

/-! The branch and its effect are paid by the same run of the sequential program. On an unchanged desk the base cost is a single constant. -/
theorem check_one (d : 0 < δ) (x : ∀ i, (A₃ i).Sound)
    (u : ∀ i, j₃ i < (A₃ i).pos (A₃ i).stops) :
    Paid F (fun i => (A₃ i).delivery (j₃ i))
      (fun i => (A₃ i).desk (j₃ i+1)) (fun i => (A₃ i).checked δ (j₃ i)) := by
  let V := fun i => (A₃ i).delivery (j₃ i)
  let T := fun i => (A₃ i).checked δ (j₃ i)
  have t : Budget T := fun _ => checked_one ..
  apply Paid.test (p:=fun i => j₃ i ∈ (A₃ i).required) t
  · exact (fixed_usesDesk.paid V t).congr (fun i => by
      apply Bool.eq_iff_iff.mpr
      rw [decide_eq_true_eq];exact usesDesk_at _ _ (u i))
  · let S := {i // j₃ i ∈ (A₃ i).required}
    exact (board_one d (fun i : S => x i.val) (fun i => u i.val)).mono
      (fun i => by
        change (A₃ i.val).cell δ (j₃ i.val) ≤ (A₃ i.val).checked δ (j₃ i.val)
        rw [checked,ite_eq_left i.property])
  let S := {i // j₃ i ∉ (A₃ i).required}
  exact ((Paid.input (F:=F) (a:=fun i : S => V i.val) (T:=fun i => T i.val)).snd).congr
    (fun i => (skip_desk _ (u i.val) i.property).symm)

end Track
end Timeline
end Uncut

end NR53.Phys
