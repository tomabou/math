import NR53.ChangeLookActive
import NR53.ChangeLookPassive
import NR53.ChangeBudgetBalance
import NR53.UncutActive

/-! Labels are encoded with a zero spacer. Convert both root and axis bills to physical addresses without losing the two-per-root bound. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Front
open Finset Matrix Skew Skew.Hubs Wedge Classical
variable {F : Type} [Field F] {n : ℕ}
  {p s r : Fin n → ℤ} {h h' : Fin n → Pile F} {j : Fin n} {L : Set (Fin n)}
  {a t : ℕ}
variable {U H : Type} [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
  {E : R.Resolution} {P : H → FamilyOut F (Fin n)}
  {B : Matrix (Fin n) (Fin n) F} {c : Fin n → F}
variable [DecidableEq F] {x : Cabinet F}
namespace Look
variable (w : Look R x P)
variable (v : Look w.peel.hubs (hopBack x) w.peel.parts)

section

include w
open Stages
open Phys Phys.Bands Packing
open Phys.Uncut Phys.Reader.Collect
open Held.Online.Flex.Mass Held.Online.Flex
variable {θ : Mem ℕ} {q : Pocket F} {y : Held.Frame F}

theorem before_labels (z : Phys.Uncut.Labels w.guide.stage.pin θ) :
    (alteredAt (n+1) (owners x) θ).card ≤ w.relabeled.card := by
  have b := owner_labels w.state.root.data
  have e : alteredAt (n+1) (owners x) θ ⊆ w.relabeled.image (fun i => i.val+1) := by
    intro j r
    obtain ⟨l,d⟩ := mem_altered.mp r
    cases j with
    | zero => exact (d (b.zero.trans z.zero.symm)).elim
    | succ j =>
      let i : Fin n := ⟨j,Nat.lt_of_succ_lt_succ l⟩
      refine mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,?_⟩,rfl⟩
      intro h
      exact d ((b.axis i).trans ((congrArg (fun i : Fin n => i.val+1) h).trans (z.axis i).symm))
  exact (card_le_card e).trans card_image_le

theorem after_roots (z : Phys.Uncut.Labels w.guide.stage.pin θ) :
    (switches (n+1) (owners (hopBack x)) θ).card ≤ w.openingRoots.card := by
  have b := owner_labels w.next.root.data
  have e : switches (n+1) (owners (hopBack x)) θ ⊆ w.openingRoots.image (fun i => i.val+1) := by
    intro j r
    obtain ⟨k,l,d,_,rfl⟩ := switch_at r
    cases k with
    | zero => exact (d (b.zero.trans z.zero.symm)).elim
    | succ k =>
      let i : Fin n := ⟨k,Nat.lt_of_succ_lt_succ l⟩
      refine mem_image.mpr ⟨_,w.root_changed i ?_,(z.axis i).symm⟩
      intro h
      exact d ((b.axis i).trans ((congrArg (fun i : Fin n => i.val+1) h).trans (z.axis i).symm))
  exact (card_le_card e).trans card_image_le

def openFuel := amount (n+1) (x.1.1.1.1.1.2+1) (owners x) (bright w) + 2*w.dueSum

include v in
theorem pay_openFuel (d : Denotes x n q) (a : Ordered n x) (y : Held.Frame F) :
    v.openFuel + (alteredAt (n+1) (owners (hopBack x)) (labels (control x y q))).card ≤
      w.openFuel := by
  have b := amount_step (nested_before w d y a) (nested_after w d y a)
    (large_stage w d y a) (side_before w d y) (side_after w d y) (bright_more w v)
  have r := w.after_roots (marks_stage w d y)
  have u := w.pay_roots v
  unfold openFuel
  rw [show (hopBack x).1.1.1.1.1.2 = x.1.1.1.1.1.2 from rfl]
  omega

end

/-! One telescoping bound for all four edit lists. A label change or a shear on the active side is charged at the next state. The last event has a separate linear allowance. -/
section

include w
open Stages
open Phys Phys.Bands Packing
open Phys.Uncut Phys.Reader.Collect
open Held.Online.Flex.Mass Held.Online.Flex
variable {θ : Mem ℕ} {q : Pocket F} {y : Held.Frame F}

def editFuel := w.openFuel + inkCount n x + w.relabeled.card +
  2*w.injected.card + 3*(n*(16*x.1.1.1.1.1.2+16)-w.totalAt) + 4*(n+1)

theorem edit_floor : 4*(n+1) ≤ w.editFuel := Nat.le_add_left ..

theorem edit_ceiling :
    w.editFuel ≤ 80*((x.1.1.1.1.1.2+1)*(n+1)) +
      4*mass n (Phys.Roll.layer x) + inkCount n x := by
  have t : w.relabeled.card ≤ n := by
    simpa only [Fintype.card_fin] using card_le_univ w.relabeled
  have y := w.injected_le
  have d := w.due_sum_bound
  have r := amount_le (g:=bright w) ((owner_labels w.state.root.data).classes R)
    (Nat.succ_le_succ w.state.root.data.bound)
  unfold editFuel openFuel
  have q := Nat.sub_le (n*(16*x.1.1.1.1.1.2+16)) w.totalAt
  linarith only [t,y,d,r,q,Nat.zero_le n,Nat.zero_le x.1.1.1.1.1.2,
    Nat.zero_le (x.1.1.1.1.1.2*n)]

include v in
theorem pay_edits (d : Denotes x n q) (a : Ordered n x) (y : Held.Frame F) :
    (alteredAt (n+1) (owners x) (labels (control x y q))).card +
    (alteredAt (n+1) (owners (hopBack x)) (labels (control x y q))).card +
    w.injected.card + w.ejected.card + v.editFuel ≤ w.editFuel := by
  have p := w.pay_labels v a
  have a₁ := w.pay_injected v a
  have a₂ := w.before_labels (marks_stage w d y)
  have u := w.pay_openFuel v d a y
  have k := w.stock_balance
  have l := v.total_bound
  unfold editFuel
  rw [show (hopBack x).1.1.1.1.1.2 = x.1.1.1.1.1.2 from rfl] at l ⊢
  omega

end

end Look

end NR53.Front
