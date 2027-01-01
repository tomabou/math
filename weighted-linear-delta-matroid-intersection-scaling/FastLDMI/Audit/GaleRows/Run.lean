import FastLDMI.Audit.GaleRows.Display
import FastLDMI.Gale.Run

/-! The returned ordered sites, residue and time of the actual recursive call. -/

namespace FastLDMI.Audit.GaleRows
open LDMI MM Steps
noncomputable section

variable {V K : Type} [DecidableEq V] [Field K]

open Arms Arms.Dag
variable [Fintype V] [DecidableEq K]
  (d : Axis V) (l r : List V) (h : V → V) (B : Matrix V V K) (s : Finset V) (f : V → K)
  (x : Page V K) {P : List (Site V K)} {t : Finset V} {m : ℕ}

def finish (A : Matrix V V K) (u : Measured (Gale.Sheet V K))
    (L : List (Site V K)) (R : Finset V) (time : ℕ) : Prop :=
  ∃ k, Gale.Arrange A u.result.F L k ∧ R = u.result.rest ∧
    time = u.time + k + steps [.read,.read,.read,.read,.read,.read,.write,.write,.write,.jump,
      .read,.read,.read,.jump,.read,.write,.write]

theorem run_iff :
    finish B (display d l r s ⟨h,B,f⟩ x) P t m ↔ Gale.Run d l r h B s f P t m := by
  rw [display_eq]
  constructor
  · rintro ⟨k,a,rfl,rfl⟩
    exact .run a
  intro a
  cases a with
  | run b => exact ⟨_,b,rfl,rfl⟩

theorem traced_iff {H : Finset V} (w : Gale.SetUp h B s f H l r) :
    finish B (traced d l r s ⟨h,B,f⟩ x) P t m ↔ Gale.Run d l r h B s f P t m := by
  rw [traced_eq d l r s ⟨h,B,f⟩ x w,← display_eq d l r s ⟨h,B,f⟩ x]
  exact run_iff d l r h B s f x

theorem bounded {H : Finset V} (w : Gale.SetUp h B s f H l r)
    (a : finish B (traced d l r s ⟨h,B,f⟩ x) P t m) :
    Gale.MapOK h B s f P t ∧ m ≤ 55000*(d.len+1)*(r.length+1) :=
  ((traced_iff d l r h B s f x w).mp a).correct w

end
end FastLDMI.Audit.GaleRows
