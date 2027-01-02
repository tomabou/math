import NR15.Roll.Profile
import NR15.Root.MdSortEval
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Perch
open NR15.Hull
open NR53 NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Forest
open Matrix Finset Wedge Wedge.Spin Phys Front NR15.Reel NR15.Height
open Branched Branched.Refill NR15.Spur
open NR53.Postorder NR53.Postorder.Split NR53.Contacts.Remap
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
  {n d N H Q b c k l a t q s u v r z x y : ℕ} [NeZero n]
  {i j : Fin n} {V : Fin n → F} {A B K W G : Matrix (Fin n) (Fin n) F}
  {κ : Replace.Packet F} {μ : Fin n → Prop}
  {α : Spin.Structure (Fin n)} {π P σ : Fin n → ℤ} {r₀ : Bool}
  {T : FamilyOut F (Fin n)} {E : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {m : Mem Bool} {Z : List (Fin n)} {D : Postorder.Split.Table} {p₀ : Mem ℕ}
  {ι : Type*} {S : ι → ℝ} {δ : ℝ}
local notation "Γ" => orderTag n κ
local notation "zone" => Old.area n κ
local notation "tip" => Old.pin n κ
local notation "fin" => Runs.tip D
local notation "stamp" => level n κ
local notation "markedAt" => Reel.flagged κ μ
local notation "wt" => lengthAt (Γ)
local notation "costOf" => beginAt (Γ)
local notation "price0" => localAt (Γ) P

open NR15.Handoff
variable {e : Bool} {X : Grid F × Grid F}
  {R : ℕ → Matrix (Fin n) (Fin n) F} {V₀ : ℕ → Grid F × Grid F}


variable {o : Bool} {M : ℕ}


def unsorted (n H b : ℕ) (κ : Replace.Packet F) (m : Mem Bool) (e : Bool) (Y : Grid F) :=
  let y := plan n κ m
  Spur.sweep n n b H κ y (times κ y) e Y

def unsortedBatch (n b H M : ℕ) (κ : Replace.Packet F) (q : ℕ) (e : Bool) :=
  unsorted n H b (packet M κ q) (fun _ => true) e

def stroke (n b H M : ℕ) (κ : Replace.Packet F) (e : Bool) (Y : Grid F) :=
  repeatMotion e M (fun t => unsortedBatch n b H M κ t e) Y

theorem stroke_ok {Y : Grid F} (h : Tree n d N H M κ) (c : b ≤ n) (r : b ≤ H*H)
    (w : Handoff.Table n b K Y) :
    Handoff.Table n b (drive e (Spur.series (Reel.step n κ) κ.1) * K)
      (stroke n b H M κ e Y) := by
  rw [h.assembled]
  unfold stroke
  refine repeat_correct w ?_
  intro t ht A X y
  let g := h.machine t
  exact g.wide_sweep_ok g.labels ⟨Or.inl rfl,c,le_rfl,(min_le_left ..).trans r⟩ y

theorem no_sort (v : Match.Stage n N H M m κ) : Tree n 0 N H M κ := by
  have h := v.laws
  refine ⟨⟨h.ordered,?_⟩,⟨v.active.trans_le v.short,Nat.zero_le _,Nat.zero_le _,
    v.tall,v.cols,v.count⟩,v.active,v.short,v.depth⟩
  intro k e
  exact ⟨h.addr k e,h.pivot k e,h.diag k e,h.inside k e,fun _ _ => by simp⟩

end NR15.Root.Perch
