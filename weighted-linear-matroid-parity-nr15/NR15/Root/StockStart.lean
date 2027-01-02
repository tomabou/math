import NR15.Root.StockPatch

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Board
open NR53 NR15.Run Finset NR15.Root.Flag
open NR15.Root.Index (Job)
open NR15.Root.Fieldwork
open NR53.Wedge
open NR15.Root.DNS NR15.Root.DNS.Spine NR15.Root.DNS.RangeCheck NR15.DP NR53.Skew Matrix Module Schur
variable {F I J : Type} [Field F] [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  {Y : J → Type} [∀ i, Fintype (Y i)] [∀ i, DecidableEq (Y i)]
  {a b c o : ∀ i, Y i} {rank : ∀ i, Y i → ℕ} {i j : J} {k : I} {X : Finset J} {Z U W : Finset I}
  {M : Matrix (Plain I Y) (Plain I Y) F}
  {K B : Matrix (Axis I Y) (Axis I Y) F} {χ : Axis I Y → Bool}
  {S T Q D E G : Finset (Axis I Y)} {x y z : Axis I Y} {h p : Axis I Y → Axis I Y}
open Vault
variable [DecidableEq F] {γ : Plain I Y → Bool} {id : Plain I Y → ℕ}
    {v : Port.View F} {y₀ : Port.Answer} {s t : Stack} {l n m : ℕ}
    {D₀ : Port.Factors F} {A L : Grid F} {ε : ℝ}

open Port

def firstRows (v : View F) :=
  unfoldRows (listBelow (black v)) (listBelow (total v)) (Port.row v)

def startGrid (v : View F) := Vault.nil (Vault.patch (total v) (firstRows v))

theorem starting (M : Matrix (Plain I Y) (Plain I Y) F) (o : ∀ i,Y i) :
    remaining M o o ∅ = augmented M := by
  have z : used o o (∅ : Finset I) = ∅ := by ext; simp [used,namesOf]
  rw [remaining,z]
  ext i j
  simp [Schur.residual,Matrix.mul_apply]

variable (w : Setup M W o rank γ id v)
include w

theorem Setup.contents : Contains (slot v id) (augmented M)
    (Spine.dark (color γ) (world rank o o W)) (world rank o o W)
    (listBelow (black v)) (listBelow (total v)) (Port.row v) := by
  intro i h j k a p b q x y
  obtain ⟨s,m,rfl⟩ := (initial_world w.first).mp (mem_filter.mp h).1
  obtain ⟨t,n,rfl⟩ := (initial_world w.first).mp k
  have r : id s < black v := (w.color _ m).mpr (mem_filter.mp h).2
  have f := w.matrix s m t n
  rw [edge,ite_eq_left r] at f
  have e : a = id s := (tab_in 0 _root_.id (show a < black v from p)).symm.trans x
  have d : b = id t := (tab_in 0 _root_.id (show b < total v from q)).symm.trans y
  rw [e,d,f]
  rfl

theorem Setup.start_visible :
    Visible (startGrid v) (slot v id) (remaining M o o ∅) (Board.stock rank o o (W \ ∅)) := by
  apply w.patch_visible
  · rw [sdiff_empty,starting]
    intro x p y q
    rw [nil_access]
    exact w.contents.unpack w.blacks w.initial (dark_cover (graded w.grade) _)
      (alternating w.alt) (filter_subset ..) p q
  rw [sdiff_empty]
  exact unfold_clear w.blacks.2 w.initial.2 (filter_subset ..)

theorem Setup.base_length : (world rank o o W).card = total v := w.initial.size.symm

theorem Setup.base_dark : (Spine.dark (color γ) (world rank o o W)).card = black v :=
  w.blacks.size.symm

theorem Setup.world_width (s : Journey M rank o W U a l) :
    (Spine.dark (color γ) (world rank o a (W \ U))).card ≤ black v :=
  (world_black w.first s.inside (s.regular w.first) (graded w.grade)).trans w.base_dark.le

end NR15.Root.Board
