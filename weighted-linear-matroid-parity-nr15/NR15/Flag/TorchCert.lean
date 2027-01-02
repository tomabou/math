import NR15.Flag.TorchPlan
/-! Correctness at every slot and the total cost of creating
the pair schedules. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux.Torch
open NR53 NR53.Front NR53.Phys NR53.Phys.Bands Finset Module
open NR15.Run NR15.Tier NR15.Flag.Numerical
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {N : ℕ} {c : Bool}
    {i j k l n m o p t r h : ℕ} {δ : ℝ}
    {ι : Type} {T : ι → ℝ}

open NR15.Flag.Ordered Ordered.Pale
open Fold.Wave

open NR53.Skew NR53.Skew.Hubs
variable {x : Cabinet F} {s : Fin N → ℤ} {E : Pullback F N}
    {u v : ℕ} {j₀ i₀ : Fin N} {P : Page F} {S : Finset (Fin N)}
    {α : Fin N → ℕ} {ξ : Mem ℕ} {V : Mem F} {φ : Dual F (Fin N → F)}

open NR15.Root
variable {K : Type} {τ : Reprice.Task K N} {f : Fin m → K} {A : Matrix (Fin N) (Fin N) F}
    {pay : Fin m → ℤ} {Y : Publication F N (Fin m)}
    {M : Fold.Panel F} {a : Fold.Slot x} {I : Ids}
    (R : Profile M x τ f)

variable {B : Wedge.Form F (Fin N → F)} (pass : Pale.Walk x A τ f pay s Y B E)
    {W : Fin N → Fin N → F} (ws : Physical x s (Fold.bot a) (Fold.hub R.sound a) W)
    (keys : Function.Injective (fun i : Fin N => ξ i.val))

local notation "hub₀" => (Fold.hub (Profile.sound R) a)
local notation "bot₀" => (Fold.bot a)
local notation "top₀" => (Fold.top a)
local notation "p₀" => (paper M a I false)
local notation "p₁" => (paper M a I true)

def sheet (x : Cabinet F) (M : Fold.Panel F) := prepare x (Slip.clear M)
def pairs (M : Fold.Panel F) (a : Fold.Slot x) := Pale.result (tray (Slip.clear M,a.val))

variable (g : Growing N x 0)
local notation "B₀" => (sheet x M)
local notation "I₀" => (pairs M a)
include R

theorem clock_ok : clock (Slip.clear M) = Fold.book x := by
  change (Fold.Panel.cabinet M,(Fold.Panel.directory M).1) = _
  rw [R.same,R.valid.dir]
  rfl

theorem number_ok : number (Slip.clear M) = (Level.directory x).1 :=
  congrArg (fun v : Fold.Book F => v.2.1) (clock_ok R)

theorem scheduled : Layout R.sound a I₀ :=
  Layout.arranged (w:=tray (Slip.clear M,a.val)) R.same (R.more a)

theorem issued :
    (B₀).2.2 a.val = (paper M a I₀ false,paper M a I₀ true) := by
  have h : a.val < number (Slip.clear M) := by rw [number_ok R];exact a.isLt
  exact tab_in (dummy (Slip.clear M)) (fun i => pages (Slip.clear M,i)) h

theorem plan_le : planFee (Slip.clear M) ≤ (Level.directory x).1*(amount N+1) := by
  rw [planFee,number_ok R,← smul_eq_mul,← card_range (Level.directory x).1,← sum_const,card_range]
  apply sum_le_sum
  intro i h₀
  let q : Fold.Slot x := ⟨i,mem_range.mp h₀⟩
  have hi : (Fold.fringe (tray (Slip.clear M,i)).2).1 ≤ N := by
    change (Fold.fringe (Fold.Panel.lists M q.val)).1 ≤ N
    rw [(R.more q).fringe.card]
    exact (card_le_univ _).trans_eq (Fintype.card_fin _)
  exact Nat.add_le_add_right (Nat.mul_le_mul (Nat.add_le_add_right hi _)
    (Nat.add_le_add_right (logFactor_mono hi) _)) _

include pass g in
theorem certified : Certified x s E R.sound B₀ := by
  refine ⟨clock_ok R,rfl,?_,?_⟩
  · intro q
    rw [issued R]
    exact heavy R pass (g _ (Nat.zero_le _) _ (Fold.wide (Fold.depth R.sound q) le_rfl))
  intro q
  rw [issued R]
  exact pale R pass

end NR15.Flag.Aux.Torch
