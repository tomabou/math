import NR15.Flag.TorchGauge
/-! Concrete list, price and depth positions of the two types of pages. -/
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


def paper (M : Fold.Panel F) (a : Fold.Slot x) (I : Ids) (c : Bool) :=
  page ((Slip.clear M,a.val,I),c)

local notation "P₀" => (paper M a I c)
local notation "hub₀" => (Fold.hub (Profile.sound R) a)
local notation "bot₀" => (Fold.bot a)
local notation "top₀" => (Fold.top a)

include R
theorem pin : pivot P₀ = (hub₀).val := by
  change Fold.headAt (Fold.Panel.directory M).1 a.val = _
  rw [R.valid.dir]
  rfl

theorem first : Slip.firstDepth P₀.1.1 = top₀ := by
  change Fold.firstAt (Fold.Panel.directory M).1 a.val = _
  rw [R.valid.dir];rfl

theorem last : Slip.lastDepth P₀.1.1 = bot₀ := by
  change Fold.lastAt (Fold.Panel.directory M).1 a.val = _
  rw [R.valid.dir];rfl

theorem cost : Slip.wage P₀.1.1 = Slice.wage x := by
  funext i j
  change Slice.wage (Fold.Panel.cabinet M) i j = _
  rw [R.same,Fold.thin_wage]

theorem drawn : charge P₀ i₀.val = shear x (dst P₀) (gate P₀ i₀.val) i₀ := by
  change flow (Fold.Panel.cabinet M) i₀.val _ _ = _
  rw [R.same,thin_flow];rfl

theorem later : fresh (paper M a I true) i₀.val = true ↔
    i₀ ∈ Fold.Body R.sound a \ Fold.Core R.sound a := by
  change (true && bit (Fold.fringe (Fold.Panel.lists M a.val)) i₀.val) = true ↔ _
  rw [Bool.true_and,present (R.more a).fringe]

theorem initial (h : i₀ ∈ Fold.Body R.sound a) :
    gate (paper M a I true) i₀.val = Flood.entry R.sound a i₀ := by
  rw [gate]
  by_cases v : i₀ ∈ Fold.Core R.sound a
  · rw [ite_eq_right (mt (later R).mp (fun h => (mem_sdiff.mp h).2 v)),Flood.entry_core v]
    exact last (I:=I) (c:=true) R
  have y := mem_sdiff.mpr ⟨h,v⟩
  rw [ite_eq_left ((later R).mpr y),Flood.entry_side y]
  exact (R.more a).exitAt _ y

theorem ancient : gate (paper M a I false) i₀.val = bot₀+1 := by
  change Slip.lastDepth (paper M a I false).1.1 + 1 = _
  rw [last R]

end NR15.Flag.Aux.Torch
