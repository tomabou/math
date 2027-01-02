import NR15.Flag.SampleBase
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux.Station.Menu
open NR53 NR15.Run NR15.Root.DNS NR15.Flag.Numerical Finset Module
open NR15.Flag.Ordered Bundle Crossing Weave Sluice
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {N : ℕ}
    {i j k l n m o p t r h K L u M : ℕ} {δ : ℝ}
    {ι : Type} {T : ι → ℝ}
    {s : Fin N → ℤ} {uid : Fin N → ℕ}
    {c back : Bool}

variable {A : ℕ → Node F N} {D : ℕ → Stroke F N}
    {B C : Node F N} {e : Stroke F N} {P : Page F}
    {x : Lace.Source F} {z : Script F} {W : Mem (Page F)}


variable {U : Set ℕ} {row : Ids}


open NR53.Phys NR53.Phys.Bands NR53.Front NR15.Tier
variable {y : Cabinet F} {p₀ : Level.Sound N y} {q : Fold.Slot y} {d : Bool}
    {Ψ : ℕ → Dual F (Fin N → F)} {G : Grid F}
namespace Sample

variable {col : Ids}
local notation "issue₀" => (((Stroke.entry e,P,Node.list C),(row,col),h,l) : Docket F)
local notation "view₀" => (sheet (issue₀,G))
local notation "trial₀" => (ask (Prod.fst view₀))

structure Bounds (B : Node F N) (e : Stroke F N) (C : Node F N)
    (P : Page F) (row col : Ids) (h l M L : ℕ) : Prop where
  height : 12 ≤ h
  tests : col.1 ≤ h
  live : 0 < row.1
  amount : row.1+3 ≤ M
  width : Station.width B e + 2 ≤ M
  recipes : (first P).1.1 ≤ M
  levels : logFactor M+2 ≤ L
  runs : l+1 ≤ L
  packet : C.list.1.1 ≤ M

namespace Bounds
variable (b₀ : Bounds B e C P row col h l M L)
include b₀
theorem room : Replay.Room trial₀ (Station.width B e) M L :=
  ⟨b₀.live,b₀.height,(min_le_left _ _).trans (b₀.tests.trans
    (Nat.le_mul_of_pos_right _ (Nat.lt_of_lt_of_le (by decide : 0 < 12) b₀.height))),
    b₀.amount,b₀.width,b₀.recipes,b₀.levels,b₀.runs⟩

theorem charge (q : 0 < δ) :
    (Tile.cells col C.list.1:ℝ) ≤ Replay.instant δ h L M := by
  have y : 0 < h := (by decide : 0 < 12).trans_le b₀.height
  have k : 0 < L := (Nat.zero_lt_succ _).trans_le b₀.runs
  have a : Tile.cells col C.list.1 ≤ M*h := by
    rw [Tile.cells,Nat.mul_comm]
    exact Nat.mul_le_mul b₀.packet b₀.tests
  unfold Replay.instant Replay.fee
  refine le_trans ?_ (le_mul_of_one_le_left (Nat.cast_nonneg _) (Replay.factor_ge q y k))
  apply Nat.cast_le.mpr
  omega
end Bounds

variable (w : Valid s uid K r B e C P l row) (b₀ : Bounds B e C P row col h l M L)
include w b₀
theorem Valid.paid (q : 0 < δ) (a : Mix.simple col) :
    successful δ (Replay.instant δ h L M) (issue₀,G) :=
  ⟨w.given.paid w.start w.step a le_rfl b₀.room q b₀.tests,b₀.charge q⟩

end Sample
end NR15.Flag.Aux.Station.Menu
