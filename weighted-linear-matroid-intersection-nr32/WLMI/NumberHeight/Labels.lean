import WLMI.NumberHeight.Protection

/-! # Truncation of the auxiliary table of integer colour labels -/
noncomputable section
set_option maxHeartbeats 800000
set_option maxRecDepth 4000
namespace WLMI.NumberHeight
open Height PivotBits Design WeightBits
open ThreadBits (Poly)
variable {K : Type} [Field K] [DecidableEq K] {g : Gauge K} {N a b i j k m : ℕ}
  {X Y Z : Ty} {s : Fin N → K} {w : Design.Name → ℕ} {h : 0 < N}
  {p : Expr X Y} {q : Expr Y Z}
open ColorHeight
set_option linter.unusedSectionVars false

abbrev Row := Ty.tab .nat
def label : Expr (Row ⊗ₜ .nat) .nat := .read (.atom .fst) (.atom .snd)
def clamp : Expr Row Row :=
  .table (.ite (.seq (.pair label .size) (.atom .le)) label .size)

theorem clamp_control : Controlled clamp := by
  have l : Controlled label := .read (.atom trivial) (.atom trivial)
  exact .table (.ite (.seq (.pair l .size) (.atom trivial)) l .size)

theorem clamp_eval (h : 0 < N) (s : Fin N → K) (w : Design.Name → ℕ) (x : Fin N → ℕ) :
    clamp.eval h s w x = fun j => min (x j) N := by
  funext t
  change (if decide (x (addr h t.val) ≤ N) then x (addr h t.val) else N) = _
  simp [addr,t.isLt,min_def]

theorem clamp_linear (q : Step X Row) : Linear (.seq q clamp) := by
  refine ⟨_,.id,?_⟩
  intro K _ _ g N i s w h e x hx t ht b y _
  rw [Expr.eval,clamp_eval]
  constructor
  · intro j
    exact (e.mono (Nat.le_add_left i b)).value (min_le_right ..)
  · exact void (by simp [Contains])

end WLMI.NumberHeight
