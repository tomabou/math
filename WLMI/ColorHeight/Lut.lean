import WLMI.ColorHeight.FarPlain

/-! # Arithmetic-free lookup of memoized price classes -/
noncomputable section
namespace WLMI.ThreadBits.Orders
open WLMI.Model WLMI.Far
open WLMI.Twin (tree)
open WLMI.PivotBits.TraceCheck (plain cat fork)
variable {K : Type} [Field K] [DecidableEq K] {n m : ℕ}

set_option maxHeartbeats 900000
set_option maxRecDepth 8192

theorem read : plain (tree (Far.readCode (K:=K) (n:=n)).program) := by
  apply cat
  · apply fork
    · rfl
    · apply bisect
      rfl
  · rfl

theorem book (hn : 0 < n) : plain (tree (Far.bookCode (K:=K) (m:=m) hn).program) := by
  apply cat
  · exact fork rfl (cat rfl (ordering hn))
  · apply color
    exact cat rfl read

theorem look : plain (tree (Far.look (K:=K) (n:=n+m) (s:=n) (m:=m) rfl).program) := by
  by_cases hn : 0 < n
  · unfold Far.look
    simp only [dite_eq_left hn]
    exact cat rfl (book hn)
  · have h : n = 0 := by omega
    subst n
    rfl

end WLMI.ThreadBits.Orders
