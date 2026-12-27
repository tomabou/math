import WLMI.ColorHeight.OrderPlain

/-! # Arithmetic-free price comparisons and counting on the thin path -/
noncomputable section
namespace WLMI.ThreadBits.Orders
open WLMI.Model WLMI.Far WLMI.Ordering
open WLMI.Twin (tree)
open WLMI.PivotBits.TraceCheck (plain cat fork)
variable {K X Y : Type} [Field K] [DecidableEq K] {n a : ℕ}

set_option maxHeartbeats 900000
set_option maxRecDepth 8192

theorem table {x : Twin.Tree} (h : plain x) : plain (.table n x) := h

theorem color {f : X → WLMI.Flag.Color (Fin n) → Y}
    (p : Build K (fun z : X × WLMI.Flag.Color (Fin n) => f z.1 z.2) a)
    (hp : plain (tree p.program)) : plain (tree (Build.colorTable (f:=f) p).program) :=
  cat (table (fork (cat rfl hp) (cat rfl hp))) rfl

theorem comparator : plain (tree (Far.cmp (K:=K) (n:=n)).code.program) := by
  unfold Far.cmp Build.limit
  simp only
  rw [cast_rule]
  · rfl
  · funext z
    simp only [Prod.Lex.le_iff,ofLex_toLex]

theorem ordering (hn : 0 < n) : plain (tree (Far.orderCode K hn).program) :=
  cat (sort comparator _) rfl

theorem less : plain (tree (Far.lessCode (K:=K) (n:=n)).program) := by
  apply bisect
  rfl

theorem stop : plain (tree (Far.stopCode (K:=K) (n:=n)).program) := by
  apply bisect
  rfl

theorem gaps (hn : 0 < n) : plain (tree (Far.gapCode (K:=K) hn).program) := by
  apply cat
  · exact fork rfl (cat rfl (ordering hn))
  · apply color
    exact cat (fork (cat rfl less) (cat rfl less)) rfl

theorem arrange (hn : 0 < n) : plain (tree (Far.arrangeCode (K:=K) hn).program) :=
  cat (fork rfl (gaps hn)) (fork (cat rfl (ordering hn)) rfl)

theorem groups (hn : 0 < n) : plain (tree (Far.groupCode (K:=K) hn).program) := by
  apply cat
  · exact fork rfl (fork (arrange hn) rfl)
  · apply fork
    · apply color
      exact cat (fork rfl (cat rfl stop)) rfl
    · apply color
      exact cat (fork rfl (cat rfl stop)) rfl

theorem note (hn : 0 < n) : plain (tree (Far.noteCode (K:=K) hn).program) :=
  cat (fork rfl (cat rfl (groups hn))) rfl

theorem lex (hn : 0 < n) : plain (tree (Far.lexCode (K:=K) hn).program) := by
  apply cat
  · exact fork rfl (fork (ordering hn) rfl)
  · apply color
    apply cat
    · apply fork
      · rfl
      · apply cat
        · rfl
        · apply bisect
          rfl
    · rfl

end WLMI.ThreadBits.Orders
