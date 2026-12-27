import WLMI.ThreadBits.SparseUndo
import WLMI.ColorHeight.OrderPlain

/-! # Initial and final data motion in the two-dictionary search -/
noncomputable section
namespace WLMI.ThreadBits.SparseChecks
open WLMI.History WLMI.Sparse WLMI.Model WLMI.MM WLMI.Delay WLMI.Layer WLMI.Gauss
open WLMI.Twin (tree Value Link)
open WLMI.PivotBits.TraceCheck (plain cat fork)
variable {K B X : Type} [Field K] [DecidableEq K] {C : Machine K} {n r h l : ℕ}
    {J : Kit K r n h l}

set_option maxRecDepth 8192
set_option maxHeartbeats 400000

theorem arrange [LinearOrder B] {key : Ordering.Comparator K X B n}
    (hk : plain (tree key.code.program)) (hn : 0 < n) :
    plain (tree (Ordering.arrangeCode key hn).program) :=
  cat (Orders.sort hk hn) (fork rfl (Orders.sort (key:=Ordering.indices) rfl hn))

theorem order (J : Kit K r n h l) : plain (tree (Sparse.orderCode J).program) :=
  fork (cat rfl (arrange rfl _)) (cat rfl (arrange rfl _))

theorem Sound.pack (hs : Sound C J) : plain (tree (Sparse.packCode J).program) :=
  fork rfl (fork rfl (cat rfl hs.buffer.make))

theorem Sound.unpack (hs : Sound C J) : plain (tree (Sparse.unpackCode J).program) :=
  fork rfl (fork rfl (cat rfl hs.buffer.unload))

theorem Sound.init (hs : Sound C J) (d t : ℕ) : plain (tree (Sparse.initCode J d t).program) :=
  fork (fork (cat rfl hs.pack)
    (cat (fork (cat rfl hs.pack) (fork (order J) rfl)) (hs.rebuild d t))) rfl

end WLMI.ThreadBits.SparseChecks
end
