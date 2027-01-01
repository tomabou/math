import WLMI.ThreadBits.Races
import WLMI.ThreadBits.SparsePlain

/-! # All non-pivot edits and cache renewals in the narrow phase -/
noncomputable section
namespace WLMI.ThreadBits.SpineChecks
open WLMI.History WLMI.Model WLMI.Spine WLMI.Delay WLMI.MM
open WLMI.Twin (tree Value Link)
open WLMI.PivotBits.TraceCheck (plain cat fork)
variable {K : Type} [Field K] [DecidableEq K] {n h : ℕ} {J : Kit K n h}

set_option maxRecDepth 8192
set_option maxHeartbeats 700000

theorem Sound.delE (hs : Sound J) (r l : ℕ) :
    plain (tree (Spine.removeECode J (r:=r) (l:=l)).program) :=
  fork rfl (fork (fork rfl (fork rfl (cat rfl hs.col.change)))
    (fork rfl (fork rfl (cat rfl (hs.forest.erase l _)))))

theorem Sound.delI (hs : Sound J) (r l : ℕ) :
    plain (tree (Spine.removeICode J (r:=r) (l:=l)).program) :=
  fork rfl (fork (fork (cat rfl hs.row.change)
    (fork (cat rfl (SparseChecks.plain_opt rfl rfl (cat rfl hs.row.change))) rfl))
    (fork (cat rfl hs.race.change) rfl))

theorem Sound.unpack (hs : Sound J) (r l : ℕ) :
    plain (tree (Spine.unpackCode J (r:=r) (l:=l)).program) :=
  fork rfl (fork (fork rfl (fork rfl (fork (cat rfl hs.row.unload) (cat rfl hs.row.unload))))
    (cat rfl hs.col.unload))

theorem Sound.shelf (hs : Sound J) : plain (tree (Spine.shelfCode J).program) :=
  fork (fork rfl (cat rfl (Orders.scatter (Buffers.balanced _ _ _))))
    (fork (cat rfl hs.row.make) (fork (cat rfl hs.row.make) (cat rfl hs.col.make)))

theorem Sound.save (hs : Sound J) (r l : ℕ) :
    plain (tree (Spine.saveCode J (r:=r) (l:=l)).program) :=
  fork (cat (cat rfl hs.shelf) rfl) (fork (cat (cat rfl hs.shelf) rfl) rfl)

theorem Sound.memo (hs : Sound J) (d r l : ℕ) :
    plain (tree (Spine.memoCode J (r:=r) (l:=l) d).program) :=
  fork rfl (cat rfl (hs.forest.load l _))

theorem Sound.plant (hs : Sound J) (d r l : ℕ) :
    plain (tree (Spine.plantCode J (r:=r) (l:=l) d).program) :=
  fork rfl (cat (fork rfl (fork rfl (fork (cat rfl (hs.forest.erase l _)) rfl)))
    (hs.forest.plant l _))

theorem Sound.renew (hs : Sound J) (d r l : ℕ) :
    plain (tree (Spine.renewCode J (r:=r) (l:=l) d).program) :=
  Trees.plain_branch rfl (cat rfl (hs.memo d r l)) (hs.plant d r l)

theorem Sound.finish (hs : Sound J) (d r l : ℕ) :
    plain (tree (Spine.finishCode J (r:=r) (l:=l) d).program) :=
  cat (fork rfl (fork (cat rfl hs.race.change) (cat rfl (hs.renew d r l)))) (hs.save r l)

theorem info (n t : ℕ) :
    plain (tree (Sparse.infoCode (K:=K) (r:=n) (n:=n+n) t).program) := by
  repeat first | exact Pending.change_plain | apply cat | apply fork |
    apply SparseChecks.plain_opt | apply Trees.plain_branch | rfl

end WLMI.ThreadBits.SpineChecks
end
