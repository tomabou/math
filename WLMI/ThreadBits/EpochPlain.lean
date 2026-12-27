import WLMI.ThreadBits.PanelUndo
import WLMI.ThreadBits.RoundAt
import WLMI.ThreadBits.SpinePlain
import WLMI.PivotBits.ObservePhase

/-! # Wide journal indexing and ribbon refresh -/
noncomputable section
namespace WLMI.ThreadBits.EpochChecks
open WLMI.History WLMI.Height WLMI.Panel WLMI.Epoch WLMI.Model
open WLMI.PivotBits (Joint)
open WLMI.PivotBits.Wide
open WLMI.PivotBits.TraceCheck (plain cat fork)
open WLMI.Twin (tree Value Link world)
variable {K : Type} [Field K] [DecidableEq K] {C : Machine K}
    {n d k b τ l j m r a h b₀ j₀ M χ : ℕ} {J : Bands.Rack K n h}
    {E : Engine J d k l b₀ j₀ M χ τ} {α : Weave.Good K l} {w : Base K n d}

set_option maxRecDepth 8192
set_option maxHeartbeats 700000

theorem first (hn : 0 < n) (hh : n+n ≤ 2^h) (d k l : ℕ) :
    plain (tree (Epoch.firstCode (K:=K) (d:=d) (k:=k) (l:=l) hn hh).program) :=
  fork (fork rfl (fork rfl (fork rfl (fork
    (cat rfl (cat rfl (SparseChecks.arrange rfl _))) rfl)))) rfl

theorem fresh (ht : TotalTrees.Plain J.tree) (d k l L : ℕ) :
    plain (tree (Epoch.freshCode J L (d:=d) (k:=k) (l:=l)).program) :=
  cat rfl (ht.load l _)

theorem start (ht : TotalTrees.Plain J.tree) (hn : 0 < n) (hh : n+n ≤ 2^h) (d k l : ℕ) :
    plain (tree (Epoch.startCode J hn hh (d:=d) (k:=k) (l:=l)).program) :=
  cat (first hn hh d k l) (fork rfl (fork rfl (fork rfl (cat rfl (fresh ht d k l _)))))

theorem shrink (ht : TotalTrees.Plain J.tree) (d k l : ℕ) :
    plain (tree (Epoch.shrinkCode J (d:=d) (k:=k) (l:=l)).program) := by
  change plain (Twin.Tree.unwind _ _ _) = true
  rw [plain,Bool.and_eq_true,Bool.and_eq_true]
  exact ⟨⟨rfl,rfl⟩,fork rfl (cat rfl (ht.erase l _))⟩

theorem renew (ht : TotalTrees.Plain J.tree) (d k l L : ℕ) :
    plain (tree (Epoch.renewCode J L (d:=d) (k:=k) (l:=l)).program) :=
  Trees.plain_branch rfl (cat (cat rfl (shrink ht d k l)) rfl) (cat rfl (fresh ht d k l _))

theorem cont (ht : TotalTrees.Plain J.tree) (d k l L : ℕ) :
    plain (tree (Epoch.continueCode (J:=J) L (d:=d) (k:=k) (l:=l)).program) :=
  cat (fork rfl (cat rfl (renew ht d k l L))) rfl

end WLMI.ThreadBits.EpochChecks
end
