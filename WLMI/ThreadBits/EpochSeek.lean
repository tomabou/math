import WLMI.ThreadBits.EpochPipe
import WLMI.ThreadBits.ReaderHandler

/-! # Seeker safety for any prepared board and stopping time -/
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

open WLMI.Chase (Node)
open WLMI.Twin (pair same)
open WLMI.ThreadBits.Readers (Access Any Device Place Fixed Piped)

theorem Balanced.prepare (hJ : Balanced J) (E : Engine J d k l b₀ j₀ M χ τ) (v : ℕ) :
    plain (tree (Epoch.prepareCode E v).program) :=
  fork (fork rfl (fork
    (fork (cat rfl (Readers.toBoard v E.hn E.hh))
      (fork rfl (cat rfl (layout n E.hk E.kh))))
    (fork rfl (fork rfl (fork (cat rfl hJ.row.make) (cat rfl hJ.col.make)))))) rfl

theorem Balanced.seek (hJ : Balanced J) (hm : Mirror C J)
    (he : Twin.Records.WLMI.Epoch.Engine C.link hm E E) (L : Laws C)
    (hp : Piped C j (deck hm E.hn d k l) (On C α b) (node n) E.line)
    (x : Raw J d k l) (hx : x.1.1 = α.val) (hv : Joint C.g (Values x.2.1.2.B) b) :
    C.safe j (tree (Epoch.seek E (Epoch.bound n))) ((port hm E).repr x) := by
  have hs := he.choose
  have ht := Twin.Proofs.WLMI.Bands.handler C.link J J hm E.hn E.hh E.line E.line hs
  exact Runs.use _ (Runs.plain (hJ.prepare E _)
    (C.repr (p:=Epoch.prepareCode E (Epoch.bound n))
      (Twin.Proofs.WLMI.Epoch.prepareCode C.link hm E E he (Epoch.bound n)) x))
    (Readers.handler L ht hp rfl (Epoch.bound n) (Epoch.prepare J E.hk (Epoch.bound n) x) ⟨hx,hv⟩)

end WLMI.ThreadBits.EpochChecks
end
