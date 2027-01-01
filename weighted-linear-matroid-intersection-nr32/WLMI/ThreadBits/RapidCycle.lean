import WLMI.ThreadBits.RapidClose
import WLMI.ThreadBits.SparseOutput
import WLMI.Uniformity.TwinRapid

/-! # One cycle and its tape-independent support history -/
noncomputable section
namespace WLMI.ThreadBits.RapidChecks
open WLMI.History WLMI.Rapid WLMI.Model WLMI.MM WLMI.Delay WLMI.Layer WLMI.Gauss
open WLMI.Twin (tree Value Link)
open WLMI.PivotBits.Near (Advance)
open SparseChecks (InFrame)
open Pending (historyFee)
variable {K : Type} [Field K] [DecidableEq K] {C : Machine K} {n r h l b a c N k j : ℕ}
    {J : Kit K r n N h k l} {A B : Mat K r n} {F : Shapes}

set_option maxRecDepth 1400
set_option maxHeartbeats 300000

theorem Ready.cycle (hp : Ready C J F a b j) (L : Laws C) (x : Rapid.Input K r n N l)
    (ha : Height.Table C.g A a) (hb : Height.Table C.g B a) (hx : InFrame A B x.2.1 c)
    (hc : c+Layer.limit r n ≤ b) :
    C.safe j (tree (Rapid.cycleRun J F)) ((input hp.twin).repr x) ∧
    InFrame A B ((Rapid.cycleRun J F).run x).1.1 (c+Layer.limit r n) := by
  obtain ⟨hy,ho⟩ := hp.close L (x.1,((Rapid.beginCode J).run x).1) ha hb (first J x hx) hc
  constructor
  · apply C.seq (C.pair (C.free rfl) (hp.opening x ha hb (hx.mono (by omega))))
    erw [C.out_pair,C.out_fst,L.run (Twin.Proofs.WLMI.Rapid.beginCode C.link J J hp.twin) x]
    exact hy
  · simp only [Rapid.cycleRun,Cmd.run,addCost]; exact ho

theorem Ready.step (hp : Ready C J F a b j) (L : Laws C) (x : Rapid.Input K r n N l)
    (ha : Height.Table C.g A a) (hb : Height.Table C.g B a) (hx : InFrame A B x.2.1 c)
    (hc : c+Layer.limit r n ≤ b) :
    C.safe j (tree (Rapid.step J F)) ((input hp.twin).repr x) ∧
    Sum.elim (fun z => InFrame A B z.1 (c+Layer.limit r n))
      (fun z => InFrame A B z.1 b) ((Rapid.step J F).run x).1 := by
  obtain ⟨hy,ho⟩ := hp.cycle L x ha hb hx hc
  refine ⟨C.branch (C.free rfl) (C.free rfl) (C.seq hy (C.free rfl)),?_⟩
  simp only [Rapid.step,Cmd.run,addCost]
  split
  · exact hx.mono (by omega)
  · exact ho

end WLMI.ThreadBits.RapidChecks
end
