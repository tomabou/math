import WLMI.ThreadBits.RapidStart

noncomputable section
namespace WLMI.ThreadBits.RapidChecks
open WLMI.History WLMI.Rapid WLMI.Model WLMI.MM WLMI.Delay WLMI.Layer WLMI.Gauss
open WLMI.Twin (tree Value Link)
open WLMI.PivotBits.Near (Advance)
open SparseChecks (InFrame)
open Pending (historyFee)
variable {K : Type} [Field K] [DecidableEq K] {C : Machine K} {n r h l b a c N k j : ℕ}
    {J : Kit K r n N h k l} {A B : Mat K r n} {F : Shapes}

set_option maxRecDepth 4096
set_option maxHeartbeats 65000

theorem taken {X Y Z W : Type} (f : Cmd K X Y) (g : Cmd K Y Z) (p : Cmd K X W) (x : X) :
    ((Cmd.pair (.seq f g) p).run x).1.1 = (g.run (f.run x).1).1 := by
  simp only [Cmd.run,addCost]

theorem Ready.close (hp : Ready C J F a b j) (L : Laws C) (x : Rapid.Input K r n N l)
    (ha : Height.Table C.g A a) (hb : Height.Table C.g B a) (hx : InFrame A B x.2.1 c)
    (hc : c+Layer.limit r n ≤ b) :
    C.safe j (tree (Rapid.closeCode J F)) ((input hp.twin).repr x) ∧
    InFrame A B ((Rapid.closeCode J F).run x).1.1 (c+Layer.limit r n) := by
  have ht : SparseChecks.Mirror C J.trees := by
    obtain ⟨_,_,_,h,_⟩ := hp.twin
    exact h
  have hr : SparseChecks.Arrived A B (Rapid.branchIn J x) c := hx
  have hv : InFrame A B (Rapid.branchIn J x).2 c := hx
  have he := hp.trees.phase L ht (Layer.top r n) F (Rapid.branchIn J x) ha hb hr hc
  have hd := hp.trees.output L ht (Layer.top r n) F (Rapid.branchIn J x) ha hb hv
  constructor
  · apply C.pair _ (C.free rfl)
    apply Runs.use _ (Runs.mk (C.free rfl) (C.repr (p:=Rapid.branchCode J)
      (Twin.Proofs.WLMI.Rapid.branchCode C.link J J hp.twin) x))
    exact C.mono he hp.fee
  · rw [Rapid.closeCode,taken,((Rapid.branchCode J).spec x).1]
    exact hd

end WLMI.ThreadBits.RapidChecks
end
