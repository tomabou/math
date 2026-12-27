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
set_option maxHeartbeats 110000

abbrev Mirror (C : Machine K) (J : Kit K r n N h k l) :=
  Twin.Records.WLMI.Rapid.Kit C.link J J

abbrev input (hm : Mirror C J) :=
  domainOf (Twin.Proofs.WLMI.Rapid.beginCode C.link J J hm)

structure Ready (C : Machine K) (J : Kit K r n N h k l) (F : Shapes) (a b j : ℕ) : Prop where
  twin : Mirror C J
  trees : SparseChecks.Sound C J.trees
  fee : historyFee C F r a b ≤ j
  opening : ∀ (x : Rapid.Input K r n N l) {A B : Mat K r n},
    Height.Table C.g A a → Height.Table C.g B a → InFrame A B x.2.1 b →
    C.safe j (tree (Rapid.beginCode J)) ((input twin).repr x)

theorem first (J : Kit K r n N h k l) (x : Rapid.Input K r n N l)
    (hx : InFrame A B x.2.1 c) :
    InFrame A B ((Rapid.beginCode J).run x).1.1 c := by
  rw [Rapid.beginCode,SparseChecks.sequential,
    ((Rapid.setupCode J.trees.pos J.trees.size).spec x).1,SparseChecks.sequential,
    ((Rapid.patchCode J).spec _).1]
  exact hx

end WLMI.ThreadBits.RapidChecks
end
