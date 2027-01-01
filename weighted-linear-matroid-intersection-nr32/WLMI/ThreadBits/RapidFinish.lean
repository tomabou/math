import WLMI.ThreadBits.RapidConvert

/-! # Refinement returns two pivot traces, including the timeout case -/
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
set_option maxHeartbeats 600000

abbrev raw (hm : Mirror C J) (F : Shapes) :=
  domainOf (Twin.Proofs.WLMI.Rapid.refineCode C.link J J hm F)

theorem Ready.refine (hp : Ready C J F a (count r n) j) (L : Laws C)
    (x : Rapid.Raw K r n N l)
    (ha : Height.Table C.g (Matrix.of x.2.tab.1.1) a)
    (hb : Height.Table C.g (Matrix.of x.2.tab.2.1) a) :
    C.safe j (tree (Rapid.refineCode J F)) ((raw hp.twin F).repr x) ∧
    AtExit (Matrix.of x.2.tab.1.1) (Matrix.of x.2.tab.2.1) ((Rapid.refineCode J F).run x).1 := by
  let y : Rapid.Input K r n N l := (x.1,Rapid.blank x.2)
  have h : InFrame (Matrix.of x.2.tab.1.1) (Matrix.of x.2.tab.2.1) y.2.1 0 :=
    ⟨.refl _ _,.refl _ _⟩
  obtain ⟨hl,ho⟩ := hp.loop L y ha hb h
  refine convert (a:=Rapid.load J.trees.pos J.trees.size)
    (p:=Rapid.unload F J.trees.pos J.trees.size) L
    (Twin.Proofs.WLMI.Rapid.load C.link J.trees.pos J.trees.size)
    (Twin.Proofs.WLMI.Rapid.loopCode C.link J J hp.twin F) x
    (AtExit (Matrix.of x.2.tab.1.1) (Matrix.of x.2.tab.2.1)) ⟨.start,.start⟩
    (C.free rfl) hl ?_
  intro z hz
  exact ⟨C.mono (emit L F J.trees.pos J.trees.size z ha hb (ho z hz)) hp.fee,
    emitExit (x:=z) (ho z hz)⟩

end WLMI.ThreadBits.RapidChecks
end
