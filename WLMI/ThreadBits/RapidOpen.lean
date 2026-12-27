import WLMI.ThreadBits.RapidGood
import WLMI.ThreadBits.RapidSearch
import WLMI.ThreadBits.RapidRank
import WLMI.ThreadBits.SurveyPrefix

/-! # Combining the two probes, the whole shortest-path phase and the reset -/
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

open WLMI.PivotBits (Joint)
open WLMI.PivotBits.Near (Stored Values)
open Scanning (Easy RunsPair Ops Protocol shadow)

def rawFee (C : Machine K) (b : ℕ) := b+2*(b+C.g.loss+1)
def probes (C : Machine K) (b : ℕ) := rawFee C b + rawFee C b + C.g.loss
def openFee (C : Machine K) (n r N h k b : ℕ) :=
  probes C b + Scanning.shortCost n r N h k + h + 1

def beginTree : Twin.Tree → Twin.Tree
  | .seq a _ => a
  | t => t

theorem segment (L : Laws C) (R : RunsPair C)
    (hm : Twin.Records.WLMI.Rapid.Kit (shadow C) J J)
    (D : Ops J.blue k J.put) (H : Protocol J.row)
    (x : Rapid.Given K r n N l)
    {w : K} (hw : w ≠ 0) (hv : C.g.short b w) (hj : 1 ≤ j)
    (hc : b + Scanning.shortCost n r N h k + h ≤ j)
    (hx : Scanning.Good C w b ((given (shadow C) r n N l).repr x)) :
    C.safe j (tree (Cmd.seq (.pair (.atom .copy) (.seq (.atom .snd) (Half.search J.blue J.put)))
      (Rapid.patchCode J).program)) ((given C.link r n N l).repr x) := by
  have hm' := hm
  obtain ⟨m,p,_,_,_⟩ := hm'
  have hs := Twin.Proofs.WLMI.Half.search (shadow C) J.blue J.blue m J.put J.put p
  have he : Easy (beginTree (tree (Rapid.patchCode J).program)) h :=
    Easy.snd rfl (Easy.snd rfl (Easy.after rfl (Scanning.repair H)))
  rw [← givenLink]
  exact Scanning.firstTwo L R (.pair (.atom .copy) (.seq (.atom .snd) hs))
    (Twin.Proofs.WLMI.Rapid.patchCode (shadow C) J J hm)
    (Easy.snd rfl (Easy.after rfl D.half)) he rfl (rebuild L hj n r)
    hw hv hc (x:=x) hx

theorem openCode (L : Laws C) (R : RunsPair C) (hm : Mirror C J)
    (ht : Twin.Records.WLMI.Rapid.Kit (shadow C) J J)
    (D : Ops J.blue k J.put) (H : Protocol J.row)
    (x : Rapid.Input K r n N l)
    (ha : Joint C.g (Stored x.2.1.A.1) b) (hb : Joint C.g (Stored x.2.1.B.1) b) :
    C.safe (openFee C n r N h k b) (tree (Rapid.beginCode J)) ((input hm).repr x) := by
  have hr := WLMI.PivotBits.Near.values ha
  have hs := WLMI.PivotBits.Near.values hb
  obtain ⟨w,hw,hv,hx⟩ := hr.both hs
  have hz := goodSetup x hv (fun u hu => hx u (.inl hu)) (fun u hu => hx u (.inr hu))
  refine Runs.use _ (Runs.mk
    (C.mono (setup L J.trees.pos J.trees.size x hm ha hb)
      (by unfold openFee probes rawFee; omega))
    (C.repr (p:=Rapid.setupCode J.trees.pos J.trees.size)
      (Twin.Proofs.WLMI.Rapid.setupCode C.link J.trees.pos J.trees.size) x)) ?_
  exact segment L R ht D H (Rapid.setup x) hw hv
    (by unfold openFee; omega) (Nat.le_succ _) hz

end WLMI.ThreadBits.RapidChecks
end
