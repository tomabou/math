import WLMI.Generator.Search.StageWarm
import WLMI.Uniformity.TwinPress

/-! # Reusing a single digit processor, with independent tapes at each stage -/
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
set_option linter.unusedSectionVars false
set_option linter.dupNamespace false
namespace WLMI.Setup
open Twin (Tree Draw tree)
open Model

open LV
open Twin (draw)

theorem Launch.process (C : Zone) (K X Y : C → Type) [_kf : ∀ i, Field (K i)]
    [_kd : ∀ i, DecidableEq (K i)]
    (p : ∀ i, Jet (K i) (X i) (Y i)) (q : ∀ i, Jet (K i) (Y i) (Y i))
    (f : ∀ i, ℕ → Jet (K i) (X i) (Y i)) (n : C → ℕ) (hn : Ix C n) (hs : Allows C n)
    (hp : Launch C (fun i => draw (p i).tape) (fun i => tree (p i).body))
    (hq : Launch C (fun i => draw (q i).tape) (fun i => tree (q i).body))
    (hz : ∀ i, f i 0 = p i) (he : ∀ i k, f i (k+1) = (f i k).link (q i)) :
    Launch C (fun i => draw (f i (n i)).tape) (fun i => tree (f i (n i)).body) := by
  apply Launch.separate
  refine Makes.repeatWith (Y:=.draw ⊠ₛ .tree)
    (v:=fun i t => (draw (f i t).tape,tree (f i t).body))
    hn.run hs ?_ hq.bundle ?_
  · exact hp.bundle.change fun i => congrArg (fun z : Jet (K i) (X i) (Y i) =>
      (draw z.tape,tree z.body)) (hz i).symm
  intro D j a c u
  have q' : Launch D (fun i => draw (q (j i)).tape) (fun i => tree (q (j i)).body) :=
    Launch.separate c
  have p' : Launch D (fun i => draw (f (j i) (a i)).tape) (fun i => tree (f (j i) (a i)).body) :=
    Launch.separate u
  have h := Proofs.WLMI.LV.Jet.link D (fun i => K (j i)) (fun i => X (j i))
    (fun i => Y (j i)) (fun i => Y (j i)) (fun i => _kf (j i)) (fun i => _kd (j i))
    (fun i => f (j i) (a i)) (fun i => q (j i)) p' q'
  exact h.bundle.change fun i => congrArg (fun z : Jet (K (j i)) (X (j i)) (Y (j i)) =>
    (draw z.tape,tree z.body)) (he (j i) (a i)).symm

theorem Proofs.WLMI.Copanel.digits (C : Zone) (K : C → Type) [kf : ∀ i, Field (K i)] [kd : ∀ i, DecidableEq (K i)]
    (n r l fee err : C → ℕ) (E : ∀ i, Copanel.Engine (K i) (n i) (r i) (l i) (fee i) (err i))
    (a : C → ℕ) (gen_3 : Ix C n)
    (gen_8 : Records.WLMI.Copanel.Engine C K kf kd n r l fee err E)
    (gen_9 : Ix C a) (allow_9 : Allows C a) :
    Launch C (fun i => draw (Copanel.digits (E i) (a i)).tape)
      (fun i => tree (Copanel.digits (E i) (a i)).body) := by
  refine Launch.process C K _ _
      (fun i => (_root_.WLMI.Copanel.oneDigit (E i)).input _root_.WLMI.Copanel.initialCode)
      (fun i => (_root_.WLMI.Copanel.oneDigit (E i)).input (_root_.WLMI.Copanel.furtherCode (E i).pos))
      (fun i => _root_.WLMI.Copanel.digits (E i)) a gen_9 allow_9 ?_ ?_ ?_ ?_
  · generate_from [gen_3,gen_8]
  · generate_from [gen_3,gen_8]
  · intro i; exact _root_.WLMI.Copanel.digits.eq_1 _
  · intro i k; exact _root_.WLMI.Copanel.digits.eq_2 _ _

stage_code WLMI.Copanel.outputCode
stage_code WLMI.Copanel.giveCode
stage_code WLMI.Copanel.feedCode
stage_code WLMI.Copanel.publish
stage_code WLMI.Copanel.call

end WLMI.Setup
end

/-! # Generating the priority order and the frozen search pipeline -/

set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

stage_code WLMI.Far.cmp
stage_code WLMI.Far.orderCode
stage_code WLMI.Far.turnCode
stage_code WLMI.Far.prevCode
stage_code WLMI.Far.uptoCode
stage_code WLMI.Far.lexCode
stage_code WLMI.Far.readCode
stage_code WLMI.Far.bookCode
stage_code WLMI.Far.combine
stage_code WLMI.Far.lessCode
stage_code WLMI.Far.gapCode
stage_code WLMI.Far.gateCode
stage_code WLMI.Far.highestCode
stage_code WLMI.Far.arrangeCode
stage_code WLMI.Far.stopCode
stage_code WLMI.Far.groupCode
stage_code WLMI.Far.noteCode
stage_code WLMI.Far.placeCode
stage_code WLMI.Far.siteOfCode
stage_code WLMI.Far.outputCode
stage_code WLMI.Far.giveCode
stage_code WLMI.Far.factorACode
stage_code WLMI.Far.factorBCode
stage_code WLMI.Far.piecesCode
stage_code WLMI.Far.openCode
stage_code WLMI.Far.initialCode
stage_record WLMI.Flow.Reader
stage_code WLMI.Flow.Reader.add
stage_code WLMI.Flow.Reader.cap
stage_code WLMI.Flow.exactMeter
stage_record WLMI.Flow.Site
stage_record WLMI.Flow.Port
stage_code WLMI.Flow.Aux.out
stage_code WLMI.Flow.Aux.here
stage_code WLMI.Flow.Leaf.popCode
stage_code WLMI.Flow.Leaf.feedCode
stage_code WLMI.Flow.Leaf.ownCode
stage_code WLMI.Flow.Leaf.acceptCode
stage_code WLMI.Flow.Leaf.startCode
stage_code WLMI.Flow.Leaf.readerCode
stage_code WLMI.Flow.Leaf.reader
stage_code WLMI.Flow.Gate.muteCode
stage_code WLMI.Flow.Gate.nextCode
stage_code WLMI.Flow.Gate.readerCode
stage_code WLMI.Flow.Gate.reader
stage_code WLMI.Flow.Emit.sendCode
stage_code WLMI.Flow.Emit.stepCode
stage_code WLMI.Flow.Emit.fetchCode
stage_code WLMI.Flow.Emit.reader
stage_code WLMI.Flow.Batch.incCode
stage_code WLMI.Flow.Batch.issuedCode
stage_code WLMI.Flow.Batch.updateCode
stage_code WLMI.Flow.Batch.bodyCode
stage_code WLMI.Flow.Batch.fetchCode
stage_code WLMI.Flow.Batch.scanCode
stage_code WLMI.Flow.Batch.startCode
stage_code WLMI.Flow.Batch.gather
stage_code WLMI.Flow.Batch.arrayCode
stage_code WLMI.Flow.Batch.attachCode
stage_code WLMI.Flow.Batch.spreadCode
stage_code WLMI.Flow.Batch.listCode
stage_record WLMI.Flow.Batch.Press
stage_code WLMI.Flow.Batch.collectCode
stage_code WLMI.Flow.Batch.bakeCode
stage_code WLMI.Flow.Batch.fryCode
stage_code WLMI.Flow.Batch.unloadCode
stage_code WLMI.Flow.Batch.stepCode
stage_code WLMI.Flow.Batch.reader
stage_record WLMI.Flow.Line
stage_code WLMI.Flow.Top.startCode
stage_code WLMI.Flow.Top.collectCode
stage_code WLMI.Flow.Top.consumeCode
stage_code WLMI.Flow.Top.drain
stage_code WLMI.Flow.Top.endCode
stage_code WLMI.Flow.Top.consume
stage_code WLMI.Flow.Top.priming
stage_code WLMI.Chase.setCode
stage_code WLMI.Chase.Live.topCode
stage_code WLMI.Chase.Live.decodeCode
stage_code WLMI.Chase.Live.encodeCode
stage_code WLMI.Chase.Live.rtCode
stage_code WLMI.Chase.Live.lbCode
stage_code WLMI.Chase.Live.updateCode
stage_code WLMI.Chase.Live.foldCode
stage_code WLMI.Chase.Live.prepCode
stage_code WLMI.Chase.Live.replayCode
stage_code WLMI.Chase.collect
stage_code WLMI.Chase.rowsCode
stage_code WLMI.Chase.sourceCode
stage_code WLMI.Chase.finalCode
stage_code WLMI.Chase.usableCode
stage_code WLMI.Chase.toBoardCode
stage_code WLMI.Chase.sinkCode
stage_record WLMI.Chase.Handler
stage_code WLMI.Chase.Handler.site
stage_code WLMI.Chase.Handler.stateCode
stage_code WLMI.Chase.Handler.firstNode
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
set_option linter.unusedSectionVars false
set_option linter.dupNamespace false
namespace WLMI.Setup
open Twin (Tree Draw tree)
open Model

theorem Proofs.WLMI.Chase.Handler.pipelineCmd
    (C : Zone) (K : C → Type) [kf : ∀ i, Field (K i)] [kd : ∀ i, DecidableEq (K i)]
    (n h : C → ℕ) (U : C → Type) (ε j : C → ℕ) (m : ∀ i, Chase.Handler (K i) (U i) (n i) (h i) (ε i) (j i))
    (gen_3 : Ix C n) (gen_7 : Ix C j)
    (gen_8 : Records.WLMI.Chase.Handler C K U kf kd n h ε j m) :
    Emits C (fun i => tree (m i).pipelineCmd) := by
  have len : Ix C (fun i => Fintype.card (Chase.Node (n i))) :=
    (gen_3.add (gen_3.add gen_3)).change fun i => (Chase.size_eq (n i)).symm
  generate_open [WLMI.Chase.Handler.pipelineCmd, WLMI.Flow.Top.pipeline] using
    [len,gen_3,gen_7,gen_8]

end WLMI.Setup
stage_code WLMI.Chase.Handler.beginCode
stage_code WLMI.Chase.Handler.traceMeter
stage_code WLMI.Chase.Handler.code
stage_code WLMI.Panel.unitCode
stage_code WLMI.Panel.dot
stage_code WLMI.Panel.dotsCode
stage_code WLMI.Panel.dotsC
stage_code WLMI.Panel.markCode
stage_code WLMI.Panel.leftCode
stage_code WLMI.Panel.UC
stage_code WLMI.Panel.sparseCode
stage_code WLMI.Panel.rightCode
stage_code WLMI.Panel.negCode
stage_code WLMI.Panel.mixCode
stage_code WLMI.Panel.minusCode
stage_code WLMI.Panel.plusC
stage_code WLMI.Panel.mixC
stage_code WLMI.Panel.divCode
stage_code WLMI.Panel.VC
stage_code WLMI.Panel.minusC
stage_code WLMI.Panel.valueCode
stage_code WLMI.Panel.columnCode
stage_code WLMI.Panel.emptyCode
stage_code WLMI.Panel.rowCode
stage_code WLMI.Panel.pushCode
stage_code WLMI.Panel.embedCode
stage_code WLMI.Panel.extendCode
end
