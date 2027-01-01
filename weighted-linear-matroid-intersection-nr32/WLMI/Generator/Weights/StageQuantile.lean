import WLMI.Generator.Weights.StageBall

/-! # Compiling the quantile loop with its sampling routine stored once -/
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
set_option linter.unusedSectionVars false
set_option linter.dupNamespace false
namespace WLMI.Setup
open Twin (Tree Draw tree)
open Model

theorem Proofs.WLMI.Ball.measureCode (C : Zone) (K : C → Type) [kf : ∀ i, Field (K i)] [kd : ∀ i, DecidableEq (K i)]
    (m n J : C → ℕ) (P : ∀ i, Ball.Engine (K i) (m i) (n i) (J i))
    (B : ∀ i, Ball.Flags (K i) (n i) (J i)) (d : ∀ i, Fin (n i)) (b k : C → ℕ)
    (gen_3 : Ix C m) (gen_4 : Ix C n) (gen_5 : Ix C J)
    (gen_6 : Records.WLMI.Ball.Engine C K kf kd m n J P)
    (gen_7 : Records.WLMI.Buffer.Store C K (fun _ => Bool) kf kd n
      (fun i => 100*(J i+1)*n i) (fun i => 100*(J i+1)) B)
    (gen_8 : Ix C (fun i => (d i).val)) (gen_9 : Ix C b)
    (gen_10 : Ix C k) (allow_10 : Allows C k) :
    Emits C (fun i => tree (Ball.measureCode (P i) (B i) (d i) (b i) (k i)).program) := by
  have sample := Proofs.WLMI.Ball.sampleCode C K kf kd m n J P B d b
    gen_3 gen_4 gen_5 gen_6 gen_7 gen_8 gen_9
  have more := Proofs.WLMI.Ball.moreCode C K kf kd m n gen_4
  refine Makes.repeatWith (Y:=.tree) (v:=fun i t =>
    tree (_root_.WLMI.Ball.measureCode (P i) (B i) (d i) (b i) t).program)
    gen_10.run allow_10 ?_ (Makes.pair sample more) ?_
  · generate_open [WLMI.Ball.measureCode] using [gen_4,sample]
  · intro D j t cap u
    have h₁ : Emits D (fun i => tree (_root_.WLMI.Ball.sampleCode (P (j i)) (B (j i)) (d (j i))
        (b (j i))).program) := cap.fst
    have h₂ : Emits D (fun i => tree (_root_.WLMI.Ball.moreCode (K:=K (j i)) (m:=m (j i))
        (n:=n (j i))).program) := cap.snd
    generate_open [WLMI.Ball.measureCode] using [h₁,h₂,u]

stage_code WLMI.Ball.quantileCode
stage_code WLMI.Ball.device
stage_code WLMI.Ball.largeCode
stage_code WLMI.Ball.prepareCode
stage_code WLMI.Ball.treeCode
stage_code WLMI.Flag.letterCode
stage_code WLMI.Flag.drawCode
stage_code WLMI.Flag.randomize
stage_code WLMI.Flag.offerCode
stage_code WLMI.Flag.answerCode
stage_code WLMI.Flag.downUp
stage_code WLMI.Flag.priority
stage_code WLMI.Flag.arrangeCode
stage_code WLMI.Flag.rearrangeCode
stage_code WLMI.Flag.onAskCode
stage_code WLMI.Flag.sortIn
stage_code WLMI.Flag.recolorCode
stage_code WLMI.Flag.onReplyCode
stage_code WLMI.Flag.sortOut
stage_code WLMI.Flag.sorted
stage_code WLMI.Flag.liftPriceCode
stage_code WLMI.Flag.addPaint
stage_code WLMI.Flag.rewriteCode
stage_code WLMI.Flag.combineCode
stage_code WLMI.Flag.graftCode

end WLMI.Setup
