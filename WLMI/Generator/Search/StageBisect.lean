import WLMI.Generator.Search.StageThree

/-! # Generating the binary-search decisions -/
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
set_option linter.unusedSectionVars false
set_option linter.dupNamespace false
namespace WLMI.Setup
open Twin (Tree Draw tree)
open Model

theorem Proofs.WLMI.Bisect.searchCode (C : Zone) (K X : C → Type)
    [_kf : ∀ i, Field (K i)] [_kd : ∀ i, DecidableEq (K i)]
    (a n : C → ℕ) (F : ∀ i, X i → Fin (n i) → Bool)
    (p : ∀ i, Build (K i) (fun z : X i × Fin (n i) => F i z.1 z.2) (a i)) (h : C → ℕ)
    (gen_5 : Ix C n) (gen_7 : Emits C (fun i => tree (p i).program))
    (gen_8 : Ix C h) (short_8 : Short C h) :
    Emits C (fun i => tree (Bisect.searchCode (p i) (h i)).program) := by
  refine Makes.iterate (Y:=.tree)
    (v:=fun i k => tree (_root_.WLMI.Bisect.searchCode (p i) k).program)
    gen_8.run short_8 ?_ ?_
  · generate_open [WLMI.Bisect.searchCode] using []
  · intro D j w k hk hs he u
    generate_open [WLMI.Bisect.searchCode] using [gen_5.pull w,gen_7.pull w,hk,hs,u]

stage_code WLMI.Bisect.code
stage_code WLMI.Ribbon.strandCode
stage_code WLMI.Ribbon.plantCode
stage_code WLMI.Ribbon.loadCode
stage_code WLMI.Ribbon.sumCode
stage_code WLMI.Ribbon.eraseCode
stage_code WLMI.Ribbon.testCode
stage_code WLMI.Ribbon.pickCode
stage_code WLMI.Ranks.cmp
stage_code WLMI.Ranks.earlierCode
stage_code WLMI.Ranks.totalCode
stage_code WLMI.Ranks.countCode
stage_code WLMI.Ranks.rowCode
stage_code WLMI.Ranks.columnCode
stage_code WLMI.Portal.keysCode
stage_code WLMI.Portal.refreshCode
stage_code WLMI.Portal.patchOne
stage_code WLMI.Portal.patchCode
stage_code WLMI.Portal.restoreCode
stage_code WLMI.LV.Jet.toss
stage_code WLMI.Portal.rows
stage_code WLMI.Portal.prepare
stage_code WLMI.Portal.restart
stage_code WLMI.Portal.initialCode
stage_code WLMI.Portal.middleCode
stage_code WLMI.Portal.run
stage_code WLMI.Spine.basisCode
stage_code WLMI.Spine.rowCode
stage_code WLMI.Spine.blueCode
stage_code WLMI.Spine.materialCode
stage_code WLMI.Spine.fullCode
stage_code WLMI.Spine.factorsCode
stage_code WLMI.Spine.arrangeCode
stage_code WLMI.Spine.enumerateCode
stage_code WLMI.Spine.entriesCode
stage_record WLMI.Spine.Kit
stage_code WLMI.Spine.kit
stage_code WLMI.Spine.rightCode

end WLMI.Setup
