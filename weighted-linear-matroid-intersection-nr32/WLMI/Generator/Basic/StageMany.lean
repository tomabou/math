import WLMI.Generator.Search.StageLayerData
import WLMI.Generator.Linear.StageHalves

/-! # Compiling the coefficient and weight scaling loops -/
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
set_option linter.unusedSectionVars false
set_option linter.dupNamespace false
namespace WLMI.Setup
open Twin (Tree Draw tree)
open Model

theorem Proofs.WLMI.Normalize.build (C : Zone) (K : C → Type) [kf : ∀ i, Field (K i)]
    (r n : C → ℕ) [kd : ∀ i, DecidableEq (K i)] (L : C → ℕ)
    (P : ∀ i, Gauss.Scheme (K i) (2*(r i+r i)) (L i)) (hL : ∀ i, 0 < L i)
    (hr : ∀ i, 0 < r i) (hn : ∀ i, r i ≤ n i)
    (gen_2 : Ix C r) (gen_3 : Ix C n)
    (gen_6 : Records.WLMI.Gauss.Scheme C K (fun i => 2*(r i+r i)) L P) :
    Records.WLMI.Normalize.Builder C K kf kd r n (fun i => Normalize.time (L i) (n i) (r i))
      (fun i => Normalize.build (P i) (hL i) (hr i) (hn i)) := by
  have small : Records.WLMI.Gauss.Scheme C K (fun i => 2*r i) L
      (fun i => ⟨fun m hm hu => (P i).products m hm (by omega)⟩) :=
    fun D j p m hm hu => gen_6 D j p m hm (fun i => (hu i).trans (Nat.mul_le_mul_left _ (Nat.le_add_right ..)))
  generate_open [WLMI.Normalize.build] using [gen_2,gen_3,gen_6,small]

stage_fixed WLMI.Layer.method [P]
stage_code WLMI.Model.Build.bn
stage_code WLMI.Model.Build.beqB
stage_code WLMI.Model.Build.bandB
stage_code WLMI.Model.Build.colorTag
stage_code WLMI.Model.Build.borB
stage_code WLMI.Model.Build.rt
stage_code WLMI.Model.Build.rd
stage_code WLMI.Model.Build.rn
stage_code WLMI.Model.Build.colorTable
stage_code WLMI.Model.Build.rlt
stage_code WLMI.Model.Build.tagC
stage_code WLMI.Model.Build.colorUntag
stage_code WLMI.Model.Build.untagC
stage_code WLMI.Model.Build.locateC
stage_code WLMI.Model.Build.atColor
stage_code WLMI.Model.Build.rabs
stage_code WLMI.Flag.decodeCode
stage_code WLMI.Flag.frontCode
stage_code WLMI.Flag.siteCode
stage_code WLMI.Flag.priceCode
stage_code WLMI.Flag.finalCode

theorem Proofs.WLMI.Flag.powerOfTwo (C : Zone) (K X : C → Type) [_kf : ∀ i, Field (K i)]
    [_kd : ∀ i, DecidableEq (K i)] (k : C → ℕ) (gen_4 : Ix C k) (short_4 : Short C k) :
    Emits C (fun i => tree (Flag.powerOfTwo (K:=K i) (X:=X i) (k i)).program) := by
  refine Makes.iterate (Y:=.tree)
    (v:=fun i a => tree (_root_.WLMI.Flag.powerOfTwo (K:=K i) (X:=X i) a).program)
    gen_4.run short_4 ?_ ?_
  · generate_open [WLMI.Flag.powerOfTwo] using []
  · intro D j p a ha hb he u
    generate_open [WLMI.Flag.powerOfTwo] using [ha,hb,u]

stage_code WLMI.Flag.partitionCode
stage_code WLMI.Flag.coloredCode
stage_code WLMI.Flag.sendCode
stage_code WLMI.Flag.sumScan
stage_code WLMI.Flag.everyCost
stage_code WLMI.Flag.highCode
stage_code WLMI.Flag.countCode
stage_code WLMI.Flag.lexCode
stage_code WLMI.Flag.boundariesCode
stage_code WLMI.Flag.recordCode
stage_code WLMI.Flag.groupCode
stage_code WLMI.Flag.pathCode
stage_code WLMI.Flag.fixCode
stage_code WLMI.Flag.adjacentCode
stage_code WLMI.Flag.offsetCode
stage_code WLMI.Flag.touchCode
stage_code WLMI.Flag.fillFamily
stage_code WLMI.Flag.cutCode
stage_code WLMI.Flag.invCode
stage_code WLMI.Flag.composeCols
stage_code WLMI.Flag.multiplyFamily
stage_code WLMI.Flag.chartCode
stage_code WLMI.Flag.grossCode
stage_code WLMI.Flag.normalizeCode
stage_code WLMI.Flag.supportCode
stage_code WLMI.Flag.loV
stage_code WLMI.Flag.cropCode
stage_code WLMI.Flag.quotientCode
stage_code WLMI.Flag.hiV
stage_code WLMI.Flag.tailCode
stage_code WLMI.Flag.headCode
stage_code WLMI.Flag.catCode
stage_code WLMI.Flag.formCode
stage_code WLMI.Flag.frameCode
stage_code WLMI.Flag.ratesCode
stage_code WLMI.Flag.catPCode
stage_code WLMI.Flag.stretchCode
stage_code WLMI.Flag.rowCode
stage_code WLMI.Flag.extendedCode
stage_code WLMI.Flag.fullZCode
stage_code WLMI.Flag.shadeCode
stage_code WLMI.Flag.pivotNoteCode
stage_code WLMI.LV.Jet.after

end WLMI.Setup
end

/-! # Compiling an amortized loop, including its entire coin space -/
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

theorem manyGenerates (C : Zone) (K X Y D : C → Type) [_kf : ∀ i, Field (K i)]
    [_kd : ∀ i, DecidableEq (K i)] (a b : C → ℕ)
    (g : ∀ i, D i × Y i → Y i) (f : ∀ i, X i → Y i)
    (p : ∀ i, Jet (K i) (X i) ((X i × D i) ⊕ Y i))
    (A : ∀ i, Build (K i) (g i) (a i)) (B : ∀ i, Build (K i) (f i) (b i))
    (k : C → ℕ)
    (gen_10 : Launch C (fun i => draw (p i).tape) (fun i => tree (p i).body))
    (gen_11 : Emits C (fun i => tree (A i).program))
    (gen_12 : Emits C (fun i => tree (B i).program))
    (gen_13 : Ix C k) (allow_13 : Allows C k) :
    Launch C (fun i => draw ((p i).many (A i) (B i) (k i)).tape)
      (fun i => tree ((p i).many (A i) (B i) (k i)).body) := by
  apply Launch.separate
  apply Makes.repeatWith (Y:=.draw ⊠ₛ .tree)
    (v:=fun i t => (draw ((p i).many (A i) (B i) t).tape,tree ((p i).many (A i) (B i) t).body))
    gen_13.run allow_13 _ (Makes.pair gen_10.bundle gen_11)
  · intro E j t cap u
    have hp : Launch E (fun i => draw (p (j i)).tape) (fun i => tree (p (j i)).body) :=
      Launch.separate cap.fst
    have hA : Emits E (fun i => tree (A (j i)).program) := cap.snd
    have hu : Launch E (fun i => draw ((p (j i)).many (A (j i)) (B (j i)) (t i)).tape)
        (fun i => tree ((p (j i)).many (A (j i)) (B (j i)) (t i)).body) := Launch.separate u
    have hv : Launch E
        (fun i => draw ((p (j i)).link (((p (j i)).many (A (j i)) (B (j i)) (t i)).after (A (j i)))).tape)
        (fun i => tree ((p (j i)).link (((p (j i)).many (A (j i)) (B (j i)) (t i)).after (A (j i)))).body) := by
      generate_from [hp,hA,hu]
    exact hv.bundle.change fun i => congrArg (fun z : Jet (K (j i)) (X (j i)) (Y (j i)) =>
      (draw z.tape,tree z.body)) (Jet.many.eq_2 _ _ _ _).symm
  · have hb : Launch C (fun i => draw (Jet.plain (B i)).tape)
        (fun i => tree (Jet.plain (B i)).body) := by generate_from [gen_12]
    exact hb.bundle.change fun i => congrArg (fun z : Jet (K i) (X i) (Y i) =>
      (draw z.tape,tree z.body)) (Jet.many.eq_1 _ _ _).symm

theorem Proofs.WLMI.LV.Jet.many (C : Zone) (K X Y D : C → Type) [_kf : ∀ i, Field (K i)]
    [_kd : ∀ i, DecidableEq (K i)] (a b : C → ℕ)
    (g : ∀ i, D i × Y i → Y i) (f : ∀ i, X i → Y i)
    (p : ∀ i, Jet (K i) (X i) ((X i × D i) ⊕ Y i))
    (A : ∀ i, Build (K i) (g i) (a i)) (B : ∀ i, Build (K i) (f i) (b i))
    (k : C → ℕ)
    (gen_10 : Launch C (fun i => draw (p i).tape) (fun i => tree (p i).body))
    (gen_11 : Emits C (fun i => tree (A i).program))
    (gen_12 : Emits C (fun i => tree (B i).program))
    (gen_13 : Ix C k) (allow_13 : Allows C k) :
    Launch C (fun i => draw ((p i).many (A i) (B i) (k i)).tape)
      (fun i => tree ((p i).many (A i) (B i) (k i)).body) := by
  exact @manyGenerates C K X Y D _kf _kd a b g f p A B k gen_10 gen_11 gen_12 gen_13 allow_13

end WLMI.Setup
end
