import WLMI.Generator.Weights.StageBall

/-! # Shared bits across a computed number of price refinements -/
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
set_option linter.unusedSectionVars false
set_option linter.dupNamespace false
namespace WLMI.Setup
open Twin (Tree Draw tree)
open Model

theorem Proofs.WLMI.Rapid.allDigits (C : Zone) (K : C → Type) [kf : ∀ i, Field (K i)] [kd : ∀ i, DecidableEq (K i)]
    (m n r k h l N : C → ℕ)
    (J : ∀ i, Rapid.Kit (K i) (r i) (n i) (N i) (h i) (k i) (l i))
    (static_M : MM.Shapes) (A : ∀ i, Normalize.Builder (K i) (r i) (n i) (m i)) (g : C → ℕ)
    (gen_4 : Ix C n) (gen_5 : Ix C r) (gen_6 : Ix C k) (short_6 : Short C k)
    (gen_8 : Ix C l) (gen_9 : Ix C N)
    (gen_10 : Records.WLMI.Rapid.Kit C K kf kd r n N h k l J)
    (gen_12 : Records.WLMI.Normalize.Builder C K kf kd r n m A)
    (gen_13 : Ix C g) (short_13 : Short C g) :
    Emits C (fun i => tree (Rapid.allDigits (J i) static_M (A i) (g i))) := by
  have z := Proofs.WLMI.Rapid.initial C K kf kd n r k h l N J static_M
    gen_4 gen_5 gen_6 short_6 gen_8 gen_9 gen_10
  have s := Proofs.WLMI.Rapid.extra C K kf kd m n r k h l N J static_M A
    gen_4 gen_5 gen_6 short_6 gen_8 gen_9 gen_10 gen_12
  refine Makes.iterate (Y:=.tree)
    (v:=fun i t => tree (_root_.WLMI.Rapid.allDigits (J i) static_M (A i) t))
    gen_13.run short_13 ?_ ?_
  · exact z.change fun i => by rw [_root_.WLMI.Rapid.allDigits]
  · intro D j p t _ _ _ u
    exact (Emits.seq (Emits.pair u (Emits.leaf .snd)) (s.pull p)).change fun i => by
      rw [_root_.WLMI.Rapid.allDigits]
      rfl

stage_code WLMI.Offer.sumCode
stage_code WLMI.Offer.pricesCode
stage_code WLMI.Offer.goodCode
stage_code WLMI.Offer.agreeCode
stage_code WLMI.Offer.pretestCode
stage_code WLMI.Offer.acceptsCode
stage_code WLMI.Rapid.device
stage_fixed WLMI.Flag.leadingJet [M,P]
stage_code WLMI.Flag.digitInput
stage_code WLMI.Flag.noteCode
stage_code WLMI.Flag.publishCode
stage_fixed WLMI.Flag.digitSplit [M,P]
end WLMI.Setup
