import WLMI.Generator.Search.StageConga
import WLMI.Generator.Linear.StageHalves

/-! # Generating the operations on exponentially growing buckets -/
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
set_option linter.unusedSectionVars false
set_option linter.dupNamespace false
namespace WLMI.Setup
open Twin (Tree Draw tree)
open Model

theorem Proofs.WLMI.Conga.emptyCode (C : Zone) (K X : C → Type) [kf : ∀ i, Field (K i)]
    (m d l h S : C → ℕ) [kd : ∀ i, DecidableEq (K i)]
    (J : ∀ i, Conga.Device (K i) (X i) (d i) (m i) (S i) (h i) (l i)) (k b : C → ℕ)
    (gen_10 : Ix C k) (short_10 : Short C k) (gen_11 : Ix C b) :
    Emits C (fun i => tree (Conga.emptyCode (J i) (k i) (b i)).program) := by
  apply Makes.doubling (X:=.tree)
    (v:=fun i a x => tree (_root_.WLMI.Conga.emptyCode (J i) a x).program) gen_10 short_10 gen_11
  · intro D j p x hx
    generate_open [WLMI.Conga.emptyCode] using [hx]
  · intro D j p a ha hs x hx u
    generate_open [WLMI.Conga.emptyCode] using [hx,ha,hs,u]

theorem Proofs.WLMI.Conga.pickCode (C : Zone) (K X : C → Type) [kf : ∀ i, Field (K i)]
    (m d l h S : C → ℕ) [kd : ∀ i, DecidableEq (K i)]
    (J : ∀ i, Conga.Device (K i) (X i) (d i) (m i) (S i) (h i) (l i)) (k b : C → ℕ)
    (gen_9 : Records.WLMI.Conga.Device C K X kf kd d m S h l J)
    (gen_10 : Ix C k) (short_10 : Short C k) (gen_11 : Ix C b) :
    Emits C (fun i => tree (Conga.pickCode (J i) (k i) (b i)).program) := by
  apply Makes.doubling (X:=.tree)
    (v:=fun i a x => tree (_root_.WLMI.Conga.pickCode (J i) a x).program) gen_10 short_10 gen_11
  · intro D j p x hx
    generate_open [WLMI.Conga.pickCode] using [lift_stage gen_9 along p,hx]
  · intro D j p a ha hs x hx u
    generate_open [WLMI.Conga.pickCode] using [lift_stage gen_9 along p,hx,ha,hs,u]

theorem Proofs.WLMI.Conga.sendCode (C : Zone) (K X : C → Type) [kf : ∀ i, Field (K i)]
    (m d l h S : C → ℕ) [kd : ∀ i, DecidableEq (K i)]
    (J : ∀ i, Conga.Device (K i) (X i) (d i) (m i) (S i) (h i) (l i)) (k b : C → ℕ)
    (gen_9 : Records.WLMI.Conga.Device C K X kf kd d m S h l J)
    (gen_10 : Ix C k) (short_10 : Short C k) (gen_11 : Ix C b) :
    Emits C (fun i => tree (Conga.sendCode (J i) (k i) (b i)).program) := by
  apply Makes.doubling (X:=.tree)
    (v:=fun i a x => tree (_root_.WLMI.Conga.sendCode (J i) a x).program) gen_10 short_10 gen_11
  · intro D j p x hx
    generate_open [WLMI.Conga.sendCode] using [lift_stage gen_9 along p,hx]
  · intro D j p a ha hs x hx u
    generate_open [WLMI.Conga.sendCode] using [lift_stage gen_9 along p,hx,ha,hs,u]

theorem Proofs.WLMI.Conga.purgeCode (C : Zone) (K X : C → Type) [kf : ∀ i, Field (K i)]
    (m d l h S : C → ℕ) [kd : ∀ i, DecidableEq (K i)]
    (J : ∀ i, Conga.Device (K i) (X i) (d i) (m i) (S i) (h i) (l i)) (k b : C → ℕ)
    (gen_9 : Records.WLMI.Conga.Device C K X kf kd d m S h l J)
    (gen_10 : Ix C k) (short_10 : Short C k) (gen_11 : Ix C b) :
    Emits C (fun i => tree (Conga.purgeCode (J i) (k i) (b i)).program) := by
  apply Makes.doubling (X:=.tree)
    (v:=fun i a x => tree (_root_.WLMI.Conga.purgeCode (J i) a x).program) gen_10 short_10 gen_11
  · intro D j p x hx
    generate_open [WLMI.Conga.purgeCode] using [lift_stage gen_9 along p,hx]
  · intro D j p a ha hs x hx u
    generate_open [WLMI.Conga.purgeCode] using [lift_stage gen_9 along p,hx,ha,hs,u]

stage_code WLMI.Conga.batchCode

end WLMI.Setup
