import WLMI.Generator.Linear.StageHalves
import WLMI.Generator.Linear.StageHalvesData
import WLMI.Arrays.Buffer
import WLMI.Arrays.SumTree

/-! # Passing several code fragments through one generation loop -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Setup
open Twin (Tree Instruction Draw)

variable {X Y Z U V A B : SortTag}

variable {C D E : Zone} {f g h : C → ℕ} {m n a b k : ℕ}

abbrev Three := (SortTag.tree ⊠ₛ .tree ⊠ₛ .tree)
abbrev Four := (SortTag.tree ⊠ₛ Three)
abbrev trio (a b c : Twin.Tree) : Three.El := (a,b,c)
abbrev quartet (a b c d : Twin.Tree) : Four.El := (a,b,c,d)

theorem three {a b c : C → Twin.Tree}
    (p : Emits C a) (q : Emits C b) (r : Emits C c) :
    Makes C Three (fun i => trio (a i) (b i) (c i)) := Makes.pair p (Makes.pair q r)

theorem four {a b c d : C → Twin.Tree}
    (p : Emits C a) (q : Emits C b) (r : Emits C c) (s : Emits C d) :
    Makes C Four (fun i => quartet (a i) (b i) (c i) (d i)) := Makes.pair p (three q r s)

theorem unpack₃ {a b c : C → Twin.Tree} (h : Makes C Three (fun i => trio (a i) (b i) (c i))) :
    Emits C a ∧ Emits C b ∧ Emits C c ∧ True := ⟨h.fst,h.snd.fst,h.snd.snd,trivial⟩

theorem unpack₄ {a b c d : C → Twin.Tree} (h : Makes C Four (fun i => quartet (a i) (b i) (c i) (d i))) :
    Emits C a ∧ Emits C b ∧ Emits C c ∧ Emits C d ∧ True := ⟨h.fst,unpack₃ h.snd⟩

end WLMI.Setup
end

/-! # Code generation for mergesort on a non-power-of-two length -/
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
set_option linter.unusedSectionVars false
set_option linter.dupNamespace false
namespace WLMI.Setup
open Twin (Tree Draw tree)
open Model

open Reduce.Sort

theorem Proofs.WLMI.Reduce.Sort.order (C : Zone) (K : C → Type) [kf : ∀ i, Field (K i)] [kd : ∀ i, DecidableEq (K i)]
    (n m : C → ℕ) (d : ∀ i, Fin (n i)) (a : C → ℕ)
    (hp : ∀ i, 0 < m i) (hm : ∀ i, m i ≤ 2^(a i))
    (gen_3 : Ix C n) (gen_4 : Ix C m) (gen_5 : Ix C (fun i => (d i).val))
    (gen_6 : Ix C a) (short_6 : Short C a) :
    Records.WLMI.Reduce.Sort.Routine C K kf kd n m (fun i => 500*(a i+1)*m i)
      (fun i => order (d i) (a i) (hp i) (hm i)) := by
  refine ⟨Makes.halves (X:=.tree) (v:=fun i k t h e =>
    tree ((_root_.WLMI.Reduce.Sort.order (K:=K i) (m:=t) (d i) k h e).code.program))
    gen_4 gen_6 short_6 hp hm ?_ ?_ ?_,trivial⟩
  · generate_open [WLMI.Reduce.Sort.order] using [gen_3,gen_5]
  · intro D j p k hk hs
    generate_open [WLMI.Reduce.Sort.order] using [gen_3.pull p,gen_5.pull p,hk,hs]
  · intro D j p k hk hs t ht ht' he u v
    have left : Records.WLMI.Reduce.Sort.Routine D (fun i => K (j i))
        (fun i => kf (j i)) (fun i => kd (j i)) (fun i => n (j i)) (fun i => t i/2)
        (fun i => 500*(k i+1)*(t i/2))
        (fun i => _root_.WLMI.Reduce.Sort.order (d (j i)) (k i)
          (by have := ht' i; omega) (half_small (he i))) := ⟨u,trivial⟩
    have right : Records.WLMI.Reduce.Sort.Routine D (fun i => K (j i))
        (fun i => kf (j i)) (fun i => kd (j i)) (fun i => n (j i)) (fun i => t i-t i/2)
        (fun i => 500*(k i+1)*(t i-t i/2))
        (fun i => _root_.WLMI.Reduce.Sort.order (d (j i)) (k i)
          (by have := ht' i; omega) (rest_small (he i))) := ⟨v,trivial⟩
    generate_open [WLMI.Reduce.Sort.order] using [gen_3.pull p,gen_5.pull p,hk,hs,ht,
      fun i => ne_of_gt (ht' i),left,right]

stage_code WLMI.Normalize.packCode
stage_code WLMI.Reduce.Elim.liveCode
stage_code WLMI.Reduce.Elim.seekCode
stage_code WLMI.Reduce.Elim.insertCode
stage_code WLMI.Reduce.Elim.actCode
stage_code WLMI.Reduce.Elim.ingestCode
stage_code WLMI.Reduce.Elim.beginCode
stage_code WLMI.Reduce.Elim.greedyCode
stage_fixed WLMI.Reduce.groupsCode [F]
stage_code WLMI.Reduce.flatCode
stage_code WLMI.Reduce.flatten
stage_code WLMI.Reduce.collectCode
stage_fixed WLMI.Reduce.passCode [F]
stage_fixed WLMI.Reduce.pruneCode [F]
stage_code WLMI.Reduce.splitCode
stage_code WLMI.Reduce.intervalCode
stage_code WLMI.Reduce.layoutCode

end WLMI.Setup
end

/-! # Generating tournaments and their use by shortest path search -/
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
set_option linter.unusedSectionVars false
set_option linter.dupNamespace false
namespace WLMI.Setup
open Twin (Tree Draw tree)
open Model

theorem Proofs.WLMI.Fast.selector (C : Zone) (K X : C → Type)
    [kf : ∀ i, Field (K i)] [kd : ∀ i, DecidableEq (K i)]
    (m a : C → ℕ) (hp : ∀ i, 0 < m i) (hm : ∀ i, m i ≤ 2^(a i))
    (gen_4 : Ix C m) (gen_5 : Ix C a) (short_5 : Short C a) :
    Records.WLMI.Fast.TreeCost C K X kf kd m (fun i => 200*(a i+1)*m i) (fun i => 200*(a i+1))
      (fun i => Fast.selector (a i) (hp i) (hm i)) := by
  apply unpack₃
  refine Makes.halves (X:=Three) (v:=fun i k t h e =>
    let p := _root_.WLMI.Fast.selector (K:=K i) (X:=X i) (m:=t) k h e
    trio (tree p.make.program) (tree p.change.program) (tree p.best.program))
    gen_4 gen_5 short_5 hp hm ?_ ?_ ?_
  · apply three <;> generate_open [WLMI.Fast.selector] using []
  · intro D j p k hk hs
    apply three <;> generate_open [WLMI.Fast.selector] using [hk,hs]
  · intro D j p k hk hs t ht ht' he u v
    have left : Records.WLMI.Fast.TreeCost D (fun i => K (j i)) (fun i => X (j i))
        (fun i => kf (j i)) (fun i => kd (j i)) (fun i => t i/2)
        (fun i => 200*(k i+1)*(t i/2)) (fun i => 200*(k i+1))
        (fun i => _root_.WLMI.Fast.selector (k i)
          (by have := ht' i; omega) (half_small (he i))) := unpack₃ u
    have right : Records.WLMI.Fast.TreeCost D (fun i => K (j i)) (fun i => X (j i))
        (fun i => kf (j i)) (fun i => kd (j i)) (fun i => t i-t i/2)
        (fun i => 200*(k i+1)*(t i-t i/2)) (fun i => 200*(k i+1))
        (fun i => _root_.WLMI.Fast.selector (k i)
          (by have := ht' i; omega) (rest_small (he i))) := unpack₃ v
    apply three <;> generate_open [WLMI.Fast.selector] using [hk,hs,ht,
      fun i => ne_of_gt (ht' i),left,right]

end WLMI.Setup
end

/-! # Generating a persistent buffer from single-entry operations -/

set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

stage_record WLMI.Buffer.Store
stage_code WLMI.Buffer.Store.limit
stage_code WLMI.Buffer.leaf
stage_code WLMI.Buffer.loadCode
stage_code WLMI.Buffer.putCode
stage_code WLMI.Buffer.getCode
stage_code WLMI.Buffer.combine
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
set_option linter.unusedSectionVars false
set_option linter.dupNamespace false
namespace WLMI.Setup
open Twin (Tree Draw tree)
open Model

theorem Proofs.WLMI.Buffer.balanced (C : Zone) (K X : C → Type)
    [kf : ∀ i, Field (K i)] [kd : ∀ i, DecidableEq (K i)]
    (m a : C → ℕ) (hp : ∀ i, 0 < m i) (hm : ∀ i, m i ≤ 2^(a i))
    (gen_4 : Ix C m) (gen_5 : Ix C a) (short_5 : Short C a) :
    Records.WLMI.Buffer.Store C K X kf kd m (fun i => 100*(a i+1)*m i) (fun i => 100*(a i+1))
      (fun i => Buffer.balanced (a i) (hp i) (hm i)) := by
  apply unpack₃
  refine Makes.halves (X:=Three) (v:=fun i k t h e =>
    let p := _root_.WLMI.Buffer.balanced (K:=K i) (X:=X i) (m:=t) k h e
    trio (tree p.make.program) (tree p.change.program) (tree p.peek.program))
    gen_4 gen_5 short_5 hp hm ?_ ?_ ?_
  · apply three <;> generate_open [WLMI.Buffer.balanced] using []
  · intro D j p k hk hs
    apply three <;> generate_open [WLMI.Buffer.balanced] using [hk,hs]
  · intro D j p k hk hs t ht ht' he u v
    have left : Records.WLMI.Buffer.Store D (fun i => K (j i)) (fun i => X (j i))
        (fun i => kf (j i)) (fun i => kd (j i)) (fun i => t i/2)
        (fun i => 100*(k i+1)*(t i/2)) (fun i => 100*(k i+1))
        (fun i => _root_.WLMI.Buffer.balanced (k i)
          (by have := ht' i; omega) (half_small (he i))) := unpack₃ u
    have right : Records.WLMI.Buffer.Store D (fun i => K (j i)) (fun i => X (j i))
        (fun i => kf (j i)) (fun i => kd (j i)) (fun i => t i-t i/2)
        (fun i => 100*(k i+1)*(t i-t i/2)) (fun i => 100*(k i+1))
        (fun i => _root_.WLMI.Buffer.balanced (k i)
          (by have := ht' i; omega) (rest_small (he i))) := unpack₃ v
    apply three <;> generate_open [WLMI.Buffer.balanced] using [hk,hs,ht,
      fun i => ne_of_gt (ht' i),left,right]

stage_code WLMI.Buffer.Store.unload

end WLMI.Setup
end

/-! # Generating sum trees and their point updates -/

set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

stage_record WLMI.SumTree.Store
stage_code WLMI.SumTree.nodeCode
stage_code WLMI.SumTree.putCode
stage_code WLMI.SumTree.Store.limit
stage_code WLMI.SumTree.leaf
stage_code WLMI.SumTree.loadCode
stage_code WLMI.SumTree.getCode
stage_code WLMI.SumTree.combine
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
set_option linter.unusedSectionVars false
set_option linter.dupNamespace false
namespace WLMI.Setup
open Twin (Tree Draw tree)
open Model

theorem Proofs.WLMI.SumTree.balanced (C : Zone) (K : C → Type)
    [kf : ∀ i, Field (K i)] [kd : ∀ i, DecidableEq (K i)]
    (m a : C → ℕ) (hp : ∀ i, 0 < m i) (hm : ∀ i, m i ≤ 2^(a i))
    (gen_3 : Ix C m) (gen_4 : Ix C a) (short_4 : Short C a) :
    Records.WLMI.SumTree.Store C K kf kd m (fun i => 200*(a i+1)*m i) (fun i => 200*(a i+1))
      (fun i => SumTree.balanced (a i) (hp i) (hm i)) := by
  apply unpack₄
  refine Makes.halves (X:=Four) (v:=fun i k t h e =>
    let p := _root_.WLMI.SumTree.balanced (K:=K i) (m:=t) k h e
    quartet (tree p.make.program) (tree p.change.program) (tree p.peek.program) (tree p.tally.program))
    gen_3 gen_4 short_4 hp hm ?_ ?_ ?_
  · apply four <;> generate_open [WLMI.SumTree.balanced] using []
  · intro D j p k hk hs
    apply four <;> generate_open [WLMI.SumTree.balanced] using [hk,hs]
  · intro D j p k hk hs t ht ht' he u v
    have left : Records.WLMI.SumTree.Store D (fun i => K (j i))
        (fun i => kf (j i)) (fun i => kd (j i)) (fun i => t i/2)
        (fun i => 200*(k i+1)*(t i/2)) (fun i => 200*(k i+1))
        (fun i => _root_.WLMI.SumTree.balanced (k i)
          (by have := ht' i; omega) (half_small (he i))) := unpack₄ u
    have right : Records.WLMI.SumTree.Store D (fun i => K (j i))
        (fun i => kf (j i)) (fun i => kd (j i)) (fun i => t i-t i/2)
        (fun i => 200*(k i+1)*(t i-t i/2)) (fun i => 200*(k i+1))
        (fun i => _root_.WLMI.SumTree.balanced (k i)
          (by have := ht' i; omega) (rest_small (he i))) := unpack₄ v
    apply four <;> generate_open [WLMI.SumTree.balanced] using [hk,hs,ht,
      fun i => ne_of_gt (ht' i),left,right]

end WLMI.Setup
end
