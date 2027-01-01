import WLMI.Generator.Search.StageOrderData

/-! # Code generation for mergesort with an external comparator -/
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
set_option linter.unusedSectionVars false
set_option linter.dupNamespace false
namespace WLMI.Setup
open Twin (Tree Draw tree)
open Model

open WLMI.Ordering

theorem Proofs.WLMI.Ordering.order (C : Zone) (K F B : C → Type)
    [kf : ∀ i, Field (K i)] [kd : ∀ i, DecidableEq (K i)] [bo : ∀ i, LinearOrder (B i)]
    (m n : C → ℕ) (key : ∀ i, Comparator (K i) (F i) (B i) (n i)) (d : ∀ i, Fin (n i)) (a : C → ℕ)
    (hp : ∀ i, 0 < m i) (hm : ∀ i, m i ≤ 2^(a i))
    (gen_6 : Ix C m) (gen_7 : Ix C n)
    (gen_8 : Records.WLMI.Ordering.Comparator C K F B kf kd bo n key)
    (gen_9 : Ix C (fun i => (d i).val))
    (gen_10 : Ix C a) (short_10 : Short C a) :
    Records.WLMI.Ordering.Routine C K F B kf kd bo n key m (fun i => 1500*(a i+1)*m i)
      (fun i => order (key i) (d i) (a i) (hp i) (hm i)) := by
  refine ⟨Makes.halves (X:=.tree) (v:=fun i k t h e =>
    tree ((_root_.WLMI.Ordering.order (K:=K i) (m:=t) (key i) (d i) k h e).code.program))
    gen_6 gen_10 short_10 hp hm ?_ ?_ ?_,trivial⟩
  · generate_open [WLMI.Ordering.order] using [gen_7,gen_8,gen_9]
  · intro D j p k hk hs
    have key' : Records.WLMI.Ordering.Comparator D (fun i => K (j i))
        (fun i => F (j i)) (fun i => B (j i)) (fun i => kf (j i))
        (fun i => kd (j i)) (fun i => bo (j i)) (fun i => n (j i))
        (fun i => key (j i)) := ⟨gen_8.1.pull p,trivial⟩
    generate_open [WLMI.Ordering.order] using [gen_7.pull p,key',gen_9.pull p,hk,hs]
  · intro D j p k hk hs t ht ht' he u v
    have key' : Records.WLMI.Ordering.Comparator D (fun i => K (j i))
        (fun i => F (j i)) (fun i => B (j i)) (fun i => kf (j i))
        (fun i => kd (j i)) (fun i => bo (j i)) (fun i => n (j i))
        (fun i => key (j i)) := ⟨gen_8.1.pull p,trivial⟩
    have left : Records.WLMI.Ordering.Routine D (fun i => K (j i))
        (fun i => F (j i)) (fun i => B (j i)) (fun i => kf (j i))
        (fun i => kd (j i)) (fun i => bo (j i)) (fun i => n (j i)) (fun i => key (j i)) (fun i => t i/2)
        (fun i => 1500*(k i+1)*(t i/2))
        (fun i => _root_.WLMI.Ordering.order (key (j i)) (d (j i)) (k i)
          (by have := ht' i; omega) (half_small (he i))) := ⟨u,trivial⟩
    have right : Records.WLMI.Ordering.Routine D (fun i => K (j i))
        (fun i => F (j i)) (fun i => B (j i)) (fun i => kf (j i))
        (fun i => kd (j i)) (fun i => bo (j i)) (fun i => n (j i)) (fun i => key (j i)) (fun i => t i-t i/2)
        (fun i => 1500*(k i+1)*(t i-t i/2))
        (fun i => _root_.WLMI.Ordering.order (key (j i)) (d (j i)) (k i)
          (by have := ht' i; omega) (rest_small (he i))) := ⟨v,trivial⟩
    generate_open [WLMI.Ordering.order] using [gen_7.pull p,key',gen_9.pull p,hk,hs,ht,
      fun i => ne_of_gt (ht' i),left,right]

end WLMI.Setup
