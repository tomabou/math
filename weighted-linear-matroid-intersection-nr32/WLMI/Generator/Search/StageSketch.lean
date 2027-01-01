import WLMI.Generator.Search.StageOrderData

/-! # Balanced search with a supplied additive interface -/
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
set_option linter.unusedSectionVars false
set_option linter.dupNamespace false
namespace WLMI.Setup
open Twin (Tree Draw tree)
open Model

theorem Proofs.WLMI.Sketch.balanced (C : Zone) (K D Q : C → Type)
    [kf : ∀ i, Field (K i)] [kd : ∀ i, DecidableEq (K i)] [da : ∀ i, AddCommMonoid (D i)]
    (m d w : C → ℕ) (I : ∀ i, Sketch.Interface (K i) (D i) (Q i) (d i) (w i))
    (l a : C → ℕ) (hp : ∀ i, 0 < m i) (hm : ∀ i, m i ≤ 2^(a i))
    (gen_6 : Ix C m) (gen_9 : Records.WLMI.Sketch.Interface C K D Q kf kd da d w I)
    (gen_10 : Ix C l) (gen_11 : Ix C a) (short_11 : Short C a) :
    Records.WLMI.Sketch.Forest C K D Q kf kd da d w I m l
      (fun i => Sketch.cost (d i) (l i) (a i)*m i)
      (fun i => Sketch.cost (d i) (l i) (a i)) (fun i => Sketch.cost (w i) (l i) (a i))
      (fun i => Sketch.balanced (I i) (l i) (a i) (hp i) (hm i)) := by
  apply unpack₄
  refine Makes.halves (X:=Four) (v:=fun i k t h e =>
    let p := _root_.WLMI.Sketch.balanced (m:=t) (I i) (l i) k h e
    quartet (tree p.make.program) (tree p.change.program) (tree p.total.program) (tree p.lookup.program))
    gen_6 gen_11 short_11 hp hm ?_ ?_ ?_
  · apply four <;> generate_open [WLMI.Sketch.balanced] using [gen_9,gen_10]
  · intro E j p k hk hs
    have hI : Records.WLMI.Sketch.Interface E (fun i => K (j i)) (fun i => D (j i))
        (fun i => Q (j i)) (fun i => kf (j i)) (fun i => kd (j i)) (fun i => da (j i))
        (fun i => d (j i)) (fun i => w (j i)) (fun i => I (j i)) :=
      ⟨gen_9.1.pull p,gen_9.2.1.pull p,gen_9.2.2.1.pull p,trivial⟩
    apply four <;> generate_open [WLMI.Sketch.balanced] using [hk,hs,hI,gen_10.pull p]
  · intro E j p k hk hs t ht ht' he u v
    have hI : Records.WLMI.Sketch.Interface E (fun i => K (j i)) (fun i => D (j i))
        (fun i => Q (j i)) (fun i => kf (j i)) (fun i => kd (j i)) (fun i => da (j i))
        (fun i => d (j i)) (fun i => w (j i)) (fun i => I (j i)) :=
      ⟨gen_9.1.pull p,gen_9.2.1.pull p,gen_9.2.2.1.pull p,trivial⟩
    have left : Records.WLMI.Sketch.Forest E (fun i => K (j i)) (fun i => D (j i))
        (fun i => Q (j i)) (fun i => kf (j i)) (fun i => kd (j i)) (fun i => da (j i))
        (fun i => d (j i)) (fun i => w (j i)) (fun i => I (j i))
        (fun i => t i/2) (fun i => l (j i)) (fun i => Sketch.cost (d (j i)) (l (j i)) (k i)*(t i/2))
        (fun i => Sketch.cost (d (j i)) (l (j i)) (k i)) (fun i => Sketch.cost (w (j i)) (l (j i)) (k i))
        (fun i => _root_.WLMI.Sketch.balanced (I (j i)) (l (j i)) (k i)
          (by have := ht' i; omega) (half_small (he i))) := unpack₄ u
    have right : Records.WLMI.Sketch.Forest E (fun i => K (j i)) (fun i => D (j i))
        (fun i => Q (j i)) (fun i => kf (j i)) (fun i => kd (j i)) (fun i => da (j i))
        (fun i => d (j i)) (fun i => w (j i)) (fun i => I (j i))
        (fun i => t i-t i/2) (fun i => l (j i)) (fun i => Sketch.cost (d (j i)) (l (j i)) (k i)*(t i-t i/2))
        (fun i => Sketch.cost (d (j i)) (l (j i)) (k i)) (fun i => Sketch.cost (w (j i)) (l (j i)) (k i))
        (fun i => _root_.WLMI.Sketch.balanced (I (j i)) (l (j i)) (k i)
          (by have := ht' i; omega) (rest_small (he i))) := unpack₄ v
    apply four <;> generate_open [WLMI.Sketch.balanced] using [hk,hs,hI,gen_10.pull p,ht,
      fun i => ne_of_gt (ht' i),left,right]

end WLMI.Setup
