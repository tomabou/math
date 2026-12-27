import WLMI.ThreadBits.FitEngine
import WLMI.ThreadBits.FitLengths

/-! # The sample used by each quantile trial -/
noncomputable section
namespace WLMI.ThreadBits.Fitting
open WLMI.History WLMI.Model WLMI.WeightBits
open WLMI.Twin (tree Value)
open WLMI.PivotBits.TraceCheck (plain cat fork choose)
variable {K X : Type} [Field K] [DecidableEq K] {C : Machine K}
  {n m b c j i k t u s a d J : ℕ} {x y : V} {A B : Twin.Tree}

variable {P : Ball.Engine K m n J} {H : Ball.Flags K n J}

theorem seen (h : Buffers.Plain H) (k : ℕ) :
    plain (tree (Ball.seenCode H k).program) := by
  have blink : plain (tree (Ball.blinkCode H).program) := by
    apply choose rfl rfl
    apply cat _ rfl
    apply fork _ rfl
    exact cat rfl h.change
  have mark : plain (tree (Ball.markCode H k).program) := by
    apply choose _ rfl rfl
    apply PivotBits.TraceCheck.timesLoop rfl
    exact cat rfl blink
  apply cat _ h.unload
  apply cat _ mark
  apply fork _ rfl
  apply cat _ mark
  exact fork (cat rfl h.make) rfl

theorem outcome (h : Buffers.Plain H) :
    plain (tree (Ball.outcomeCode (m:=m) H).program) :=
  fork rfl (cat rfl (seen h _))

private theorem onlySnd (a b : V) : Value.snd (.prod a b) = b := rfl

theorem pricedSupply (L : Laws C) (j J m : ℕ)
    (hu : Lengths n b x.snd) (hk : 4+J+(b+n+(96+j)) ≤ k) :
    Provides C k (tree (Ball.supplyCode (K:=K) (n:=n) (m:=m) j J).program) x
      (fun y => Priced k y.snd.snd) := by
  obtain ⟨w,hw,he⟩ := hu
  have hr := rate L w he hk
  constructor
  · apply C.pair (C.free rfl)
    apply C.pair (C.free rfl)
    apply C.seq (C.free rfl)
    erw [C.out_snd,hw]
    exact hr.run.check
  · unfold Ball.supplyCode Build.limit
    simp only [Build.pair,Build.seq,Build.atom,Twin.tree,Twin.instruction,C.out_pair,C.out_seq,
      C.out_snd,hw,hr.run.value,onlySnd]
    exact realPrice hr.bound hk


theorem sample (L : Laws C) (hp : Engine C k P) (hh : Buffers.Plain H) (i : Fin n)
    (hu : Lengths n b x.snd) (hk : 4+J+(b+n+(96+j)) ≤ k) :
    C.safe k (tree (Ball.sampleCode P H i j).program) x := by
  apply C.seq _ (C.free (outcome hh))
  apply C.seq _ (C.free rfl)
  apply C.pair (C.free rfl)
  apply C.pair
  · have h := pricedSupply L j J m hu hk
    exact C.seq h.check (hp _ h.result)
  · obtain ⟨w,hw,he⟩ := hu
    apply C.seq (C.free rfl)
    erw [C.out_snd,hw]
    exact (radius L w he (by omega : b+n+(96+j) ≤ k)).run.check

end WLMI.ThreadBits.Fitting
