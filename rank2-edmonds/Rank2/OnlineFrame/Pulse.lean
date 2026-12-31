import Rank2.OnlineFrame.Labels
import Rank2.Forest.FrameCycle

/-! An online pulse and a cycle return a fresh dense table of labels. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 8192

namespace Rank2.OnlineFrame
open Online Forest Forest.Frame Forest.Frame.Program
variable {I J T : Type} {A B : Wire} {c a b : ℕ}

variable [Fintype I] [Fintype J] [Address I] [Address J] [Listing I] [Listing J]
  [Numbered I] [Numbered J] [Ranked I] [Ranked J] [DecidableEq I]
  {m : Bank A I J} {k : Tail A B I J}
variable {R : Input A I J} {u : Bank A I Unit} {v : Bank A Unit J} {d f : ℕ}

variable [DecidableEq J]
open Numbered

@[macro_inline] def decodeEC (h : 1024 ≤ c) :
    FF' (decode (I:=I) (J:=J)) readNames c (size I*4+5) := by
  unfold decode
  exact (markings h).play.bind (q:=fun L => Flow.send (V:=fun _ => State I J) L .snd)
    (next:=readNames) (b':=2) fun z =>
    FF'.send z EC.snd

@[macro_inline] def pulseECInternal (e : ∀ i j, EC (m i j) c a) (r : Inputs R c d)
    (x : ∀ i j, EC (u i j) c f) (y : ∀ i j, EC (v i j) c f)
    (hc : 2*a+d+3*f+1300 ≤ c) (hi : Listing.fee I ≤ 32) (hj : Listing.fee J ≤ 32)
    (h : 1024 ≤ c) (L : Labels I J) :
    FF' (pulse m R L u v) readNames c (size I*4+6) := by
  let rep := update e r x y (reportEC hi hj h) (by omega) hi hj h L
  exact (FF'.after rep (decodeEC h)).mono le_rfl (by omega)

structure PulseECInfo (A : Wire) (I J : Type) where
  m : Bank A I J
  R : Input A I J
  u : Bank A I Unit
  v : Bank A Unit J

@[noinline,nospecialize] def pulseECRun (g : Guard (PulseECInfo A I J)) (e : ∀ i j, EC (g.spec.m i j) c a) (r : Inputs g.spec.R c d)
    (x : ∀ i j, EC (g.spec.u i j) c f) (y : ∀ i j, EC (g.spec.v i j) c f)
    (hc : 2*a+d+3*f+1300 ≤ c) (hi : Listing.fee I ≤ 32) (hj : Listing.fee J ≤ 32)
    (h : 1024 ≤ c) (L : Labels I J)
    {K : Type} [Field K] [DecidableEq K] (height : K → ℕ) (data : Storage (A) K) :=
  (pulseECInternal e r x y hc hi hj h L).run height data

@[noinline,nospecialize] def pulseECPacked (g : Guard (PulseECInfo A I J)) (e : ∀ i j, EC (g.spec.m i j) c a) (r : Inputs g.spec.R c d)
    (x : ∀ i j, EC (g.spec.u i j) c f) (y : ∀ i j, EC (g.spec.v i j) c f)
    (hc : 2*a+d+3*f+1300 ≤ c) (hi : Listing.fee I ≤ 32) (hj : Listing.fee J ≤ 32)
    (h : 1024 ≤ c) (L : Labels I J) :
    FF' (pulse g.spec.m g.spec.R L g.spec.u g.spec.v) readNames c (size I*4+6) :=
  { run := fun height data => pulseECRun g e r x y hc hi hj h L height data
    ok := (pulseECInternal e r x y hc hi hj h L).ok
    same := (pulseECInternal e r x y hc hi hj h L).same }

@[macro_inline] def pulseEC (e : ∀ i j, EC (m i j) c a) (r : Inputs R c d)
    (x : ∀ i j, EC (u i j) c f) (y : ∀ i j, EC (v i j) c f)
    (hc : 2*a+d+3*f+1300 ≤ c) (hi : Listing.fee I ≤ 32) (hj : Listing.fee J ≤ 32)
    (h : 1024 ≤ c) (L : Labels I J) :
    FF' (pulse m R L u v) readNames c (size I*4+6) :=
  Guard.call (P:=fun g : PulseECInfo A I J =>
      (∀ i j, EC (g.m i j) c a) → (Inputs g.R c d) → (∀ i j, EC (g.u i j) c f) → (∀ i j, EC (g.v i j) c f) → (FF' (pulse g.m g.R L g.u g.v) readNames c (size I*4+6)))
    (fun g e r x y => pulseECPacked g e r x y hc hi hj h L)
    (PulseECInfo.mk m R u v) e r x y

@[macro_inline] def cycleEC (x : ∀ i j, EC (u i j) c f) (y : ∀ i j, EC (v i j) c f)
    (hc : 3*f+1500 ≤ c) (hi : Listing.fee I ≤ 32) (hj : Listing.fee J ≤ 32)
    (h : 1024 ≤ c) (L : Labels I J) :
    FF' (cycle L u v) readNames c (size I*4+50) := by
  let e (i : I) (j : J) : EC (unscaled A I J i j) c 0 :=
    .atIdx (.atIdx (.seq .snd .fst) i (by omega)) j (by omega)
  let a (i : I) (k : Unit) : EC (Code.seq (Code.fst (B:=Live I J)) (u i k)) c (1+f+1) := .seq .fst (x i k)
  let b (k : Unit) (j : J) : EC (Code.seq (Code.fst (B:=Live I J)) (v k j)) c (1+f+1) := .seq .fst (y k j)
  let p := pulseEC e (Inputs.read (EC.seq EC.snd EC.snd) (by omega))
    a b (by omega) hi hj h L
  let t := materialize (u:=Bank.add (unscaled A I J) (Bank.outer
    (Bank.pull (Code.fst (B:=Live I J)) u) (Bank.pull (Code.fst (B:=Live I J)) v))) (fun i j =>
    EC.add (e i j) (EC.mul (a i ()) (b () j) (by omega)) (by omega)) (by omega) hi hj
  unfold cycle
  refine FF'.mono (p.retain.bind (next:=readNames) (b':=38) (fun z => ?_)) le_rfl (by omega)
  exact FF'.send z (EC.pair (EC.seq EC.fst t) EC.snd)

end Rank2.OnlineFrame
