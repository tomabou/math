import Rank2.Prime.VoltAround

/-! All triangle checks in a conflicting extension involve its last vertex. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Prime
open Rank2.Internal Transfer Pencil
open scoped PowerSeries

open Rank2.Internal.Cut (AddrV SelectV Track Mask PrimeReply)
open Rank2.Internal.Star (TableW)
open Frag
variable {K : Type} [Field K] [DecidableEq K] {g : Gauge K} {m d h w n l N L : ℕ}
    {A B D : Wire} {x : A K} {y : B K} {W Z : Cells m K}
    {z : Fin d → K} {s : Support m} {o i j k : Fin m}
variable {T : Tariff m} {U V : Prop} {p q : Code A (PrimeReply m)} {r : PrimeReply m K}
variable {E : Supply d m} {need : Bool}
open Atomic
namespace Scan
open Numeric
variable {a b t : K} {u v : Fin m}
variable {p q τ σ : Fin m → Fin m}
variable {μ : Fin m → ℕ}
namespace Voltage
open Two
variable {f r : Fin m → K} {c : K}
variable {S : Set (Fin m)}
open scoped Classical


def broken (W : Cells m K) (p : Fin m → Fin m) (i j k : Fin m) :=
  Edge W i j ∧ Edge W i k ∧ Edge W j k ∧ ¬Pulse.Id W i j k (p k)

def brokenF (i j k : Fin m) : Code (Source d m) Flag :=
  both (adjacentF i j) (both (adjacentF i k) (both (adjacentF j k)
    (Atomic.fail (triF (row d m) (.addr i) (.addr j) (.addr k) (.atIdx (non d m) k)))))

theorem broken_ok (hr : Ready g h z W) (p q : Fin m → Fin m) (i j k : Fin m) :
    Tests g (brokenF i j k) ((z,W),p,q) (broken W p i j k) 65536 (roof 65536 h) := by
  apply Atomic.test (refs_low hr p q)
  · simp only [brokenF,adjacentF,row,non,both,either,opposite,Atomic.edge,Atomic.fail,
      Atomic.triF,Atomic.quadF,Atomic.linearF,Atomic.detF,Atomic.pathF,Atomic.sumF,Atomic.prodF,getH,getP,getQ,getR,box,Code.get,Code.atIdx,Code.add,Code.mul,Code.sub,cap];decide
  unfold brokenF adjacentF
  rw [val_both,edge_iff,val_both,edge_iff,val_both,edge_iff,fail_tri]; rfl

theorem reply_ok (ha : Available E T true) (hr : Ready g h z W) (hw : Rich W)
    (hp : Anchors W p q) (hs : Spread W) (hb : broken W p i j k) :
    Executes T g h 33 (dispatchPulse E i j k) ((z,W),p,q) (Check W 5 U) := by
  apply dispatched (n := 32) (e := .atIdx (non d m) k) (refs_low hr p q) (i := p k) rfl
    (by simp only [non,Code.atIdx,cap];decide)
  apply useInput hr
  exact (triangle_ok ha hr hw hs ⟨hb.2.1,hb.2.2.1,hb.1,hp.off k⟩ hb.2.2.2).imp
    (fun _ he => he.more (by decide))

def respond (E : Supply d m) (i : Fin m) : TestRefs d m :=
  Frag.seek (fun t : Pair m => brokenF i t.1 t.2)
    (fun t => dispatchPulse E i t.1 t.2) (pass E.o)

theorem respond_ok (ha : Available E T true) (hr : Ready g h z W)
    (ht : (2:K) = 0) (hw : Rich W) (hp : Anchors W p q)
    (hm : Magnitude W (radii W p) c) (hs : Spread W)
    (hh : ∃ a b, Edge W i a ∧ Edge W i b ∧ Edge W a b ∧ ¬Two.Triangle W (radii W p) i a b) :
    Executes T g h 34 (respond E i) ((z,W),p,q) (Check W 5 U) := by
  apply Executes.find (n:=33) (P := fun t => broken W p i t.1 t.2)
    (fun t => broken_ok hr p q i t.1 t.2) (by decide) (count_two m)
  · exact fun _ => reply_ok ha hr hw hp hs
  intro h
  obtain ⟨a,b,e,f,g,h'⟩ := hh
  exact (h (a,b) ⟨e,f,g,fun h => h' (of_pulse ht hm hw.standard f g e (hp.off b) h)⟩).elim

end Voltage

end Scan

end Rank2.Prime
