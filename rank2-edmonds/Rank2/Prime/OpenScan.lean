import Rank2.Prime.Coefficients

/-! Finding a certificate when a triangle equation fails at a site with two nonadjacent neighbors. -/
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

def testFork (k a b : Fin m) : Code (WeightInput d m) Flag :=
  both (edgeF a k) (both (edgeF b k) (farF a b))

theorem testFork_ok (hr : Ready g h z W) (k a b : Fin m) :
    Tests g (testFork k a b) (z,W) (Fork W k a b) 512 (roof 512 h) := by
  apply Atomic.test hr.input
  · simp only [testFork,edgeF,edge,farF,far,ne,both,opposite,Bridge.Scene.same,
      getH,box,Code.get,Code.atIdx,cap]
    decide
  rw [testFork,val_both,val_both,edgeF,edgeF,farF,edge_iff,edge_iff,far_iff]
  exact ⟨fun h => ⟨h.1,h.2.1,h.2.2⟩,fun h => ⟨h.left,h.right,h.far⟩⟩

def explore (E : Supply d m) (i j k l a b : Fin m) : Task d m :=
  travel E (triF .snd (.addr i) (.addr j) (.addr k) (.addr l)) 3 a b k (intact E)

variable {r : Fin m}

theorem explore_ok (ha : Available E T true) (hr : Ready g h z W) (hw : Rich W)
    (ht : Triangle W i j k r) (hb : ¬Pulse.Id W i j k r) (hf : Fork W k u v) :
    Executes T g h 27 (explore E i j k r u v) (z,W) (Check W 4 U) := by
  apply travel_ok (Y := fun t => Rich (shift W k t)) (L := 23) (n := 3)
    ha hr hw.standard (triF_eq (A := WeightInput d m) .snd (.addr i) (.addr j) (.addr k) (.addr r) (z,W)) _ (badTri hb) (by decide) (by decide)
  · intro t hs _ ht
    exact intact_ok ha ht hw.prime hw.full hs
  · intro t hs hd hz _ hm hu hv hk
    exact hs.tri hw hz ht hf hd hm hu hv hk
  simp only [Atomic.triF,Atomic.quadF,Atomic.linearF,Atomic.detF,Atomic.pathF,Atomic.sumF,Atomic.prodF,getH,getP,getQ,getR,box,Code.get,Code.atIdx,Code.add,Code.mul,Code.sub,cap]; decide

def inspect (E : Supply d m) (i j k l : Fin m) : Task d m :=
  Frag.seek (fun s : Fin m × Fin m => testFork k s.1 s.2)
    (fun s => explore E i j k l s.1 s.2) (pass E.o)

theorem inspect_ok (ha : Available E T true) (hr : Ready g h z W) (hw : Rich W)
    (ht : Triangle W i j k r) (hb : ¬Pulse.Id W i j k r) (ho : Pulse.Open W k) :
    Executes T g h 28 (inspect E i j k r) (z,W) (Check W 4 U) := by
  apply Executes.find (n := 27) (P := fun v => Fork W k v.1 v.2)
    (fun v => testFork_ok hr k v.1 v.2) (by decide) (count_two m)
  · intro _ hf; exact explore_ok ha hr hw ht hb hf
  intro hn
  obtain ⟨a,b,e,f,g⟩ := ho
  exact (hn (a,b) ⟨e,f,g⟩).elim

def differences (E : Supply d m) (k i j : Fin m) : Task d m :=
  travel E (pairF .snd (.addr i) (.addr j) (.addr k)) 3 i j k (intact E)

theorem differences_ok (ha : Available E T true) (hr : Ready g h z W) (hw : Rich W)
    (hn : Far W k i) (hn' : Far W k j) (hb : ¬atPair W k i j) :
    Executes T g h 27 (differences E k i j) (z,W) (Check W 4 U) := by
  apply travel_ok (Y := fun t => Rich (shift W k t)) (L := 23) (n := 3)
    ha hr hw.standard (pairF_eq (A := WeightInput d m) .snd (.addr i) (.addr j) (.addr k) (z,W)) _ (badPair hb) (by decide) (by decide)
  · intro t hs _ ht
    exact intact_ok ha ht hw.prime hw.full hs
  · intro t hs hd hz
    exact (hs.pair hw hz hn hn' hd).elim
  simp only [pairF,Atomic.sumF,Atomic.prodF,getP,getR,box,Code.get,Code.atIdx,Code.add,Code.mul,
    Code.sub,cap]; decide

end Scan

end Rank2.Prime
