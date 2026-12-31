import Rank2.Prime.OpenScan

/-! If the center has a clique of neighbors, a distinguishing site gives a new open center or a direct four-site certificate. -/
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

variable {r : Fin m}

def contrast (W : Cells m K) (i j k l : Fin m) :=
  Edge W i l ∧ Far W j l ∧ Far W k l
def contrastF (i j k l : Fin m) : Code (WeightInput d m) Flag :=
  both (edgeF i l) (both (farF j l) (farF k l))
def fails (i j k l : Fin m) : Code (WeightInput d m) Flag :=
  Atomic.fail (triF .snd (.addr i) (.addr j) (.addr k) (.addr l))

theorem contrast_ok (hr : Ready g h z W) (i j k r : Fin m) :
    Tests g (contrastF i j k r) (z,W) (contrast W i j k r) 512 (roof 512 h) := by
  apply Atomic.test hr.input
  · simp only [contrastF,edgeF,edge,farF,far,ne,both,opposite,Bridge.Scene.same,
      getH,box,Code.get,Code.atIdx,cap]
    decide
  rw [contrastF,val_both,val_both,edgeF,farF,farF,edge_iff,far_iff,far_iff]
  rfl

theorem fails_ok (hr : Ready g h z W) (i j k r : Fin m) :
    Tests g (fails i j k r) (z,W) (¬Pulse.Id W i j k r) 65536 (roof 65536 h) := by
  apply Atomic.test hr.input
  · simp only [fails,Atomic.fail,either,opposite,Atomic.triF,Atomic.quadF,Atomic.linearF,Atomic.detF,Atomic.pathF,Atomic.sumF,Atomic.prodF,getH,getP,getQ,getR,box,Code.get,Code.atIdx,Code.add,Code.mul,Code.sub,cap]
    decide
  exact fail_tri ..

def alternate (E : Supply d m) (i j k l : Fin m) : Task d m :=
  .cond (fails i k j l) (inspect E i k j l) (quadruple i j k l)

theorem alternate_ok (ha : Available E T true) (hr : Ready g h z W) (hw : Rich W)
    (hs : Spread W) (ht : Triangle W i j k r) (hb : ¬Pulse.Id W i j k r)
    (hc : Pulse.Closed W k) (hh : contrast W i j k u) :
    Executes T g h 29 (alternate E i j k u) (z,W) (Check W 4 U) := by
  obtain ⟨t,hj,hk⟩ := hh
  apply Executes.branch (n := 28) (fails_ok hr i k j u) (by decide)
  · intro he
    exact inspect_ok ha hr hw ⟨ht.base,hw.standard.back ht.right,ht.left,hj⟩ he
      (Pulse.get_open hw.prime hc ht.right)
  intro he
  exact (four i j k u le_rfl (fun _ hm hi hj' hk' hu =>
    hb (change_center hw hs ht t hk hj (not_not.mp he) hm hi hj' hk' hu))).mono (by decide)

def closed (E : Supply d m) (i j k : Fin m) : Task d m :=
  Frag.seek (contrastF i j k) (alternate E i j k)
    (Frag.seek (contrastF j i k) (alternate E j i k) (stop E.o))

theorem closed_ok (ha : Available E T true) (hr : Ready g h z W) (hw : Rich W)
    (hs : Spread W) (ht : Triangle W i j k r) (hb : ¬Pulse.Id W i j k r)
    (hc : Pulse.Closed W k) :
    Executes T g h 31 (closed E i j k) (z,W) (Check W 4 U) := by
  apply Executes.find (n := 30) (contrast_ok hr i j k) (by decide) (count_one m)
  · intro u hu
    exact (alternate_ok ha hr hw hs ht hb hc hu).mono (by decide)
  intro h
  apply Executes.find (n := 29) (contrast_ok hr j i k) (by decide) (count_one m)
  · intro u hu
    have he : Triangle W j i k r := ⟨ht.right,ht.left,hw.standard.back ht.base,ht.far⟩
    exact alternate_ok ha hr hw hs he
      (fun ha => hb (ha.reverse hw.standard he.base ht.right ht.left)) hc hu
  intro h'
  rcases Pulse.distinguish hw.prime hc ht.left ht.right ht.base with ⟨u,he⟩|⟨u,he⟩
  · exact (h u he).elim
  exact (h' u he).elim

def triangle (E : Supply d m) (i j k r : Fin m) : Task d m :=
  Frag.seek (fun s : Fin m × Fin m => testFork k s.1 s.2)
    (fun s => explore E i j k r s.1 s.2) (closed E i j k)

theorem triangle_ok (ha : Available E T true) (hr : Ready g h z W) (hw : Rich W)
    (hs : Spread W) (ht : Triangle W i j k r) (hb : ¬Pulse.Id W i j k r) :
    Executes T g h 32 (triangle E i j k r) (z,W) (Check W 4 U) := by
  apply Executes.find (n := 31) (P := fun v => Fork W k v.1 v.2)
    (fun v => testFork_ok hr k v.1 v.2) (by decide) (count_two m)
  · intro v hv
    exact (explore_ok ha hr hw ht hb hv).mono (by decide)
  intro hn
  apply closed_ok ha hr hw hs ht hb
  apply Pulse.not_open
  rintro ⟨a,b,e,f,g⟩
  exact hn (a,b) ⟨e,f,g⟩

end Scan

end Rank2.Prime
