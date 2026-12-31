import Rank2.Prime.Picture

/-! Three-, four- or five-site response to a failed tree constraint. -/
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

def dispatchPulse (E : Supply d m) (i j k : Fin m) : TestRefs d m :=
  address (.atIdx (non d m) k) (fun r => viaInput (triangle E i j k r)) E.o

theorem dispatchPulse_ok (ha : Available E T true) (hr : Ready g h z W) (hw : Picture W)
    (hp : Anchors W p q) (e : Edge W i k) (f : Edge W k j)
    (g' : Edge W i j) (hb : ¬Pulse.Id W i j k (p k)) :
    Executes T g h 33 (dispatchPulse E i j k) ((z,W),p,q) (Check W 5 U) := by
  have hh := hw.valid e f g'
  apply dispatched (n := 32) (e := .atIdx (non d m) k) (refs_low hr p q) (i := p k) rfl
    (by simp only [non,Code.atIdx,cap];decide)
  apply useInput hr
  exact (triangle_ok ha hr hh.1 hh.2 ⟨e,hw.standard.back f,g',hp.off k⟩ hb).imp
    (fun _ he => he.more (by decide))

def adjacentF (i j : Fin m) : Code (Source d m) Flag := edge (row d m) (.addr i) (.addr j)

theorem adjacent_ok (hr : Ready g h z W) (p q : Fin m → Fin m) (i j : Fin m) :
    Tests g (adjacentF i j) ((z,W),p,q) (Edge W i j) 64 (roof 64 h) := by
  apply Atomic.test (refs_low hr p q)
  · simp only [adjacentF,row,edge,opposite,getH,box,Code.get,Code.atIdx,cap];decide
  exact edge_iff ..

def action (need : Bool) (E : Supply d m) (i j k r : Fin m) : TestRefs d m :=
  if need then
    .cond (adjacentF k j)
      (.cond (adjacentF i j) (dispatchPulse E i j k) (localOrMove E i j k))
      (quadruple i j k r)
  else stop E.o

theorem action_ok {r : Fin m} (ha : Available E T need) (hr : Ready g h z W)
    (hw : Picture W) (hp : Anchors W p q) (he : error W p i j k r) :
    Executes T g h 109 (action need E i j k r) ((z,W),p,q) (Check W (slots need) U) := by
  cases need
  · exact (decline _ (failed hw hp he)).mono (by decide)
  obtain ⟨e,he⟩ := he
  apply Executes.branch (n := 108) (adjacent_ok hr p q k j) (by decide)
  · intro f
    have hv := (he.resolve_right (fun h => f h.1)).2
    apply Executes.branch (n := 107) (adjacent_ok hr p q i j) (by decide)
    · intro g
      exact (dispatchPulse_ok ha hr hw hp e f g
        (hv.resolve_right (fun h => g h.1.2)).2).mono (by decide)
    intro g
    obtain ⟨hn,hb⟩ := hv.resolve_left (fun h => g h.1)
    exact localOrMove_ok ha hr hw.standard hw.prime hw.kind hp hn e (hw.standard.back f)
      (.inr (.inr hb))
  intro hf
  obtain ⟨u,v,g,a,hh⟩ := he.resolve_left (fun h => hf h.1)
  exact (four i j k r (by decide) (fun _ => fourth_failure hw e u v g a hh)).mono (by decide)

end Scan

end Rank2.Prime
