import Rank2.Prime.Incline

/-! A failed slope yields a triple or one of two triangles with failed variation. -/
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
open Voltage (radii radiusF)
variable {c : K}


def slopeReply (E : Supply d m) (i j k : Fin m) : TestRefs d m :=
  .cond (adjacentF j k)
    (.cond (Voltage.brokenF i j k) (dispatchPulse E i j k) (dispatchPulse E i k j))
    (triple i j k)

theorem slopeReply_ok (ha : Available E T true) (hr : Ready g h z W)
    (hw : Rich W) (hp : Reduced W p q) (hs : Spread W)
    (e : Edge W i j) (g' : Edge W i k) (h' : ¬Slope W (radii W p) i j k) :
    Executes T g h 35 (slopeReply E i j k) ((z,W),p,q) (Check W 5 U) := by
  have hu := sums_of hp hs
  apply Executes.branch (n := 34) (adjacent_ok hr p q j k) (by decide)
  · intro f
    apply Executes.branch (n := 33) (Voltage.broken_ok hr p q i j k) (by decide)
    · exact Voltage.reply_ok ha hr hw hp.toAnchors hs
    intro hn
    apply Voltage.reply_ok ha hr hw hp.toAnchors hs
    refine ⟨g',e,hw.standard.back f,?_⟩
    intro hb
    have ha' : Pulse.Id W i j k (p k) := not_not.mp (fun hh => hn ⟨e,g',f,hh⟩)
    exact h' (slope_close hw.standard e g' (by rw [ha'.fst,hu (hp.off _)]) (by rw [hb.fst,hu (hp.off _)]))
  intro hn
  have hk : j ≠ k := fun he => h' (he ▸ (show Slope W (radii W p) i j j from rfl))
  have hd : Far W j k := ⟨hk,not_not.mp hn⟩
  have ha := hw.full.lock hw.standard hd
  apply Executes.mono (n := 1) _ (by decide)
  apply three _ _ _ (by decide)
  intro _ h hi hj hk
  have hx := h.silent hw.standard
  exact h' (slope_far hw.standard hu e g' hd (hx.first_zero hj hk hi ha)
    (hx.first_zero hk hj hi ha.symm))

def slopeWitness (E : Supply d m) : TestRefs d m :=
  Frag.seek (fun a : Fin m × Fin m => tiltF a.1 a.2)
    (fun a => address (.atIdx (nbr d m) a.1) (slopeReply E a.1 a.2) E.o) (pass E.o)

theorem slopeWitness_ok (ha : Available E T true) (hr : Ready g h z W)
    (hw : Rich W) (hp : Reduced W p q) (hs : Spread W) :
    Executes T g h 37 (slopeWitness E) ((z,W),p,q) (Check W 5 (Slopes W (radii W p))) := by
  apply Executes.find (n := 36) (P := fun a => tilt W p q a.1 a.2)
    (fun a => tilt_ok hr p q a.1 a.2) (by decide) (count_two m)
  · rintro ⟨i,j⟩ ⟨e,h'⟩
    apply dispatched (n := 35) (e := .atIdx (nbr d m) i) (refs_low hr p q)
      (i := q i) rfl (by simp only [nbr,Code.atIdx,cap]; decide)
    exact slopeReply_ok ha hr hw hp hs e (hp.on i) h'
  intro h
  exact (accept _ (slopes_of hp.toAnchors (fun i j => h (i,j)))).mono (by decide)

def slopeDecision (o : Fin m) : TestRefs d m :=
  Frag.seek (fun a : Fin m × Fin m => tiltF a.1 a.2) (fun _ => stop o) (pass o)

theorem slopeDecision_ok (hr : Ready g h z W) (hw : Standard W)
    (hg : Naji.Prime (Edge W)) (hf : Full W) (hp : Reduced W p q) (hs : Spread W) :
    Executes T g h 2 (slopeDecision o) ((z,W),p,q) (Check W 6 (Slopes W (radii W p))) := by
  apply Executes.find (n := 1) (P := fun a => tilt W p q a.1 a.2)
    (fun a => tilt_ok hr p q a.1 a.2) (by decide) (count_two m)
  · rintro ⟨i,j⟩ ⟨e,h'⟩
    exact decline _ (fun h => h' ((h.silent hw).slopes hg (clear_center hw hp.toAnchors) hf
      (sums_of hp hs) e (hp.on i)))
  intro h
  exact accept _ (slopes_of hp.toAnchors (fun i j => h (i,j)))

end Scan

end Rank2.Prime
