import Rank2.Prime.Marked
import Rank2.Forest.FiniteBits

/-! Recover the necessary two-value labels before using only Boolean products in the decision branch. -/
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


def Norm (W : Cells m K) (p q : Fin m → Fin m) (o : Fin m) :=
  Magnitude W (radii W p) (coefficient W (radii W p) o (q o))

def evenRecognize (E : Supply d m) : TestTree d m :=
  chain (Voltage.testOnly E) (viaRefs (full_bits E))

theorem evenRecognize_ok (hh : Naji.Homogeneous) (hc : Naji.Circle)
    (ha : Available E T false) (hr : Ready g h z W) (ht : (2:K) = 0)
    (ho : Order W o σ τ μ) (hw : Standard W) (hg : Naji.Prime (Edge W))
    (hp : Reduced W p q) (hf : Full W) (hs : Straight W) (hm : Norm W p q E.o) :
    Executes T g h 10004 (evenRecognize E) (((z,W),p,q),σ,τ) (Check W 6 (Shadow W)) := by
  apply then_check (L := 10000) (Voltage.testOnly_ok hr ht ho hw hg hp.toAnchors hf hm hs)
  rintro ⟨f,he⟩
  have hy := Two.solve hh hc hg ht hw hm hs he
  have hb (h : Mute W (Support.all m)) : Binary W (radii W p) :=
    (hy (fun _ _ _ hn _ _ => (h.silent hw).first_zero rfl rfl rfl (hf.lock hw hn))).2 hp
  apply useRefs hr
  exact (full_bits_ok ha hr hw hg hs hp hf hm hb).imp (fun _ h => h.imp (fun h => (hy h.2).1))

def oddRecognize (E : Supply d m) : TestRefs d m :=
  chain (spreadDecision E.o) (chain (slopeDecision E.o) (full_bits E))

theorem oddRecognize_ok (hh : Naji.Homogeneous) (hc : Naji.Circle)
    (ha : Available E T false) (hr : Ready g h z W) (ht : (2:K) ≠ 0)
    (hw : Standard W) (hg : Naji.Prime (Edge W))
    (hp : Reduced W p q) (hf : Full W) (hs : Straight W) (hm : Norm W p q E.o) :
    Executes T g h 10006 (oddRecognize E) ((z,W),p,q) (Check W 6 (Shadow W)) := by
  apply then_check (L := 10003) (spreadDecision_ok hr hw hg hf (p:=p) (fun i _ _ => hp.off i))
  intro hd
  apply then_check (L := 10000) (slopeDecision_ok hr hw hg hf hp hd)
  intro hl
  have hu := sums_of hp hd
  have hb := binary_odd hw ht hp hm hu hl
  exact (full_bits_ok ha hr hw hg hs hp hf hm (fun _ => hb)).imp
    (fun _ h => h.imp (fun h => shadow_odd hh hc hg hw ht hm hs.ext h.1 hu hl))

def fullRecognize (E : Supply d m) : TestTree d m :=
  chain (viaRefs (full_norm E)) (.cond even (evenRecognize E) (viaRefs (oddRecognize E)))

theorem fullRecognize_ok (hh : Naji.Homogeneous) (hc : Naji.Circle)
    (ha : Available E T false) (hr : Ready g h z W)
    (ho : Order W o σ τ μ) (hw : Standard W) (hg : Naji.Prime (Edge W))
    (hp : Reduced W p q) (hf : Full W) (hs : Straight W) :
    Executes T g h 10108 (fullRecognize E) (((z,W),p,q),σ,τ) (Check W 6 (Shadow W)) := by
  apply then_check (L := 10007) (useRefs hr (full_norm_ok hh ha hr hw hg hs hp hf))
  intro hm
  apply Executes.branch (n := 10006) (even_ok (low_tree hr p q σ τ)) (by decide)
  · intro ht
    exact (evenRecognize_ok hh hc ha hr ht ho hw hg hp hf hs hm).mono (by decide)
  intro ht
  exact useRefs hr (oddRecognize_ok hh hc ha hr ht hw hg hp hf hs hm)

end Scan

end Rank2.Prime
