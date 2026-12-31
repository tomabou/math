import Rank2.Prime.Recognize

/-! The common unbalanced solver constructs a silent comparison, or returns a refutation. -/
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


def refGap (i : Fin m) : Code (Rooted d m) Flag :=
  .isZero (getGap (rowT d m) (.addr i) (.atIdx (nonT d m) i))

theorem refGap_ok (hr : Ready g h z W) (p q σ τ : Fin m → Fin m) (i : Fin m) :
    Tests g (refGap i) (((z,W),p,q),σ,τ) (gap W i (p i) = 0) 1024 (roof 1024 h) := by
  apply Atomic.test (low_tree hr p q σ τ)
  · simp only [refGap,getGap,getR,getP,rowT,row,nonT,non,box,Code.get,Code.atIdx,
      Code.sub,cap]; decide
  rw [refGap,val_isZero,decide_eq_true_eq]; rfl

def runHalf (need : Bool) (E : Supply d m) : TestTree d m :=
  viaRefs (if need then halfWitness E else half_bits E)

theorem runHalf_ok (ha : Available E T need) (hr : Ready g h z W)
    (hw : Standard W) (hg : Naji.Prime (Edge W)) (hp : Reduced W p q)
    (hs : Straight W) (hh : Half W) (hb : ¬Balanced W) :
    Executes T g h 10108 (runHalf need E) (((z,W),p,q),σ,τ) (Check W (slots need) (Shadow W)) := by
  apply useRefs hr
  cases need
  · exact (half_bits_ok ha hr hw hg hs hp hh hb).mono (by decide)
  exact (halfWitness_ok ha hr hw hg hs hp.toAnchors hh).mono (by decide)

def runFull (need : Bool) (E : Supply d m) : TestTree d m :=
  if need then fullWitness E else fullRecognize E

theorem runFull_ok (hh : Naji.Homogeneous) (hc : Naji.Circle)
    (ha : Available E T need) (hr : Ready g h z W)
    (ho : Order W o σ τ μ) (hw : Standard W) (hg : Naji.Prime (Edge W))
    (hp : Reduced W p q) (hf : Full W) (hs : Straight W) :
    Executes T g h 10108 (runFull need E) (((z,W),p,q),σ,τ) (Check W (slots need) (Shadow W)) := by
  cases need
  · exact fullRecognize_ok hh hc ha hr ho hw hg hp hf hs
  exact (fullWitness_ok hh hc ha hr ho hw hg hp hf).mono (by decide)

def comparison (need : Bool) (E : Supply d m) : TestTree d m :=
  Frag.seek refGap (fun _ => runHalf need E) (runFull need E)

theorem comparison_ok (hh : Naji.Homogeneous) (hc : Naji.Circle)
    (ha : Available E T need) (hr : Ready g h z W)
    (ho : Order W o σ τ μ) (hw : Standard W) (hg : Naji.Prime (Edge W))
    (hp : Reduced W p q) (hk : Full W ∨ Half W) (hs : Straight W) (hb : ¬Balanced W) :
    Executes T g h 10109 (comparison need E) (((z,W),p,q),σ,τ) (Check W (slots need) (Shadow W)) := by
  apply Executes.find (n:=10108) (refGap_ok hr p q σ τ) (by decide) (count_one m)
  · intro i hi
    have he := hk.resolve_left (fun hf => hf (hp.off i) hi)
    exact runHalf_ok ha hr hw hg hp hs he hb
  intro h
  apply runFull_ok hh hc ha hr ho hw hg hp _ hs
  rcases hk with hf|hf
  · exact hf
  exact fun i _ hn => hf.on hn ⟨_,h i⟩

end Scan

end Rank2.Prime
