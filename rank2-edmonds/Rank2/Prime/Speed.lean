import Rank2.Prime.Comparison
import Rank2.Forest.PrimeOuter
import Rank2.Internal.NajiHomogeneous
import Rank2.Internal.NajiCircle

/-! Prime graph case: deterministic decision in exponent 9/4, five-site localization in exponent 5/2. -/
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


def active (need : Bool) (E : Supply d m) : TestTree d m :=
  chain (viaRefs (viaInput (shape E)))
    (chain (viaRefs (viaInput (straight E)))
      (chain (comparison need E) (finalScan need E)))

theorem active_ok (hh : Naji.Homogeneous) (hc : Naji.Circle)
    (ha : Available E T need) (hr : Ready g h z W)
    (hw : Standard W) (hg : Naji.Prime (Edge W)) (hp : Reduced W p q)
    (ho : Order W E.o σ τ μ) (hb : ¬Balanced W) :
    Executes T g h 10507 (active need E) (((z,W),p,q),σ,τ) (Check W (slots need) (Sound W)) := by
  apply then_check (L := 10493) (useRefs hr (useInput hr ((shape_ok ha hr hw).imp
    (U := Check W (slots need) (Pattern W ∧ Lines W)) (fun _ h => h.more (three_slots need)))))
  intro h'
  have hk := (h'.1.kind hh hw hg (clear_center hw hp.toAnchors)).resolve_left hb
  apply then_check (L := 10479) (useRefs hr (useInput hr ((straight_ok ha hr hw hk).imp
    (U := Check W (slots need) (Straight W)) (fun _ h => h.more (three_slots need)))))
  intro hs
  apply then_check (L := 369) (comparison_ok hh hc ha hr ho hw hg hp hk hs hb)
  intro hy
  exact finalScan_ok ha hr ⟨hw,hg,hb,hk,hy⟩ hp.toAnchors ho.toPlanted σ

end Scan

theorem active_case (hh : Naji.Homogeneous) (hc : Naji.Circle) (need : Bool) :
    ActiveCase need 10507 := by
  intro d m E
  refine ⟨Scan.active need E,?_⟩
  intro K _ _ g h z W p q σ τ μ T ha hr hw hg hp ho hb
  exact Scan.active_ok hh hc ha hr hw hg hp ho hb

theorem speed {ε : ℝ} (hh : Naji.Homogeneous) (hc : Naji.Circle) (hε : 0 < ε) :
    Cut.PrimeSpeed need (Star.exponent need ε) :=
  via_active hε (active_case hh hc need)

theorem speed_all {ε : ℝ} (hε : 0 < ε) (need : Bool) :
    Cut.PrimeSpeed need (Star.exponent need ε) :=
  speed Naji.homogeneous Naji.circle hε

end Rank2.Prime
