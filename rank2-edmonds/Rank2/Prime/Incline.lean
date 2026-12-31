import Rank2.Prime.VoltSolve
import Rank2.Prime.FullBinary

/-! Only one reference neighbor per row is needed to certify all slopes. -/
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


omit [DecidableEq K] in
theorem clear_center (hw : Standard W) (hp : Anchors W p q) : Cut.NoCenter W :=
  fun i h => h (p i) (hp.off i).1.symm (hw.noEdge (hp.off i).2)

omit [DecidableEq K] in
theorem sums_of (hp : Reduced W p q) (hs : Spread W) : Sums W (radii W p) :=
  hp.sums (fun _ => rfl) hs

def tilt (W : Cells m K) (p q : Fin m → Fin m) (i j : Fin m) :=
  Edge W i j ∧ ¬Slope W (radii W p) i j (q i)

omit [DecidableEq K] in
theorem slopes_of (hp : Anchors W p q) (h : ∀ i j, ¬tilt W p q i j) :
    Slopes W (radii W p) := by
  intro i j k e f
  have he (j : Fin m) (e : Edge W i j) : Slope W (radii W p) i j (q i) :=
    not_not.mp (fun hh => h i j ⟨e,hh⟩)
  have h₁ := he j e
  have h₂ := he k f
  apply mul_right_cancel₀ (hp.on i)
  unfold Slope at h₁ h₂
  linear_combination H W i k * h₁ - H W i j * h₂

def tiltF (i j : Fin m) : Code (Source d m) Flag :=
  let Y := row d m
  let p := non d m
  let k := Code.atIdx (nbr d m) i
  let δ (j : SelectV (Source d m) m) :=
    let v := getP Y (.addr i) j
    Code.sub (.add v v) (radiusF Y p j)
  both (adjacentF i j)
    (different (.mul (δ (.addr j)) (getH Y (.addr i) k))
      (.mul (δ k) (getH Y (.addr i) (.addr j))))

theorem tilt_ok (hr : Ready g h z W) (p q : Fin m → Fin m) (i j : Fin m) :
    Tests g (tiltF i j) ((z,W),p,q) (tilt W p q i j) 4096 (roof 4096 h) := by
  apply Atomic.test (refs_low hr p q)
  · simp only [tiltF,row,non,nbr,adjacentF,both,different,opposite,Atomic.edge,radiusF,
      getGap,getH,getP,getR,box,Code.get,Code.atIdx,Code.add,Code.mul,Code.sub,cap];decide
  unfold tiltF adjacentF
  rw [val_both,edge_iff,different_iff,val_mul,val_mul,val_sub,val_sub,val_add,val_add,
    radiusF,radiusF,getGap_eq,getGap_eq,getP_eq,getP_eq,getH_eq,getH_eq,tilt,Slope,
    two_mul,two_mul]
  rfl

end Scan

end Rank2.Prime
