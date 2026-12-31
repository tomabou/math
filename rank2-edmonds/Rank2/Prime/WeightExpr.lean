import Rank2.Prime.Atomic
import Rank2.Prime.WeightControl

/-! Charged expressions for individual pair labels. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Prime
open Rank2.Internal Transfer Pencil
open scoped PowerSeries

open Rank2.Internal.Cut (AddrV SelectV Track Mask)
open Rank2.Internal.Star (TableW)
open Frag
variable {K : Type} [Field K] [DecidableEq K] {g : Gauge K} {m d h w : ℕ}
    {A B : Wire} {x : A K} {W : Cells m K}
namespace Weight
open Atomic
variable {i j k v : Fin m} {p : Fin m → Fin m} {z : Fin d → K}

namespace Expr
variable (Y : Code A (TableW m)) (r : Rule) (v i j k : SelectV A m)
    (p : Code A (Track m))

def diffF (x y : Code A Scalar) :=
  match r with
  | .full => x.divide y
  | _ => x.sub y

def zeroF : Code A Scalar :=
  match r with
  | .full => .lit true
  | _ => .lit false

def stepF : Code A Scalar :=
  match r with
  | .full => .sub (.lit false) (.lit true)
  | _ => .lit true

def rawF : Code A Scalar :=
  match r with
  | .full => .cond (ne i j) (.cond (edge Y i j) (getH Y i j) (getGap Y i j)) (.lit true)
  | _ => Code.cond (edge Y i j) (getP Y i j) (getP Y j i)

def baseX := Code.cond (ne i v) (rawF Y r i v) (zeroF r)

def normX := diffF r (diffF r (rawF Y r i j) (baseX Y r v i))
    (.cond (edge Y i j) (baseX Y r v j) (zeroF r))

def slopeF := (getH Y i k).divide (getH Y i v)

def offsetF := ((getP Y k i).sub (getP Y v i)).divide (getH Y i v)

def alphaF := (getGap Y i j).divide (getH Y i v)

def alphaQ :=
  (Code.sub (.lit false) (slopeF Y v (p.read k) k)).mul
    ((getGap Y j v).divide (getH Y j k))

def betaF := ((getR Y i j).sub (getP Y v i)).divide (getH Y i v)

def betaQ :=
  (offsetF Y v (p.read k) k).sub ((slopeF Y v (p.read k) k).mul
    (((getP Y k j).sub (getP Y v j)).divide (getH Y j k)))

@[simp] theorem diff_val (a b : Code A Scalar) :
    val (diffF r a b) x = diff r (val a x) (val b x) := by
  cases r <;> simp [diffF,diff]

@[simp] theorem zero_val : val (zeroF r) x = zero r K := by cases r <;> rfl

@[simp] theorem step_val : val (stepF r) x = step r K := by
  cases r <;> simp [stepF,step]

@[simp] theorem raw_val :
    val (rawF Y r i j) x = raw r (val Y x) (val i x) (val j x) := by
  have hh := edge_iff Y i j x
  by_cases e : Edge (val Y x) (val i x) (val j x)
  · have he := hh.mpr e
    cases r <;> simp [rawF,raw,F2,ite_not,e,he]
  have he := hh.not.mpr e
  cases r <;> simp [rawF,raw,F2,ite_not,e,he]

@[simp] theorem base_val :
    val (baseX Y r v i) x = baseF r (val Y x) (val v x) (val i x) := by
  simp [baseX,baseF,ite_not]

@[simp] theorem norm_val :
    val (normX Y r v i j) x = normF r (val Y x) (val v x) (val i x) (val j x) := by
  have hh := edge_iff Y i j x
  by_cases e : Edge (val Y x) (val i x) (val j x)
  · simp [normX,normF,e,hh.mpr e]
  simp [normX,normF,e,hh.not.mpr e]

@[simp] theorem slope_val :
    val (slopeF Y v i k) x = slope (val Y x) (val v x) (val i x) (val k x) := by
  simp [slopeF,slope]

@[simp] theorem offset_val :
    val (offsetF Y v i k) x = offset (val Y x) (val v x) (val i x) (val k x) := by
  simp [offsetF,offset]

@[simp] theorem alpha_val :
    val (alphaF Y v i j) x = Panel.alpha (val Y x) (val v x) (val i x) (val j x) := by
  simp [alphaF,Panel.alpha]

@[simp] theorem alpha_val' :
    val (alphaQ Y v j k p) x =
      Panel.alpha' (val Y x) (val v x) (val p x) (val j x) (val k x) := by
  simp [alphaQ,Panel.alpha']

@[simp] theorem beta_val :
    val (betaF Y v i j) x = Panel.beta (val Y x) (val v x) (val i x) (val j x) := by
  simp [betaF,Panel.beta]

@[simp] theorem beta_val' :
    val (betaQ Y v j k p) x =
      Panel.beta' (val Y x) (val v x) (val p x) (val j x) (val k x) := by
  simp [betaQ,Panel.beta']

end Expr

end Weight

end Rank2.Prime
