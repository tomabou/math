import FastLDMI.Blocking.Pipe.Series.ColdRoll

/-! The post-success table can have a different aperture. Reclassification uses its actual physical buffer and the previous archive's pages. -/

namespace FastLDMI.Blocking.Tree
open Route Route.Pipe Route.Pipe.Memo Route.Pipe.Memo.Conveyor Route.Pipe.Memo.Conveyor.Scalar
open Finset LDMI Micro Arms.Dag
open MM (Result Bound tabulate)
open Control Numeric Numeric.Power
noncomputable section

variable {V W D K : Type} [Field K] [DecidableEq K]
    {N m n k b c t h j i r q z ℓ C G L M a : ℕ} {x : Curve.Schedule} {d : Curve.Sizes}
    {θ : MM.Kernels} {u v : Fin N} {S P T R U H : Finset (Fin N)} {φ ψ : Fin N → Fin N}

open Mosaic
namespace Archive

variable {m₀ : State d K} {c₀ : Context d K} {z₀ : BandInput d V W D K}
  {bal : Curve.Balanced d} {R₀ : SetOf d}

open BandInput
variable {y₀ : Result (Reply d D K)} {out₀ : z₀.Log (current z₀)}
    {L₀ H₀ P₀ F₀ U₀ : SetOf d}

structure Shift (d : Curve.Sizes) (V W K : Type) where
  table : Buffer V W K
  lens : Aperture d.capacity V W
  unused : SetOf d

namespace Shift
def raw (j : Shift d V W K) := matrix j.table j.lens

def MayFollow (j : Shift d V W K) (z : BandInput d V W D K) (r : Claim d D)
    (P H : SetOf d) :=
  j.table.pending.length ≤ d.globalRank ∧
  ∀ E, Route.Dual z.raw z.sources P (z.raw r.left) (z.raw r.right) E →
    Active.After z.raw j.raw E z.sources H P j.unused

def Slow (z : BandInput d V W D K) (r : Claim d D) (P F : SetOf d) :=
  ∀ i ∈ F, Tree.Cold.Late P (z.raw r.left) (z.raw r.right) i

def prior (j : Shift d V W K) (θ : MM.Kernels) (h : Curve.Balanced d)
    (z : BandInput d V W D K) (y : Reply d D K) (r : Claim d D) (P : SetOf d) :
    Result (BandInput d V W D K) :=
  let a := roll θ h z y r P
  let b := subtract z.sources P
  let c := subtract y.live z.sources
  ⟨⟨j.table,j.lens,[],[],j.unused,b.value,c.value,y.color,a.value,y.pages⟩,
    fields 8+fields 3+callWith 6+a.cost+callWith 2+b.cost+callWith 2+c.cost+
    2*formNode 0+produce 10⟩

def continueWith (j : Shift d V W K) (θ : MM.Kernels) (x : Curve.Schedule) (h : Curve.Balanced d)
    (z : BandInput d V W D K) (y : Reply d D K) (r : Claim d D) (P : SetOf d) :
    Result (State d K) :=
  let q := j.prior θ h z y r P
  let a := q.value.enter x h
  ⟨⟨a.value.cache,a.value.pages,a.value.ordinary,a.value.color⟩,
    callWith 7+q.cost+callWith 3+a.cost+fields 4+produce 4⟩

def freshFrame (j : Shift d V W K) (z : BandInput d V W D K)
    (out : z.Log (current z)) (P R : SetOf d) : Memo.Frame (Index d) K :=
  (frame z (current z)).renewAt out.colors j.raw (z.sources \ P) R

def later (j : Shift d V W K) (z : BandInput d V W D K)
    (out : z.Log (current z)) (P R F : SetOf d) : Context d K :=
  ⟨j.freshFrame z out P R,j.unused,F⟩

end Shift

end Archive

end
end FastLDMI.Blocking.Tree
