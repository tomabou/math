import FastLDMI.Blocking.Pipe.Series.Corners

/-! Only the two contacts and their clipped aperture entries are read in addition to the support mask and the old buffer handle. -/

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

structure Budget (d : Curve.Sizes) (x : Curve.Schedule) (θ : MM.Kernels) (C : ℕ) : Prop where
  rates : Numeric.Rates x C d
  base : 0 < x.base
  permit : Permit θ d.capacity d.globalRank C
  allowance : Allowance d

def route (z : BandInput d V W D K) (r : Claim d D) (P : SetOf d) :
    Result (Drive.Input d.capacity V W K) :=
  let m := corners z.sources P r.left
  ⟨⟨z.table,z.lens,m.value.1,m.value.2,z.lens.cols r.left,z.lens.cols r.right⟩,
    fields 6+callWith 3+m.cost+fields 2+2*fetch1+produce 6⟩

def roll (θ : MM.Kernels) (h : Curve.Balanced d) (z : BandInput d V W D K) (y : Reply d D K)
    (r : Claim d D) (P : SetOf d) : Result (Local d K) :=
  let i := route z r P
  let m := flags P
  let v := Drive.Input.turn θ (standard h) d.localRank i.value y.cache m.value
  ⟨v.value,callWith 3+i.cost+callWith 1+m.cost+fields 5+callWith 6+v.cost+produce 1⟩

variable {r₀ : Claim d D}

theorem WonAt.aux (w : WonAt z₀ r₀ P₀) :
    MM.Schur.mask (flags P₀).value ∩ z₀.sources =
      {(route z₀ r₀ P₀).value.first,(route z₀ r₀ P₀).value.second} ∧
    (route z₀ r₀ P₀).value.first ≠ (route z₀ r₀ P₀).value.second := by
  rw [flags_value]
  exact corners_ok w.2.1.1 _

theorem WonAt.masked (w : WonAt z₀ r₀ P₀) :
    Best (route z₀ r₀ P₀).value.raw z₀.sources (current z₀) (MM.Schur.mask (flags P₀).value)
      (route z₀ r₀ P₀).value.start (route z₀ r₀ P₀).value.finish := by
  rw [flags_value];exact w

end Archive

end
end FastLDMI.Blocking.Tree
