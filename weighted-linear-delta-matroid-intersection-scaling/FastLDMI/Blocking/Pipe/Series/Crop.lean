import FastLDMI.Blocking.Pipe.Series.Reserve

/-! Trimming a forecast to a committed prefix costs two mask differences, an intersection and a palette update. -/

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

def truncate (y : Reply d D K) (S H : SetOf d) : Result (State d K) :=
  let p := meet y.live H
  let u := subtract y.live S
  let v := subtract p.value S
  let z := paletteUpdate u.value v.value y.color
  ⟨⟨y.cache,y.pages,v.value,z.value⟩,fields 4+callWith 2+p.cost+callWith 2+u.cost+
    callWith 2+v.cost+callWith 3+z.cost+produce 4⟩

theorem truncate_time (y : Reply d D K) (S H : SetOf d) :
    (truncate y S H).cost ≤ 120*d.capacity+130 := by
  have b := palette_time (y.live \ S) ((y.live ∩ H) \ S) y.color
  simp only [truncate,subtract_eq,meet_eq]
  scalar_charges

def cropped (z : BandInput d V W D K) (out : z.Log (current z)) (H F : SetOf d) :
    Context d K :=
  ⟨(frame z (current z)).renewAt out.colors z.raw z.sources (current z ∩ H),H,F⟩

structure Fence (c : Context d K) (z : BandInput d V W D K) (H F : SetOf d) : Prop where
  cut : Prefix z.raw z.sources z.avail H
  future : F ⊆ c.future
  order : ∀ j ∈ H, ∀ i ∈ F, j < i

end Archive

end
end FastLDMI.Blocking.Tree
