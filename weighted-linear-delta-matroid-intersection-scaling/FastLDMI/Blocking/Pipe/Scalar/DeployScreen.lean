import FastLDMI.Blocking.Pipe.Scalar.MeterScale

/-! Deploy the prefix routine on the same physical apertures and buffers used to obtain the requested columns. The seed comes from the finite verified grid. -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
open Finset LDMI Micro Arms.Dag Spool
open MM (Result Bound tabulate Mat)
open Control
noncomputable section

namespace Numeric
variable {I X Y V W D K : Type} [Field K] [DecidableEq K] 
    {a b c i j k n t m r ε δ G C : ℕ}
    {g : Curve.Shape} {x : Curve.Schedule} {s : MM.Seed} {d : Curve.Sizes}

open Activation Pointer
namespace Mosaic
variable {N ℓ steps group width height : ℕ}
  {i' j' : Fin N} {row col : Fin n} {lane : Fin ℓ}
  {P R S T H Z : Finset (Fin N)}
  {M : Table N K} {p q χ : CursorMap n}

variable {l : Layout n ℓ N} {D : Finset (Fin ℓ)}

def standard (h : Curve.Balanced d) : Layout d.side d.levels d.capacity :=
  ⟨side_pos h,h.slabs⟩

def screen (x : Curve.Schedule) (h : Curve.Balanced d) (u : Buffer V W K)
    (a : Aperture d.capacity V W) (z : LocalData (Fin d.capacity) K) :
    Screen d.side d.levels d.capacity V W K :=
  ⟨standard h,survey x d u a (fun _ => false),z,d.successes⟩

def deploy (x : Curve.Schedule) (h : Curve.Balanced d) (u : Buffer V W K)
    (a : Aperture d.capacity V W) (z : LocalData (Fin d.capacity) K) :
    Result (Screen d.side d.levels d.capacity V W K) :=
  let v := alloc d.capacity false
  ⟨⟨standard h,survey x d u a v.value,z,d.successes⟩,
    fields 9+fields 5+callWith 2+v.cost+produce 7+produce 4⟩

theorem deploy_eq (x : Curve.Schedule) (h : Curve.Balanced d) (u : Buffer V W K)
    (a : Aperture d.capacity V W) (z : LocalData (Fin d.capacity) K) :
    deploy x h u a z = ⟨screen x h u a z,46+d.capacity*4⟩ := by
  simp only [deploy,alloc_eq,screen,Result.mk.injEq,true_and]
  scalar_charges

theorem screen_price {u : Buffer V W K} {a : Aperture d.capacity V W}
    {z : LocalData (Fin d.capacity) K} (h : Rates x C d) (y : 0 < x.base)
    (p : u.pending.length ≤ d.globalRank) (q : ∀ i, (z.terms i).length ≤ d.localRank) :
    (screen x h.shape u a z).Price (checkCost x C) d.globalRank d.localRank :=
  ⟨priced h u a _ p,h.shape.successesPos,h.shape.lines.ge,price_scale h y,
    (side_eq d h.shape).le,q⟩

end Mosaic

end Numeric

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
