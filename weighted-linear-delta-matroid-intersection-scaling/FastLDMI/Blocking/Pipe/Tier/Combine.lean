import FastLDMI.Blocking.Pipe.Tier.Relabel

/-! The column and pointer queries see a diagonal table supplied by the update procedure. -/

namespace FastLDMI.Blocking.Tree.Tier
open Route Route.Pipe Route.Pipe.Memo Route.Pipe.Memo.Conveyor Route.Pipe.Memo.Conveyor.Scalar
open Finset LDMI Micro Arms.Dag
open MM (Result Bound tabulate)
open Control Numeric Numeric.Power
noncomputable section

variable {V W D K : Type} [Field K] [DecidableEq K]
    {N m n k b c h j i r q z ℓ C G L M : ℕ} {x : Curve.Schedule} {d : Curve.Sizes}
    {θ : MM.Kernels} {u v : Fin N} {S P T R U H : Finset (Fin N)} {φ ψ : Fin N → Fin N}

open Mosaic
open Archive
namespace Combine

variable {m₀ : State d K} {c₀ : Context d K} {z₀ : BandInput d V W D K}
  {bal : Curve.Balanced d} {R₀ : SetOf d}

open BandInput
variable {y₀ : Result (Reply d D K)} {out₀ : z₀.Log (current z₀)}
    {L₀ H₀ P₀ F₀ U₀ : SetOf d}

variable {r₀ : Claim d D} {E₀ : Table d.capacity K}

variable {j₀ : Shift d V W K} {ℓ₀ : Local d K}

def install (j : Shift d V W K) (z : BandInput d V W D K)
    (y : Reply d D K) (P : SetOf d) (m : Local d K) :
    Result (BandInput d V W D K) :=
  let b := subtract z.sources P
  let c := subtract y.live z.sources
  ⟨⟨j.table,j.lens,[],[],j.unused,b.value,c.value,y.color,m,y.pages⟩,
    fields 8+fields 3+callWith 2+b.cost+callWith 2+c.cost+2*formNode 0+produce 10⟩

def advance (j : Shift d V W K) (x : Curve.Schedule) (h : Curve.Balanced d)
    (z : BandInput d V W D K) (y : Reply d D K) (P : SetOf d) (m : Local d K) :
    Result (State d K) :=
  let q := install j z y P m
  let a := q.value.enter x h
  ⟨⟨m,a.value.pages,a.value.ordinary,a.value.color⟩,
    callWith 5+q.cost+callWith 3+a.cost+fields 4+produce 4⟩

theorem install_eq (j : Shift d V W K)
    (t : z₀.Certified x bal C (current z₀) y₀ out₀) (P : SetOf d) (m : Local d K) :
    (install j z₀ y₀.value P m).value = j.next z₀ y₀.value out₀ P m := by
  simp only [install,subtract_eq,t.colors,t.reached,Shift.next]

structure Invoice (x : Curve.Schedule) (C : ℕ) (m m' : State d K) (cost columns orders : ℕ) : Prop where
  charged : ∃ check work,
    cost ≤ check + work ∧
    check*meterScale d + Screen.total (checkCost x C) d.successes m'.pages ≤
      refreshBudget d (checkCost x C) 4 columns +
        Screen.total (checkCost x C) d.successes m.pages ∧
    work*d.bulk ≤ 50000000000000*Fuel.tariff d x C*(orders+d.trail)


end Combine

end
end FastLDMI.Blocking.Tree.Tier
