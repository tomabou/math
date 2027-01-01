import FastLDMI.Blocking.Pipe.Tier.Serving

/-!
# Reuse the schedule and the dimension registers

The nine integer widths use four multiples, a comparison and the
differences of earlier exponents. The called power loops are exactly
`Bank.repeated`. The transport depth reads the base returned by the
charged configuration call. There is no second search for that base.
-/
namespace FastLDMI.Blocking.Tree.Tier.Payments
open Route Route.Pipe Route.Pipe.Memo Route.Pipe.Memo.Conveyor Route.Pipe.Memo.Conveyor.Scalar
open LDMI Micro Arms Arms.Dag Polar Finset
open MM (Result Bound tabulate)
open MM.Schur (Sq Rect Flags mask compact)
open Control Numeric Numeric.Power
open scoped Matrix symmDiff
noncomputable section

open Sum Global.Finder Boarding
open Board Tips
variable {K T I : Type} [Field K] [DecidableEq K] [Fintype T] [Fintype I]
  [DecidableEq T] [DecidableEq I]

def powers (x : Curve.Schedule) : Result Curve.Sizes :=
  let r := x.point.granularity
  let i := x.point.level
  let h := x.base
  let a := 12*r
  let b := 6*r
  let c := 4*i
  let d := 2*i
  let e := min d (3*r-i)
  let f := a-e
  let g := a-c
  let j := g-e
  let k := j-e
  let a₁ := MM.Bank.repeated h a
  let b₁ := MM.Bank.repeated h b
  let c₁ := MM.Bank.repeated h c
  let d₁ := MM.Bank.repeated h d
  let e₁ := MM.Bank.repeated h e
  let f₁ := MM.Bank.repeated h f
  let g₁ := MM.Bank.repeated h g
  let j₁ := MM.Bank.repeated h j
  let k₁ := MM.Bank.repeated h k
  ⟨⟨a₁.value,b₁.value,c₁.value,d₁.value,e₁.value,f₁.value,g₁.value,j₁.value,k₁.value⟩,
    3+4*(2+1+1)+(1+1+1+1+1)+4*(2+1+1)+9*(2+1)+a₁.cost+b₁.cost+
      c₁.cost+d₁.cost+e₁.cost+f₁.cost+g₁.cost+j₁.cost+k₁.cost+9+1⟩

theorem powers_exact (x : Curve.Schedule) : powers x = Curve.dimensions x := rfl

open Epoch

def build (z : Format.Kit) (E : MM.Seed) (n G : ℕ) :
    Result (Curve.Schedule × Curve.Sizes × ℕ × Plan) :=
  let p := 64*n - 1
  let v := 64*G
  let x := Format.configure z p v
  let d := powers x.value
  let l := 12*z.depth*x.value.base+2
  let w := Schedule.plan E x.value d.value G
  let clock := 2*fetch1+2*arith1+callWith 3+x.cost+fields 3+
    callWith 1+d.cost+3*arith1+callWith 8+produce 2
  ⟨(x.value,d.value,l,w.value),fields 5+fields 3+5*arith1+clock+callWith 4+w.cost+callWith 12+produce 2⟩

theorem build_exact (z : Format.Kit) (E : MM.Seed) (n G : ℕ) :
    let x := Schedule.slots z n G
    let d := Schedule.size z n G
    build z E n G = ⟨(x,d,Schedule.height z n,(Schedule.plan E x d G).value),Schedule.prep z E n G⟩ :=
  rfl

def epoch (z : Format.Kit) (E : MM.Seed) (tt : Axis T) (ll : Axis (Axes T I))
    (n : ℕ) (s : Slots (Axes T I)) (H : Finset (Axes T I)) :
    Arms.Query.Ordinary T (Axes T I) K :=
  fun input out time =>
    let G := input.2.2
    let a := build z E n G
    let x := a.value.1
    let d := a.value.2.1
    let h := a.value.2.2.1
    let π := a.value.2.2.2
    let b : Curve.Balanced d := Format.balanced z (Schedule.pad n) (64*G)
    ∃ t, Mounted.Transport tt ll s H z.kernels π x h b
      input.1 input.2.1 G out t ∧ time = a.cost+t

theorem epoch_exact (z : Format.Kit) (E : MM.Seed) (tt : Axis T) (ll : Axis (Axes T I))
    (n : ℕ) (s : Slots (Axes T I)) (H : Finset (Axes T I)) :
    epoch z E (K:=K) tt ll n s H = Mounted.task z E tt ll n s H := rfl

end
end FastLDMI.Blocking.Tree.Tier.Payments
