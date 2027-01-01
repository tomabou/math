import FastLDMI.Blocking.Pipe.Tree.UnloadBoard

/-! Padded execution with input and output allocation on arbitrary axes. -/

namespace FastLDMI.Blocking.Tree
open Route Route.Pipe Route.Pipe.Memo Route.Pipe.Memo.Conveyor Route.Pipe.Memo.Conveyor.Scalar
open LDMI Micro Arms Arms.Dag Polar Finset
open MM (Result Bound tabulate)
open MM.Schur (Sq Rect Flags mask compact)
open Control Numeric Numeric.Power
open scoped Matrix symmDiff
noncomputable section

open Sum
namespace Boarding
variable {K T I : Type} [Field K] [DecidableEq K] [DecidableEq T] [DecidableEq I]
  [Fintype T] [Fintype I] {N k C G L p q m n r t i j w a b : ℕ}
  {A : Mat (Axes T I) K} {live S P : Finset T} {U V : Finset I}
  {F H R : Finset (Fin N)} {u v : Fin N} {tt : Axis T} {ll : Axis I}
  {θ : MM.Kernels} {d : Curve.Sizes} {x : Curve.Schedule}

open Board

abbrev actual (d : Curve.Sizes) := (numericOrder d.capacity).axis

def transportTime (tt : Axis T) (ll : Axis I) (h : 2*ll.len+tt.len ≤ d.capacity)
    (o : Board T I d.capacity) (A : Mat (Axes T I) K)
    (live : Finset T) (F : SetOf d) (t : ℕ) :=
  callWith 2+(Activation.lane d.capacity true).cost+produce 2+
    callWith 2+(makeBoard tt ll h).cost+callWith 3+(o.load A live).cost+
    fields 4+fields 4+3*arith1+test1+callWith 10+t+callWith 4+
    (o.unload tt ll F).cost+produce 2

inductive Transport (tt : Axis T) (ll : Axis I) (θ : MM.Kernels) (x : Curve.Schedule)
    (k : ℕ) (bal : Curve.Balanced d) (A : Mat (Axes T I) K) (live : Finset T) (G : ℕ) :
    Finset T × Finset I → ℕ → Prop
  | run {h o e F t} :
    (makeBoard tt ll h).value = o →
    (o.load A live).value = e →
    Execute (actual d) e.g θ x k o.num bal e.A e.S e.R (min G (o.num+1)) F t →
    Transport tt ll θ x k bal A live G (o.unload tt ll F).value
      (transportTime tt ll h o A live F t)

theorem Transport.unique {z v : Finset T × Finset I} {bal : Curve.Balanced d}
    (a : Transport tt ll θ x k bal A live G z t) (w : Transport tt ll θ x k bal A live G v m) :
    z=v ∧ t=m := by
  cases a with
  | run h b u =>
    cases w with
    | run e c y =>
      obtain rfl := h.symm.trans e
      obtain rfl := b.symm.trans c
      obtain ⟨rfl,rfl⟩ := u.unique y
      exact ⟨rfl,rfl⟩

end Boarding

end
end FastLDMI.Blocking.Tree
