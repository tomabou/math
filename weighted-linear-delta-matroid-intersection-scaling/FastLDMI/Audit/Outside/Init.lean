import FastLDMI.Blocking.Pipe.Tier.Execute
import FastLDMI.Blocking.Pipe.Scalar.Sweep

/-!
# Retaining initialized storage and cursor updates

All headers and state inputs below are returned by charged calls. The
epoch mask uses the zero-length clause of `writeSet`, hence invokes
the actual Boolean allocation. There is no assumed empty bit array.
-/
namespace FastLDMI.Blocking.Tree.Tier.Payments
open Route Route.Pipe Route.Pipe.Memo Route.Pipe.Memo.Conveyor Route.Pipe.Memo.Conveyor.Scalar
open LDMI Micro Arms Arms.Dag Polar Finset
open MM (Result Bound tabulate)
open MM.Schur (Sq Rect Flags mask compact)
open Control Numeric Numeric.Power
open scoped Matrix symmDiff
noncomputable section

open Group Archive
variable {K : Type} [Field K] [DecidableEq K]
    {d : Curve.Sizes} {bal : Curve.Balanced d}
    {axis : Axis (Index d)} {g : Index d → Index d} {S T R : SetOf d}
    {A : Sq K d.capacity} {x : Curve.Schedule} {θ : MM.Kernels}
    {k p G time : ℕ} {δ : Latch (Index d)} {π : Epoch.Plan}

def Start (δ : Latch (Index d)) (π : Epoch.Plan) (axis : Axis (Index d)) (g : Index d → Index d)
    (θ : MM.Kernels) (x : Curve.Schedule) (k p : ℕ) (bal : Curve.Balanced d)
    (A : Sq K d.capacity) (S R : SetOf d) (G : ℕ) (T : SetOf d) (t : ℕ) :=
  let h := Physical.beginTable A
  ∃ ll b z m, Expand axis g A k R p h.value ll b z m ∧
    let a := pushAll [] ll
    let c := clearArchive d K
    let v := writeSet (N:=d.capacity) []
    let y : Chest d K := ⟨⟨a.value,b,z⟩,A,S,c.value,p⟩
    let e : Epoch.Label d := ⟨v.value,0,0,p,p⟩
    ∃ n, Epoch.Campaign δ π axis g θ x k bal ⟨y,e⟩ G T n ∧
      t = callWith 1+h.cost+callWith 7+m+fields 3+
        formNode 0+callWith 2+a.cost+callWith 1+c.cost+produce 3+produce 5+
        callWith 8+n+produce 1+fields 2+callWith 1+v.cost+produce 5+produce 2+sendArgs 2

theorem start_iff :
    Start δ π axis g θ x k p bal A S R G T time ↔
    Epoch.Execute δ π axis g θ x k p bal A S R G T time := by
  constructor
  · rintro ⟨_,_,_,_,a,_,h,rfl⟩
    exact .invoke a h
  rintro ⟨a,h⟩
  exact ⟨_,_,_,_,a,_,h,rfl⟩

open Activation

def update {I : Type} [LinearOrder I] [Fintype I] {n : ℕ}
    (A : Readout n I K) (F U : Finset (Fin n)) (m : ℕ)
    (i : Fin n) (s : Sweep n) : Result (Sweep n) :=
  let a := bid A F U i m (s.pos i) (s.cash i) s.pick
  let z := deposit s.cash a.value
  ⟨⟨Function.update s.pos i a.value.pos,z.value,
     Function.update s.links i a.value.dest,Function.update s.out i a.value.out,
     Function.update s.spent i a.value.spent,a.value.pick⟩,
    fields 6+2*fetch1+callWith 8+a.cost+fields 5+callWith 2+z.cost+4*store1+produce 6⟩

theorem update_exact {I : Type} [LinearOrder I] [Fintype I] {n : ℕ}
    (A : Readout n I K) (F U : Finset (Fin n)) (m : ℕ)
    (i : Fin n) (s : Sweep n) : update A F U m i s = Activation.down A F U m i s := rfl

end
end FastLDMI.Blocking.Tree.Tier.Payments
