import FastLDMI.Blocking.Pipe.Wide.Kits

namespace FastLDMI.Blocking.Tree.Tier.Wide
open Route Route.Pipe Route.Pipe.Memo Route.Pipe.Memo.Conveyor Route.Pipe.Memo.Conveyor.Scalar
open Finset LDMI Micro Arms.Dag
open MM (Result Bound tabulate)
open MM.Schur (Sq Rect Flags)
open Control Numeric Numeric.Power
open scoped Matrix symmDiff
noncomputable section
set_option synthInstance.maxSize 1800
variable {V W D K : Type} [Field K] [DecidableEq K]
  {N m n k b c t h j i r q ℓ C G L M a p f : ℕ} {d : Curve.Sizes}
  {θ : MM.Kernels} {z : Slots} {bal : Curve.Balanced d}
open BandInput Mosaic
variable {u : BandInput d V W D K} {live : SetOf d} {ω : BandInput.Swift.Reader}
variable {x : Tools} {out : u.Log live} {m₀ : Archive.State d K} {c₀ : Archive.Context d K}

def screen (x : Tools) (bal : Curve.Balanced d) (u : BandInput d V W D K)
    (Y : LocalData (Index d) K) : Screen d.side d.levels d.capacity V W K :=
  ⟨standard bal,⟨x.pointers,x.base,d.group,d.trail,u.table,u.lens,fun _ => false⟩,
    Y,d.successes⟩

def deploy (x : Tools) (bal : Curve.Balanced d) (u : BandInput d V W D K)
    (Y : LocalData (Index d) K) : Result (Screen d.side d.levels d.capacity V W K) :=
  let v := Activation.alloc d.capacity false
  ⟨⟨standard bal,⟨x.pointers,x.base,d.group,d.trail,u.table,u.lens,v.value⟩,Y,d.successes⟩,
    fields 9+fields 5+fields 3+callWith 2+v.cost+produce 7+produce 4⟩

def activate (x : Tools) (bal : Curve.Balanced d) (u : BandInput d V W D K)
    (Y : LocalData (Index d) K) (H : SetOf d) :=
  let w := deploy x bal u Y
  let t := w.value.refresh u.avail u.sources H u.pages
  Result.mk t.value (callWith 4+w.cost+fields 3+callWith 5+t.cost+produce 1)

theorem activate_value (x : Tools) (bal : Curve.Balanced d) (u : BandInput d V W D K)
    (Y : LocalData (Index d) K) (H : SetOf d) :
    activate x bal u Y H =
      let t := (screen x bal u Y).refresh u.avail u.sources H u.pages
      ⟨t.value,75+d.capacity*4+t.cost⟩ := by
  simp only [activate,deploy,Activation.alloc_eq,screen,Result.mk.injEq,true_and]
  scalar_charges

theorem priced (a : Covers x d k c t) (e : u.table.pending.length ≤ k)
    {Y : LocalData (Index d) K} (q : ∀ i, (Y.terms i).length ≤ 0) :
    (screen x bal u Y).Price t k 0 :=
  ⟨⟨a.pointer,group_pos bal,positive_trail bal,e⟩,bal.successesPos,bal.lines.ge,
    scale_ok a,(side_eq d bal).le,q⟩


end
end FastLDMI.Blocking.Tree.Tier.Wide
