import FastLDMI.Blocking.Pipe.Wide.Return
import FastLDMI.Blocking.Pipe.Tier.Combine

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
  {n k c t C : ℕ} {d : Curve.Sizes}
  {θ : MM.Kernels} {z : Slots} {bal : Curve.Balanced d}
open Mosaic Archive BandInput
variable {m₀ : Archive.State d K} {c₀ : Archive.Context d K}
    {z₀ : BandInput d V W D K} {x : Tools} {ω : Swift.Reader}
    {y₀ : Result (Reply d D K)} {out₀ : z₀.Log (current z₀)}
    {L₀ H₀ P₀ F₀ U₀ : SetOf d} {r₀ : Claim d D} {E₀ : Numeric.Table d.capacity K}
    {j₀ : Shift d V W K} {ℓ₀ : Local d K}
def advance (j : Shift d V W K) (x : Tools) (h : Curve.Balanced d)
    (z : BandInput d V W D K) (y : Reply d D K) (P : SetOf d) (m : Local d K) :
    Result (State d K) :=
  let q := Combine.install j z y P m
  let a := enter x h q.value
  ⟨⟨m,a.value.pages,a.value.ordinary,a.value.color⟩,
    callWith 5+q.cost+callWith 3+a.cost+fields 4+produce 4⟩


variable (v : Session m₀ c₀ z₀ x bal k c t y₀ out₀)
include v

theorem Session.install_eq (j : Shift d V W K)
    (P : SetOf d) (m : Local d K) :
    (Combine.install j z₀ y₀.value P m).value = j.next z₀ y₀.value out₀ P m := by
  simp only [Combine.install,subtract_eq,v.certified.colors,v.certified.reached,Shift.next]

variable (p₀ : Passage j₀ z₀ y₀.value out₀ P₀ F₀ ℓ₀ bal x k L₀)
include p₀

theorem Session.next_ready :
    Ready (advance j₀ x bal z₀ y₀.value P₀ ℓ₀).value bal
      (j₀.later z₀ out₀ P₀ L₀ F₀) ∧
    z₀.volume (current z₀) out₀ + (j₀.later z₀ out₀ P₀ L₀ F₀).frame.reserve ≤
      c₀.frame.reserve + 3*z₀.ids.length + 2*z₀.claims.length := by
  refine ⟨?_,v.balance p₀.paid.choose_spec⟩
  simp only [advance,v.install_eq,p₀.arrived.entered v.covers]
  have r := p₀.arrived.activation v.covers
  exact ⟨rfl,rfl,p₀.valid,p₀.arrived.reach,.inr ⟨V,W,_,_,_,_,rfl,rfl,r.2.1,
    p₀.arrived.good v.covers,fun j m => ⟨m,fun i h e => ⟨i,h,le_rfl,e⟩⟩⟩,
    p₀.arrived.localDepth,fun j m i h o => p₀.arrived.kept j m (by simp [Shift.next]) i h o,
    p₀.cold⟩

theorem Session.advance_time :
    let z := j₀.next z₀ y₀.value out₀ P₀ ℓ₀
    (advance j₀ x bal z₀ y₀.value P₀ ℓ₀).cost ≤
      (enter x bal z).cost + 150*d.capacity := by
  have h := positive_capacity bal
  simp only [advance,v.install_eq]
  simp only [Combine.install,subtract_eq]
  scalar_charges

end
end FastLDMI.Blocking.Tree.Tier.Wide
