import FastLDMI.Window.Work.Base

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open DTree Arms.Dag MM Blocking.Emit Star Scan
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K] {κ : ℕ}
  {i j h : V} {l w : List V} {n k : ℕ} {q : V → ℤ} {c : ℤ}
  {s t : State V K} {D : Data V K} {M : Model D} {p : Keys V}
  {a b : Option V} {P R : Finset V} {e : Bank V K}

namespace Desk
variable {d : Desk V K} {g : V → Option (Option V)} {m : V → V}

/-! # A read of one confirmed direction uses at most two matrix entries -/

def consult (d : Desk V K) (e : Bank V K) (i : V) : Option V → Result K
  | none => ⟨e.c i,steps [.read,.jump,.read,.read,.read,.write]⟩
  | some j =>
    let a := e.cell i j
    let b := e.cell i (d.source j)
    ⟨a.value-d.coeff j*b.value,a.cost+b.cost+steps [
      .read,.jump,.read,.read,.read,.read,.jump,.read,.read,.read,.jump,.read,
      .read,.read,.read,.read,.jump,.read,.read,.read,.read,.mul,.read,.add,.write]⟩

def measure (d : Desk V K) (e : Bank V K) (i : V) :=
  let a := d.tag e.hub i
  let b := (d.memo a).getD none
  let u := d.consult e i b
  let v := d.consult e a b
  (⟨u.value/v.value,u.cost+v.cost+steps [
    .read,.read,.read,.read,.read,.read,.jump,.read,.read,.write,.read,.read,.read,.jump,
    .read,.read,.write,.read,.read,.read,.read,.jump,.read,.read,.read,.read,.jump,
    .read,.read,.mul,.write]⟩ : Result K)

namespace Plays
variable (u : d.Plays D s R p) (o : e.Serves D κ)
include u

omit [Fintype V] in
theorem rank (a : Option V) : d.rank a = s.rank a := by
  cases a with
  | none => rfl
  | some i => exact congrFun u.stamp i

omit [Fintype V] in
theorem mode (i : V) : d.mode D.hub i = s.mode i := by rw [Desk.mode,u.owner,u.kind]; rfl

omit [Fintype V] in
theorem first (a : s.active i) : d.first D.hub i = s.parent i := by
  rw [Desk.first,u.owner,u.memo.active _ a]; rfl

omit [Fintype V] in
theorem born (a : s.active i) : d.born D.hub i = s.born i := by
  rw [Desk.born,u.first a,u.rank]; rfl

include o

theorem consult (i : V) (a : Option V) :
    (d.consult e i a).value = s.row D a i ∧ (d.consult e i a).cost ≤ 25+2*κ := by
  cases a with
  | none => exact ⟨congrFun o.source _,(show 6 ≤ 25 by decide).trans (Nat.le_add_right ..)⟩
  | some j =>
    have a := o.cost i j
    have b := o.cost i (d.source j)
    simp only [Desk.consult,State.row,o.value,u.coeff,u.side,steps,List.length_cons,List.length_nil]
    change _ = D.B i ⬝ᵥ s.vector j ∧ _
    rw [State.vector_dot,u.side] at *
    exact ⟨rfl,by omega⟩

theorem measure (a : s.active i) :
    (d.measure e i).value = s.ratio D i ∧ (d.measure e i).cost ≤ 81+4*κ := by
  obtain ⟨x,y⟩ := u.consult o i (s.parent i)
  obtain ⟨v,k⟩ := u.consult o (s.tag i) (s.parent i)
  simp only [Desk.measure,o.hub,u.owner,u.memo.active _ a,Option.getD_some,
    x,v,steps,List.length_cons,List.length_nil]
  exact ⟨rfl,by omega⟩

end Plays

end Desk

end
end FastLDMI.Gliding
