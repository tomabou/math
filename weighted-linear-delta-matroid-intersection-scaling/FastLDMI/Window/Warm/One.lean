import FastLDMI.Window.Warm.Launch

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open DTree Arms.Dag MM Blocking.Emit Star Scan
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K] {κ : ℕ}
  {i j : V} {l w : List V} {n k m : ℕ} {q : V → ℤ} {c : ℤ}
  {s t : State V K} {D : Data V K} {M : Model D} {p : Keys V}
  {a b : Option V} {P R : Finset V} {e : Bank V K}
variable {Q : Agenda V} {d : Desk V K} {A B : ℕ}
variable {E : Data V K} {F : Roster V K} {r : V → V} {z : Trace V}
  {f : V → K} {g : V → ℕ} {T : V → Finset V}
variable [DecidableEq K] {C : Clerk V K} {u : Marks V}

namespace Clerk

def width (C : Clerk V K) (z : Trace V) (i : V) := (C.issue z i).value.length
def opened (C : Clerk V K) (z : Trace V) (i : V) :=
  weight (C.issue z i).value (C.burst i)

def fare (C : Clerk V K) (z : Trace V) (q : V → ℤ) (s : State V K) (i : V) :=
  8 + 2*C.width z i + net q s i + (Fintype.card V+1)*C.opened z i

end Clerk

def Notebook.one (y : Notebook V K) (C : Clerk V K) (z : Trace V) (p : Keys V) (i : V) :=
  let g := C.issue z i
  let a := y.agenda.admit g.value (C.burst i)
  let b := y.introduce C z p i g.value
  let x := a.value.close C.now p b.value g.value
  let r := y.marks.extend x.value z C.past.hub C.value i y.state.last
  (⟨⟨x.value,a.value,r.value⟩,
    g.cost+a.cost+b.cost+x.cost+r.cost+steps [
      .read,.read,.read,.jump,.read,.write,.read,.read,.read,.read,.read,.read,.read,.read,
      .jump,.read,.jump,.read,.jump,.read,.write,.read,.read,.read,.read,.read,.read,.jump,
      .read,.write,.read,.read,.read,.read,.read,.read,.jump,.read,.write,
      .read,.read,.read,.read,.read,.read,.read,.read,.read,.read,.read,.jump,.read,.write,
      .read,.write,.read,.write,.read,.write]⟩ : Result (Notebook V K))

theorem one_budget {c₀ c₁ c₂ c₃ c₄ x v u r y : ℕ}
    (t : c₁ ≤ 60*(x+1)) (a : c₂ ≤ unit κ*(1+v+u))
    (b : c₃ ≤ unit κ*(x+2+r)) (d : c₄ ≤ 200*(y+1)) :
    c₀+c₁+c₂+c₃+c₄+60 ≤ c₀ + unit κ*((8+2*x+v+u)+y+r) := by
  have h := minimum κ
  have m := Nat.mul_le_mul_right x h
  have k := Nat.mul_le_mul_right y h
  simp only [mul_add,mul_one,mul_left_comm (unit κ) 2 x] at a b ⊢
  omega

structure Entry (C : Clerk V K) (z : Trace V) (E : Data V K) (M : Model D)
    (q : V → ℤ) (c : ℤ) (p : Keys V) (κ A B : ℕ) (P R : Finset V) (i : V)
    (s t : State V K) (y : Notebook V K) (x : Result (Notebook V K)) : Prop where
  frontier : Front C z E M q c p κ (z.stamp i) (P ∪ C.grants z i)
    (raiseSet R (C.issue z i).value (C.burst i)) t x.value
  tracked : Kept C z E D t x.value.marks (z.stamp i)
  progress : Evolve D s t
  segment : (C.plan z E).Slice s t i y.marks.slot x.value.marks.slot
  cut : x.value.marks.point = y.marks.point
  price : Progress q s t A B
  add : size s ≤ size t
  jobs : x.value.agenda.jobs.length = y.agenda.jobs.length+C.width z i
  reserve : x.value.agenda.assist.length = y.agenda.assist.length+C.opened z i
  cost : x.cost ≤ (C.issue z i).cost +
    unit κ*(C.fare z q s i + (size t-size s) + rate q s t A B)

end
end FastLDMI.Gliding
