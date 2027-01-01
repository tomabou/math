import FastLDMI.Window.Warm.Enlist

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

/-! # Activating retained stars without reading all their old contacts -/

def net (q : V → ℤ) (s : State V K) (i : V) :=
  ((univ : Finset V).filter fun j => 0 < s.stamp j ∧ q i = - q j).card

theorem net_length (d : Desk V K) (u : d.Plays D s R p) (k : ExactKeys p q) (i : V) :
    (d.tape.lookup p i).length = net q s i := by
  rw [← List.toFinset_card_of_nodup (u.tape.nodup.sublist (u.tape.sub i))]
  apply congrArg Finset.card
  ext j; simp [u.tape.contact k]

theorem net_mono (v : Persists s t) (i : V) : net q s i ≤ net q t i :=
  card_le_card fun _ h => mem_filter.mpr
    ⟨mem_univ _,v.grow (mem_filter.mp h).2.1,(mem_filter.mp h).2.2⟩

namespace Notebook

def transfer (y : Notebook V K) (z : Trace V) (i : V) :=
  some (Roster.rep y.marks.rep (z.via i))

def activate (y : Notebook V K) (C : Clerk V K) (z : Trace V) (p : Keys V)
    (i : V) : Result (Desk V K) :=
  if y.state.mode C.now.hub i = .off then
    let g := y.transfer z i
    let r := if C.past.hub i = i then y.state.lookup C.now p i else
      ⟨g,steps [.read,.write]⟩
    let x := y.state.wake C.now.hub (z.target i) g r.value
    ⟨x.value,x.cost+r.cost+steps [
      .read,.read,.read,.read,.read,.read,.jump,.read,.read,.jump,.read,.read,.read,.read,.jump,
      .read,.read,.read,.jump,.read,.read,.read,.read,.read,.jump,.read,.read,.write,.write,
      .read,.read,.read,.read,.read,.jump,.read,.read,.read,.read,.read,.jump,.read,.write,
      .read,.read,.read,.read,.read,.read,.read,.read,.jump,.read,.write]⟩
  else ⟨y.state,steps [.read,.read,.read,.read,.read,.read,.jump,.read,.read,.jump,
    .read,.read,.read,.read,.jump,.read,.write]⟩

def introduce (y : Notebook V K) (C : Clerk V K) (z : Trace V) (p : Keys V)
    (i : V) (l : List V) : Result (Desk V K) :=
  let r := if C.burst i then y.state.enlist C.now p l else y.activate C z p i
  ⟨r.value,r.cost+steps [.read,.read,.read,.read,.read,.read,.jump,.read,.jump,
    .read,.read,.read,.read,.read,.read,.jump,.read,.write]⟩

end Notebook

structure Preview (C : Clerk V K) (z : Trace V) (E : Data V K) (M : Model D)
    (q : V → ℤ) (c : ℤ) (p : Keys V) (P R : Finset V) (i : V)
    (s t : State V K) (d : Desk V K) : Prop where
  progress : Evolve D s t
  operating : Operating M q c p (P ∪ C.grants z i)
    (raiseSet R (C.issue z i).value (C.burst i)) t d
  pending : Pending D t (P ∪ C.grants z i) (C.issue z i).value
  hold : C.burst i = false → Hold E D t i
  price : ∀ A B, Progress q s t A B

end
end FastLDMI.Gliding
