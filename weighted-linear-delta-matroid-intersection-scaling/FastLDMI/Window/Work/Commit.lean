import FastLDMI.Window.Work.Refresh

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

def post [DecidableEq K] (d : Desk V K) (e : Bank V K) (p : Keys V)
    (l : List V) (i : V) (a : K) :=
  let j := d.tag e.hub i
  let x := patch (alert e i j a) l d.memo
  let b := d.tape.push p i
  (⟨{d with
      stamp := Function.update d.stamp i (d.last+1)
      side := Function.update d.side i (some j)
      coeff := Function.update d.coeff i a
      last := d.last+1
      memo := x.value
      tape := b.value },
    x.cost+b.cost+steps [.read,.read,.read,.read,.jump,.read,.read,.jump,.read,.write,
      .read,.read,.read,.read,.read,.read,.read,.jump,.read,.write,.read,.read,.read,.read,
      .jump,.read,.write,.read,.read,.read,.read,.add,.write,.read,.read,.read,.read,.write,
      .read,.read,.read,.write,.read,.read,.read,.write,.read,.write,.read,.write,.read,.write,
      .read,.write,.read,.write]⟩ : Result (Desk V K))

theorem Plays.post [DecidableEq K] (u : d.Plays D s R p) (v : s.Valid M)
    (o : e.Serves D κ) (x : s.waits D i) (r : l.toFinset = R) :
    (d.post e p l i (s.ratio D i)).value.Plays D (s.commit D i) R p ∧
    (d.post e p l i (s.ratio D i)).cost ≤ (41+2*κ)*l.length+90 := by
  obtain ⟨a,b⟩ := u.memo.refresh v o x r
  simp only [Desk.post,o.hub,u.owner,u.last]
  constructor
  · refine ⟨u.owner,u.kind,?_,?_,?_,a,rfl,u.tape.extend v x.1⟩
    · funext j; simp [u.stamp,Function.update_apply,State.commit]
    · funext j
      by_cases y : j = i
      · subst j; simp [Desk.source,leader,State.commit]
      change leader (Function.update d.side i (some (s.tag i))) j =
        if j = i then _ else _
      simp only [leader,Function.update_of_ne y,if_neg y]
      exact congrFun u.side j
    funext j; simp [u.coeff,Function.update_apply,State.commit]
  simp only [Tape.push,steps,List.length_nil,List.length_cons]
  omega

end Desk

end
end FastLDMI.Gliding
