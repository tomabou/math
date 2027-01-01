import FastLDMI.Reef.Effort
import FastLDMI.Pulse.Task

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Reef
open Arms Dag TJ TJ.Cull Wave
noncomputable section

variable {I K : Type} [Fintype I] [LinearOrder I] [Field K]
    {A L J U R Z : Finset I} {φ ψ ξ : I → I} {C : Board I K}
    {ρ η τ : I → K} {i j k p : I}
    {P Q : Script I K} {S : List (Script I K)} {T : List (I × I)}
    {o : Order I} {n : ℕ}

variable {b : Bool} {x : Column I K} {c : K}

variable {s z : State I} {y : Bool} {v : Reply I K}

variable [DecidableEq K]
open Dag.Scalar

variable {E : Type} {l t : List E} {d : E → Column I K} {f : E → Bool}
    {r : Note I K} {w u : List (E × Note I K)} {e : E}
    {m a a' : ℕ} {s' z' : State I}

variable {a₀ : Cell E I K} {X Y : E → K} {q₀ : Label I K} {t₀ : Finset I}

variable {D F : Footer I K}


def find (o : Order I) : Scaling.Task (Cell E I K) (Finset I) :=
  fun w => Recover o w.graph w.label

theorem det (o : Order I) : (find (K := K) (E := E) o).Deterministic :=
  fun b c => Recover.same b c

def recover (o : Order I) (a₀ : Cell E I K) :=
  Pulse.call (find o) (det o) a₀ ∅

theorem Group.cost_recover (h : Group C A p k s d f w T D)
    (b : On C A k ρ s.left s.rep)
    (v : First (score k ρ X) a₀ (all false C w D))
    (r : Recover o a₀.graph a₀.label t₀ n) :
    (∃ m, Replay (symbols a₀.graph) a₀.label.2.stack ∅ 0 t₀ m) ∧
      n ≤ 20000000*(Fintype.card I+1)^2 := by
  obtain ⟨g,i⟩ := h.replay v.mem
  cases r with
  | @start q t p =>
    obtain ⟨x,y⟩ := p.spec g
    refine ⟨⟨_,x⟩,?_⟩
    have m := (h.first b v x).1.trans (card_le_univ _)
    rw [mul_zero,add_zero] at y
    refine (Nat.add_le_add (local_le _ _ (by simp)) y).trans ?_
    have d : 2*a₀.label.2.stack.length+1+q ≤ 90*(Fintype.card I+1) := by omega
    refine (Nat.add_le_add_left (Nat.mul_le_mul_left _ d) _).trans ?_
    simp only [Dag.fee,Dag.rate,Axis.length_eq]
    ring_nf;omega

theorem Group.restore (h : Group C A p k s d f w T D)
    (b : On C A k ρ s.left s.rep)
    (v : First (score k ρ X) a₀ (all false C w D)) (o : Order I) :
    (∃ m, Replay (symbols a₀.graph) a₀.label.2.stack ∅ 0 (recover o a₀).val m) ∧
      (recover o a₀).time ≤ 20000001*(Fintype.card I+1)^2 := by
  obtain ⟨q,n,r⟩ := recover_terminates (h.replay v.mem).1 o a₀.label
  obtain ⟨m,y⟩ := h.cost_recover b v r
  obtain ⟨e,g⟩ := Pulse.call_run (p := find o) (x := a₀) (det o) ∅ r
  rw [recover,e,g]
  exact ⟨m,by ring_nf at y ⊢;omega⟩


end
end FastLDMI.Reef
