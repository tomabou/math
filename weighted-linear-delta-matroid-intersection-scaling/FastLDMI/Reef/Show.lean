import FastLDMI.Reef.Emit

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


def showAll (b : Bool) (C : Board I K) (w : List (E × Note I K)) (D : Footer I K) := do
  let u ← Pulse.test b (fun _ => Pulse.ref D.short) (fun _ => Pulse.ref D.all)
  let root ← Pulse.ref none
  let a ← attach (E := E) root C u []
  load b w a

omit [DecidableEq K] in
theorem showAll_ok (b : Bool) (C : Board I K) (w : List (E × Note I K)) (D : Footer I K) :
    (showAll b C w D).val = all b C w D ∧
    (showAll b C w D).time ≤ 13+35*w.length+22*mass (all b C w D) := by
  let l := if b then D.short else D.all
  have t := attach_ok (E := E) none C l []
  rw [List.append_nil] at t
  have r := load_ok b w (bottom b C D)
  have u := length_le (all b C w D)
  unfold all bottom at u
  rw [List.length_append,List.length_map] at u
  have e : (Pulse.test b (fun _ => Pulse.ref D.short) (fun _ => Pulse.ref D.all)).val = l ∧
      (Pulse.test b (fun _ => Pulse.ref D.short) (fun _ => Pulse.ref D.all)).time = 3 :=
    by cases b <;> exact ⟨rfl,rfl⟩
  simp only [showAll,Pulse.bind_val,Pulse.bind_time,e.1,e.2,Pulse.ref_time,Pulse.ref_val,t.1]
  refine ⟨r.1,?_⟩
  change _ ∧ (load b w (l.map (Cell.mk none C))).time ≤ _ at r
  change (deck b w).length + l.length ≤ mass (all b C w D) at u
  omega

theorem Group.show_cost (h : Group C A p k s d f w T D) (b : Bool) :
    (showAll b C w D).time ≤ 1400*(Fintype.card I+1+w.length) := by
  refine (showAll_ok b C w D).2.trans ?_
  have v : mass (all b C w D) ≤ 60*Fintype.card I + 28*w.length := by
    cases b
    · exact h.mass_bound
    exact (mass_le h.sub).trans h.mass_bound
  omega


end
end FastLDMI.Reef
