import FastLDMI.Reef.Read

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


def attach (q : Option E) (C : Board I K)
    (l : List (Label I K)) (a : List (Cell E I K)) :=
  Pulse.roll l (fun p => do
    let r ← Pulse.join q C
    let t ← Pulse.join r p
    Pulse.ref (Cell.mk t.1.1 t.1.2 t.2)) a Pulse.cons

omit [Fintype I] [LinearOrder I] [Field K] [DecidableEq K] in
theorem attach_ok (q : Option E) (C : Board I K) (l : List (Label I K)) (a : List (Cell E I K)) :
    (attach q C l a).val = l.map (Cell.mk q C) ++ a ∧
    (attach q C l a).time ≤ 3 + l.length*22 := by
  induction l with
  | nil => exact ⟨rfl,le_rfl⟩
  | cons x l ih =>
    simp only [attach,Pulse.roll,Pulse.bind_time,Pulse.bind_val,Pulse.join,Pulse.cons,
      Pulse.ref_time,Pulse.ref_val,List.length_cons,List.map_cons,List.cons_append] at ih ⊢
    exact ⟨congrArg _ ih.1,by omega⟩

def load (b : Bool) (z : List (E × Note I K)) (a : List (Cell E I K)) :=
  Pulse.roll z (fun t => do
    let e ← Pulse.fst t
    let r ← Pulse.snd t
    let q ← Pulse.ref (some e)
    let v ← Pulse.ref r.graph
    let u ← Pulse.test b (fun _ => Pulse.ref r.kept) (fun _ => Pulse.ref r.raw)
    let j ← Pulse.join q v
    Pulse.join j u) a fun x t => attach x.1.1 x.1.2 x.2 t

omit [DecidableEq K] in
theorem load_ok (b : Bool) (w : List (E × Note I K)) (a : List (Cell E I K)) :
    (load b w a).val = deck b w ++ a ∧
    (load b w a).time ≤ 3+35*w.length+22*(deck b w).length := by
  induction w with
  | nil => exact ⟨rfl,le_rfl⟩
  | cons t w ih =>
    rcases t with ⟨e,r⟩
    have h := attach_ok (some e) r.graph (face b r) (load b w a).val
    rw [deck_cons,List.length_cons,List.length_append,record,List.length_map,List.append_assoc]
    rw [ih.1] at h
    have j : (load b ((e,r)::w) a).val =
        (attach (some e) r.graph (face b r) (load b w a).val).val ∧
        (load b ((e,r)::w) a).time =
          4+23+1+(load b w a).time+1+(attach (some e) r.graph (face b r) (load b w a).val).time :=
      by cases b <;> exact ⟨rfl,rfl⟩
    rw [j.1,j.2]
    change (attach (some e) r.graph (face b r) (load b w a).val).val = _ ∧
      4+23+1+(load b w a).time+1+(attach (some e) r.graph (face b r) (load b w a).val).time ≤ _
    rw [ih.1]
    dsimp only
    exact ⟨h.1,by omega⟩


end
end FastLDMI.Reef
