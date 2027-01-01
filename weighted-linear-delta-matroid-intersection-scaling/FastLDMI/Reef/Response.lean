import FastLDMI.Reef.Cell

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


def GoodOn (f : E → Bool) (w : List (E × Note I K)) (X : E → K) :=
  ∀ e r, (e,r) ∈ w → Good (f e) (X e)

def Failed (C : Board I K) (d : E → Column I K) (p k : I) (ρ : I → K) (X : E → K) (e : E) :=
  Refuted (symbols (put C k (d e))) (next k ρ (X e)) univ (p,k)

def Hit (C : Board I K) (d : E → Column I K) (p k : I) (ρ : I → K) (X : E → K)
    (e : E) (t : Finset I) :=
  let D := view (symbols (put C k (d e))) (next k ρ (X e))
  Opt D univ (D p) (D k) t

namespace Log

theorem raw (h : Log C A p k d f s w z n) (r : On C A k ρ s.left s.rep)
    (j : Hush (score k ρ X) (deck false w)) :
    On C A k ρ z.left z.rep ∧ ∀ e ∈ w.map Prod.fst, Failed C d p k ρ X e := by
  induction h with
  | nil => exact ⟨r,by simp⟩
  | @cons s e y z₁ a w z b i g ih =>
    cases i with
    | made q =>
      obtain ⟨u,t⟩ := hush_append.mp j
      have m := (Script.quiet (marks := []) (tag := (p,k))).mp
        ((hush_record (b := false) (e := e)).mp u)
      obtain ⟨v,k'⟩ := ih (q.keep r m) t
      refine ⟨v,fun e' a => ?_⟩
      rcases List.mem_cons.mp a with d|d
      · subst e'; exact q.fail r m
      exact k' _ d

theorem raw_first (h : Log C A p k d f s w z n) (r : On C A k ρ s.left s.rep)
    (j : First (score k ρ X) a₀ (deck false w))
    (t : Replay (symbols a₀.graph) a₀.label.2.stack ∅ 0 t₀ a) :
    ∃ l e u, w.map Prod.fst = l ++ e :: u ∧ a₀.key = some e ∧
      (∀ i ∈ l, Failed C d p k ρ X i) ∧ Hit C d p k ρ X e t₀ ∧ a ≤ t₀.card := by
  induction h with
  | nil => simpa [deck] using j.mem
  | @cons s e y z₁ b w z n i g ih =>
    cases i with
    | made q =>
      rw [deck_cons,First.append] at j
      rcases j with u|⟨u,t'⟩
      · obtain ⟨l,rfl,m⟩ := first_record.mp u
        exact ⟨[],e,_,rfl,rfl,by simp,q.read r m t⟩
      have m := (Script.quiet (marks := []) (tag := (p,k))).mp (hush_record.mp u)
      obtain ⟨l,e',u',b₁,b₂,b₃,o⟩ := ih (q.keep r m) t'
      refine ⟨e::l,e',u',by simp [b₁],b₂,fun j v => ?_,o⟩
      rcases List.mem_cons.mp v with rfl|v
      · exact q.fail r m
      exact b₃ _ v

end Log


end
end FastLDMI.Reef
