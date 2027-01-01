import FastLDMI.TS2.Fetch.Pack

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.TS2
open Polar Arms
noncomputable section
namespace Fetch

open Dag
variable {n : ℕ} {K : Type} [Field K] [DecidableEq K] {k c : ℕ}
    {M : Fin n → Symbol (Fin n) K} {s t a w : Finset (Fin n)}
    {x : Symbol (Fin n) K} {u : List (Mark (Fin n) K)}
    {T : List (Fin n × Fin n)} {S : List (Script (Fin n) K)}
    {C : Dag.Board (Fin n) K}
variable {P : Script (Fin n) K} {i : Fin n} {v : Fin n × Fin n}
    {l : List (Dag.Label (Fin n) K)} {d : List (Key n)}

theorem emit_time :
    (emit M v P a d).time ≤ 60*(n+1)*P.size := by
  induction P generalizing a d with
  | empty => simp [emit,steps,Script.size];omega
  | say => simp [emit,steps,Script.size];nlinarith
  | fork p q ih r =>
    have t := ih (a:=a) (d:=(emit M v q a d).result)
    have z := r (a:=a) (d:=d)
    simp only [emit,Script.size,steps,List.length_cons,List.length_nil]
    nlinarith
  | add i p ih =>
    have t := ih (a:=insert i a) (d:=d)
    simp only [emit,Script.size,copied,steps,List.length_cons,List.length_nil]
    nlinarith
  | lift s x p ih =>
    have t := ih (a:=(climb M s n le_rfl x a).result) (d:=d)
    have z := climb_time (M:=M) (k:=n) (s:=s) (x:=x) (a:=a) le_rfl
    simp only [emit,Script.size,copied,steps,List.length_cons,List.length_nil]
    nlinarith

def recover (M : Fin n → Symbol (Fin n) K) :
    List (Fin n × Fin n) → List (Script (Fin n) K) → Measured (List (Key n))
  | v::T,p::S =>
    let r := recover M T S
    let l := emit M v p ∅ r.result
    ⟨l.result,steps [
      .read,.jump,.read,.jump,.read,.read,.read,.read,.read,.jump,
      .read,.jump,.read] + copied n + r.time + l.time⟩
  | _,_ => ⟨[],steps [.read,.jump,.read,.jump,.write]⟩

theorem recover_valid (o : Ordered (view M 0)) (T : List (Fin n × Fin n))
    (S : List (Script (Fin n) K)) :
    List.Forall₂ (Correct M) (publish T S) (recover M T S).result := by
  induction T generalizing S with
  | nil => exact .nil
  | cons v T ih =>
    cases S with
    | nil => exact .nil
    | cons p S => exact emit_valid o (start _) (ih S)

theorem recover_time :
    (recover M T S).time ≤ 60*(n+1)*(nodes S + T.length + 1) := by
  induction T generalizing S with
  | nil => simp [recover,steps];nlinarith
  | cons v T ih =>
    cases S with
    | nil => simp [recover,steps];nlinarith
    | cons p S =>
      have h := emit_time (M:=M) (v:=v) (a:=∅) (P:=p) (d:=(recover M T S).result)
      have t := ih (S:=S)
      simp only [recover,nodes,List.map_cons,List.sum_cons,copied,steps,
        List.length_cons,List.length_nil] at *
      nlinarith

end Fetch

end
end FastLDMI.TS2
