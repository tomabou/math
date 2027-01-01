import FastLDMI.Wave.Act

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Wave
open Arms Dag TJ TJ.Cull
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


theorem store_eq (o : Order I) (A : Finset I) (p k : I)
    (s : State I) (d : Input I K) (J : Finset I) (ψ : I → I) (P : Script I K) :
    (store o A p k s d J ψ P).val =
      (tag d.board A p k s d.kind J ψ P (hand o p k d J ψ P).result,
        result k J ψ (hand o p k d J ψ P).result) := by
  rw [store,(Script.emit_spec (p,k) P [] []).1,List.append_nil,finish_eq]

theorem store_time (o : Order I) (A : Finset I) (p k : I)
    (s : State I) (d : Input I K) (J : Finset I) (ψ : I → I) (P : Script I K) :
    (store o A p k s d J ψ P).time ≤ 250*(Fintype.card I+1) := finish_le ..

def fee (I : Type) [Fintype I] := 300000 * (Fintype.card I+1)

theorem pay {d : Input I K}
    (q : Paint (view (symbols d.board) 0) d.active d.valid d.owner)
    (u : Probe (symbols d.board) d.active d.valid d.owner p k J ψ P)
    (o : Order I) (A : Finset I) (s : State I) :
    ∃ t, Act o A p k s d
        (tag d.board A p k s d.kind J ψ P (hand o p k d J ψ P).result)
        (result k J ψ (hand o p k d J ψ P).result) t ∧
      t + (250*(Fintype.card I+1)+1) ≤ fee I * (P.size+1) := by
  obtain ⟨n,e⟩ := u.run o
  have h := Act.done (d := d) (A := A) (s := s) q.sub e
  rw [store_eq] at h
  refine ⟨_,h,?_⟩
  have a := e.bound
  simp only [Dag.fee,Dag.rate,Axis.length_eq] at a
  have j := (Script.emit_spec (p,k) P [] []).2
  have y : (hand o p k d J ψ P).time ≤ 254*P.size+56*Fintype.card I+81 :=
    (Cull.Pay.hand_spec o q u _).2
  have r := store_time o A p k s d J ψ P
  simp only [enter,steps,List.length_cons,List.length_nil,fee]
  ring_nf at a ⊢;omega


end
end FastLDMI.Wave
