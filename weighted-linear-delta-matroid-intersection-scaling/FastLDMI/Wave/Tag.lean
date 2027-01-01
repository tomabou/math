import FastLDMI.Wave.Seats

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


/-- One event keeps the stack for every visible report, and the full
list for predecessor queries. A regular event admits a shorter evaluator. -/
structure Note (I K : Type) where
  graph : Board I K
  raw : List (Label I K)
  kept : List (Label I K)
  regular : Bool
  root : I
  coeff : K
  jump : K

def co (s : State I) (p k : I) (b : Bool) (v : Reply I K) :=
  if s.rep p ∈ s.free then scale b k v else 0

def tag (C : Board I K) (A : Finset I) (p k : I) (s : State I)
    (b : Bool) (J : Finset I) (ψ : I → I) (P : Script I K) (v : Reply I K) : Note I K :=
  ⟨C,P.deck [] (p,k),v.keep,decide ((cells A s).card ≤ (live A (J.erase k) ψ).card),
    s.rep p,co s p k b v,v.ratio (s.rep p)⟩

def finish (o : Order I) (C : Board I K) (A : Finset I) (p k : I)
    (s : State I) (b : Bool) (J : Finset I) (ψ : I → I)
    (raw : List (Label I K)) (v : Reply I K) : Pulse (Note I K × State I) := do
  let L ← bits o k J false
  let l ← stock o A s.left s.rep
  let j ← stock o A L ψ
  let r ← Pulse.le l j
  let i ← Pulse.read s.rep p
  let u ← Pulse.bit s.free i
  let q ← Pulse.test u (fun _ => Pulse.test b (fun _ => Pulse.read v.ratio k)
    (fun _ => Pulse.ref 0)) (fun _ => Pulse.ref 0)
  let d ← Pulse.read v.ratio i
  let m ← Pulse.join C raw
  let h ← Pulse.join v.keep r
  let a ← Pulse.join i q
  let x ← Pulse.join ψ v.free
  let y ← Pulse.join d L
  Pulse.join ⟨m.1,m.2,h.1,h.2,a.1,a.2,y.1⟩ ⟨y.2,x.1,x.2⟩

theorem finish_eq (o : Order I) (C : Board I K) (A : Finset I) (p k : I)
    (s : State I) (b : Bool) (J : Finset I) (ψ : I → I)
    (P : Script I K) (v : Reply I K) :
    (finish o C A p k s b J ψ (P.deck [] (p,k)) v).val =
      (tag C A p k s b J ψ P v,result k J ψ v) := by
  simp only [finish,unplug,Pulse.bind_val,(stock_spec o A s.left s.rep).1,
    (stock_spec o A (J.erase k) ψ).1,Pulse.read,Pulse.bit,Pulse.join,
    Pulse.test_val,Pulse.le,Pulse.ref_val,decide_eq_true_eq]
  rfl

theorem finish_le (o : Order I) (C : Board I K) (A : Finset I) (p k : I)
    (s : State I) (b : Bool) (J : Finset I) (ψ : I → I)
    (raw : List (Label I K)) (v : Reply I K) :
    (finish o C A p k s b J ψ raw v).time ≤ 250*(Fintype.card I+1) := by
  have := (bits_spec o k J false).2
  have := (stock_spec o A s.left s.rep).2
  have := (stock_spec o A (J.erase k) ψ).2
  simp only [finish,Pulse.bind_time,unplug,Pulse.le,Pulse.read,Pulse.bit,Pulse.join,
    Pulse.test_time,Pulse.ref_time]
  split_ifs <;> omega


end
end FastLDMI.Wave
