import FastLDMI.Wave.Charge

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


theorem execute (w : Dock C A p k) (u : Valid C A k s)
    (h : New A k x (lit x)) (y : Bool) (o : Order I) :
    ∃ r z n m, Run o C A p k s x y r z n ∧ Stamp C A p k s x y r z m ∧
      n ≤ fee I * (m+1) := by
  let d : Input I K := ⟨put C k x, step k A (lit x),insert k s.left,plug k s.rep,
    step k s.free y,lit x⟩
  have q : Paint (view (symbols d.board) 0) d.active d.valid d.owner := by
    have v := (inflate w h u.zero 0).1
    rw [next_zero] at v
    exact v
  obtain ⟨J,ψ,P,e⟩ := probe_terminates q p k
  obtain ⟨t,j,b⟩ := pay (d := d) q e o A s
  have a := (Cull.Pay.hand_spec o q e d.free).1
  have k₀ : Turn C A p k s x (lit x) y J ψ P (hand o p k d J ψ P).result :=
    ⟨w,u,h,e,a⟩
  refine ⟨_,_,_,P.size,⟨t,?_,rfl⟩,.made k₀,?_⟩
  · rw [prepare_eq o w u]
    exact j
  have := prepare_le o C A k s x y
  omega

variable {r : Note I K}

theorem Stamp.valid (h : Stamp C A p k s x y r z n) : Valid C A k z := by
  cases h with
  | made e => exact e.valid

theorem Stamp.budget (h : Stamp C A p k s x y r z n) :
    n + 16*(cells A z).card ≤ 16*(cells A s).card + 28 ∧
    Work r.raw ≤ n ∧ r.kept.Sublist r.raw ∧ r.graph = put C k x ∧
    (r.regular = true ↔ stable A s z) ∧
    ∀ v ∈ r.raw, v.2.stack.length ≤ n := by
  cases h with
  | @made J ψ P v e =>
    refine ⟨e.charge.2,P.work _ _,e.cull.sub,rfl,decide_eq_true_iff,?_⟩
    intro t u
    simpa using (P.stackSize [] (p,k) _ u).2


end
end FastLDMI.Wave
