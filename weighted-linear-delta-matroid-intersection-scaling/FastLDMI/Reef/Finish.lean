import FastLDMI.Reef.Use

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


structure Footer (I K : Type) where
  all : List (Label I K)
  short : List (Label I K)

inductive Finish (o : Order I) (C : Board I K) (A : Finset I)
    (s : State I) (T : List (I × I)) : Footer I K → ℕ → Prop
  | stop {J ψ S v n m} : A ⊆ s.left →
      ExecSeries o (symbols C) A s.left s.rep T J ψ S n →
      Cull.Pay.Walk o C A s.left s.rep s.free T S v m →
      Finish o C A s T ⟨(issue T S).result,v.keep⟩
        (overhead+n+m+(issue T S).time)

inductive End (C : Board I K) (A : Finset I) (k : I)
    (s : State I) (T : List (I × I)) : Footer I K → Prop
  | stop {J ψ S v} : Wave.Valid C A k s →
      Series (symbols C) A s.left s.rep T J ψ S →
      Cull.Result A s.left s.rep J ψ s.free (publish T S) v →
      End C A k s T ⟨publish T S,v.keep⟩

variable {D F : Footer I K}

theorem Finish.same (h : Finish o C A s T D n) (m₀ : Finish o C A s T F m) :
    D = F ∧ n = m := by
  cases h with
  | stop j x y =>
    cases m₀ with
    | stop _ x' y' =>
      obtain ⟨rfl,rfl,rfl,rfl⟩ := x.same x' j
      obtain ⟨rfl,rfl⟩ := y.unique y' j
      exact ⟨rfl,rfl⟩

theorem nodes_le (j : Wave.Valid C A k s)
    (g : Series (symbols C) A s.left s.rep T J ψ S) :
    nodes S ≤ 32*Fintype.card I + 12*T.length := by
  have v := (g.count j.zero.paint j.zero.fade (fun _ => rfl)).2.2.2
  rw [←live_card j.zero.paint.sub] at v
  have y := card_le_univ A
  have l := card_le_univ (live A s.left s.rep)
  omega

theorem tail_fee (s : State I) (o : Order I) (C : Board I K) (T : List (I × I))
    (x : ExecSeries o (symbols C) A s.left s.rep T J ψ S n)
    (y : m ≤ Cull.Pay.bound I T S) :
    overhead+n+m+(issue T S).time ≤
      1000000*(Fintype.card I+1)*(nodes S + T.length + 1) := by
  have a := x.bound
  have b := (issue_spec T S).2
  simp only [Dag.fee,Dag.rate,Axis.length_eq,overhead,steps,List.length_cons,List.length_nil,
    Cull.Pay.bound] at a y ⊢
  ring_nf at a y ⊢;omega

theorem finish (o : Order I) (h : Wave.Valid C A k s)
    (u : T.length ≤ Fintype.card I) : ∃ D n, Finish o C A s T D n ∧ End C A k s T D ∧
      n ≤ 45000000*(Fintype.card I+1)^2 := by
  obtain ⟨J,ψ,S,b⟩ := Series.terminates h.zero.paint h.zero.fade T
  obtain ⟨n,e⟩ := b.run o
  obtain ⟨v,m,d,q,l⟩ := Cull.Pay.solve o h.zero.paint h.zero.fade b s.free
  refine ⟨_,_,.stop h.zero.paint.sub e d,?_,(tail_fee s o C T e q).trans ?_⟩
  · rw [(issue_spec T S).1]
    exact .stop h b l
  have r := nodes_le h b
  have a : nodes S + T.length + 1 ≤ 45*(Fintype.card I+1) := by omega
  exact (Nat.mul_le_mul_left _ a).trans (le_of_eq (by ring))


end
end FastLDMI.Reef
