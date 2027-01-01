import FastLDMI.Arms.Dag.Unique

open Finset LDMI
namespace FastLDMI.Arms.Dag

variable {I K : Type} [Fintype I] [LinearOrder I] [Field K] [DecidableEq K]
    {o : Order I} {M : I → Symbol I K} {x y : Symbol I K} {φ ψ ξ : I → I}
    {A L J s t u v w R W : Finset I} {P Q : Script I K} {a b i j k l g : I}
    {n m : ℕ}

variable {T : List (I × I)} {C : Board I K} {S U : List (Script I K)}
    {V W : List (Label I K)} {v : Label I K} {w : List (Mark I K)} {r h l : ℕ}

theorem ExecSeries.same (p : ExecSeries o M A L φ T J ψ S n)
    (q : ExecSeries o M A L φ T R ξ U m) (z : A ⊆ L) :
    J = R ∧ ψ = ξ ∧ S = U ∧ n = m := by
  induction p generalizing R ξ U m with
  | nil => cases q;exact ⟨rfl,rfl,rfl,rfl⟩
  | cons t _ ih =>
    cases q with
    | cons u v =>
      obtain ⟨rfl,rfl,rfl,rfl⟩ := t.identical u z
      obtain ⟨rfl,rfl,rfl,rfl⟩ := ih v (t.live z)
      exact ⟨rfl,rfl,rfl,rfl⟩

theorem Prepare.same (p : Prepare o C T S n) (q : Prepare o C T U m) :
    S = U ∧ n = m := by
  cases p with
  | build t =>
    cases q with
    | build u =>
      obtain ⟨rfl,rfl,rfl,rfl⟩ := t.same u (subset_univ _)
      exact ⟨rfl,rfl⟩

theorem Compile.same (p : Compile o C T V n) (q : Compile o C T W m) :
    V = W ∧ n = m := by
  cases p with
  | issue t =>
    cases q with
    | issue u =>
      obtain ⟨rfl,rfl⟩ := t.same u
      exact ⟨rfl,rfl⟩

theorem ExecClimb.same (p : ExecClimb o M A x L n) (q : ExecClimb o M A x J m) :
    L = J ∧ n = m := by
  induction p generalizing J m <;> cases q <;> grind

theorem ExecReplay.same (p : ExecReplay o M w L r J h n)
    (q : ExecReplay o M w L r R l m) : J = R ∧ h = l ∧ n = m := by
  induction p generalizing R l m with
  | nil => cases q; exact ⟨rfl,rfl,rfl⟩
  | add _ ih =>
    cases q with
    | add a =>
      obtain ⟨rfl,rfl,rfl⟩ := ih a
      exact ⟨rfl,rfl,rfl⟩
  | climb u _ ih =>
    cases q with
    | climb v b =>
      obtain ⟨rfl,rfl⟩ := u.same v
      obtain ⟨rfl,rfl,rfl⟩ := ih b
      exact ⟨rfl,rfl,rfl⟩

theorem Recover.same (p : Recover o C v L n) (q : Recover o C v J m) :
    L = J ∧ n = m := by
  cases p with
  | start t =>
    cases q with
    | start u =>
      obtain ⟨rfl,rfl,rfl⟩ := t.same u
      exact ⟨rfl,rfl⟩

end FastLDMI.Arms.Dag
