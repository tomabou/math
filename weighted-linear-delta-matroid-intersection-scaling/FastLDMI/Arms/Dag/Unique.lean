import FastLDMI.Arms.Dag.Same

open Finset LDMI
namespace FastLDMI.Arms.Dag

variable {I K : Type} [Fintype I] [LinearOrder I] [Field K] [DecidableEq K]
    {o : Order I} {M : I → Symbol I K} {x y : Symbol I K} {φ ψ ξ : I → I}
    {A L J s t u v w R W : Finset I} {P Q : Script I K} {a b i j k l g : I}
    {n m : ℕ}

set_option maxHeartbeats 1300000
set_option linter.unusedVariables false

theorem ExecDuel.same (p : ExecDuel o M A φ L s i x t j J u a P n)
    (q : ExecDuel o M A φ L s i x t j R v b Q m) :
    J = R ∧ u = v ∧ a = b ∧ P = Q ∧ n = m := by
  induction p generalizing R v b Q m with
  | dark p0 p1 =>
    cases q with
    | dark q0 q1 =>
      obtain ⟨rfl,rfl,rfl⟩ := p1.same q1
      exact ⟨rfl,rfl,rfl,rfl,rfl⟩
    | leaf q0 q1 =>
      exact absurd (p0.symm.trans q0) (by simp)
    | outside q0 q1 q2 q3 q4 =>
      exact absurd (p0.symm.trans q0) (by simp)
    | omitZero q0 q1 q2 q3 q4 =>
      exact absurd (p0.symm.trans q0) (by simp)
    | omitTemp q0 q1 q2 q3 q4 q5 =>
      exact absurd (p0.symm.trans q0) (by simp)
    | pair q0 q1 q2 q3 q4 q5 q6 =>
      exact absurd (p0.symm.trans q0) (by simp)
    | temp q0 q1 q2 q3 q4 q5 q6 =>
      exact absurd (p0.symm.trans q0) (by simp)
  | leaf p0 p1 =>
    cases q with
    | dark q0 q1 =>
      exact absurd (p0.symm.trans q0) (by simp)
    | leaf q0 q1 =>
      exact ⟨rfl,rfl,rfl,rfl,rfl⟩
    | outside q0 q1 q2 q3 q4 =>
      exact absurd (p1.symm.trans q1) (by simp)
    | omitZero q0 q1 q2 q3 q4 =>
      exact absurd (p1.symm.trans q1) (by simp)
    | omitTemp q0 q1 q2 q3 q4 q5 =>
      exact absurd (p1.symm.trans q1) (by simp)
    | pair q0 q1 q2 q3 q4 q5 q6 =>
      exact absurd (p1.symm.trans q1) (by simp)
    | temp q0 q1 q2 q3 q4 q5 q6 =>
      exact absurd (p1.symm.trans q1) (by simp)
  | outside p0 p1 p2 p3 p4 =>
    cases q with
    | dark q0 q1 =>
      exact absurd (p0.symm.trans q0) (by simp)
    | leaf q0 q1 =>
      exact absurd (p1.symm.trans q1) (by simp)
    | outside q0 q1 q2 q3 q4 =>
      obtain rfl := Option.some.inj (p1.symm.trans q1)
      obtain ⟨rfl,rfl,rfl⟩ := p4.same q4
      exact ⟨rfl,rfl,rfl,rfl,rfl⟩
    | omitZero q0 q1 q2 q3 q4 =>
      obtain rfl := Option.some.inj (p1.symm.trans q1)
      exact (p2 q2).elim
    | omitTemp q0 q1 q2 q3 q4 q5 =>
      obtain rfl := Option.some.inj (p1.symm.trans q1)
      exact absurd (p3.symm.trans q3) (by simp)
    | pair q0 q1 q2 q3 q4 q5 q6 =>
      obtain rfl := Option.some.inj (p1.symm.trans q1)
      exact (p2 q2).elim
    | temp q0 q1 q2 q3 q4 q5 q6 =>
      obtain rfl := Option.some.inj (p1.symm.trans q1)
      exact absurd (p3.symm.trans q3) (by simp)
  | omitZero p0 p1 p2 p3 p4 p5 =>
    cases q with
    | dark q0 q1 =>
      exact absurd (p0.symm.trans q0) (by simp)
    | leaf q0 q1 =>
      exact absurd (p1.symm.trans q1) (by simp)
    | outside q0 q1 q2 q3 q4 =>
      obtain rfl := Option.some.inj (p1.symm.trans q1)
      exact (q2 p2).elim
    | omitZero q0 q1 q2 q3 q4 =>
      obtain rfl := Option.some.inj (p1.symm.trans q1)
      obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := p5 q4
      exact ⟨rfl,rfl,rfl,rfl,rfl⟩
    | omitTemp q0 q1 q2 q3 q4 q5 =>
      obtain rfl := Option.some.inj (p1.symm.trans q1)
      exact (q2 p2).elim
    | pair q0 q1 q2 q3 q4 q5 q6 =>
      obtain rfl := Option.some.inj (p1.symm.trans q1)
      exact (p3 q3).elim
    | temp q0 q1 q2 q3 q4 q5 q6 =>
      obtain rfl := Option.some.inj (p1.symm.trans q1)
      exact (q2 p2).elim
  | omitTemp p0 p1 p2 p3 p4 p5 p6 =>
    cases q with
    | dark q0 q1 =>
      exact absurd (p0.symm.trans q0) (by simp)
    | leaf q0 q1 =>
      exact absurd (p1.symm.trans q1) (by simp)
    | outside q0 q1 q2 q3 q4 =>
      obtain rfl := Option.some.inj (p1.symm.trans q1)
      exact absurd (p3.symm.trans q3) (by simp)
    | omitZero q0 q1 q2 q3 q4 =>
      obtain rfl := Option.some.inj (p1.symm.trans q1)
      exact (p2 q2).elim
    | omitTemp q0 q1 q2 q3 q4 q5 =>
      obtain rfl := Option.some.inj (p1.symm.trans q1)
      obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := p6 q5
      exact ⟨rfl,rfl,rfl,rfl,rfl⟩
    | pair q0 q1 q2 q3 q4 q5 q6 =>
      obtain rfl := Option.some.inj (p1.symm.trans q1)
      exact (p2 q2).elim
    | temp q0 q1 q2 q3 q4 q5 q6 =>
      obtain rfl := Option.some.inj (p1.symm.trans q1)
      exact (p4 q4).elim
  | pair p0 p1 p2 p3 p4 p5 p6 p7 p8 =>
    cases q with
    | dark q0 q1 =>
      exact absurd (p0.symm.trans q0) (by simp)
    | leaf q0 q1 =>
      exact absurd (p1.symm.trans q1) (by simp)
    | outside q0 q1 q2 q3 q4 =>
      obtain rfl := Option.some.inj (p1.symm.trans q1)
      exact (q2 p2).elim
    | omitZero q0 q1 q2 q3 q4 =>
      obtain rfl := Option.some.inj (p1.symm.trans q1)
      exact (q3 p3).elim
    | omitTemp q0 q1 q2 q3 q4 q5 =>
      obtain rfl := Option.some.inj (p1.symm.trans q1)
      exact (q2 p2).elim
    | pair q0 q1 q2 q3 q4 q5 q6 =>
      obtain rfl := Option.some.inj (p1.symm.trans q1)
      obtain ⟨rfl,rfl,rfl,rfl⟩ := p4.same q4
      obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := p7 q5
      obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := p8 q6
      exact ⟨rfl,rfl,rfl,rfl,rfl⟩
    | temp q0 q1 q2 q3 q4 q5 q6 =>
      obtain rfl := Option.some.inj (p1.symm.trans q1)
      exact (q2 p2).elim
  | temp p0 p1 p2 p3 p4 p5 p6 p7 p8 =>
    cases q with
    | dark q0 q1 =>
      exact absurd (p0.symm.trans q0) (by simp)
    | leaf q0 q1 =>
      exact absurd (p1.symm.trans q1) (by simp)
    | outside q0 q1 q2 q3 q4 =>
      obtain rfl := Option.some.inj (p1.symm.trans q1)
      exact absurd (p3.symm.trans q3) (by simp)
    | omitZero q0 q1 q2 q3 q4 =>
      obtain rfl := Option.some.inj (p1.symm.trans q1)
      exact (p2 q2).elim
    | omitTemp q0 q1 q2 q3 q4 q5 =>
      obtain rfl := Option.some.inj (p1.symm.trans q1)
      exact (q4 p4).elim
    | pair q0 q1 q2 q3 q4 q5 q6 =>
      obtain rfl := Option.some.inj (p1.symm.trans q1)
      exact (p2 q2).elim
    | temp q0 q1 q2 q3 q4 q5 q6 =>
      obtain rfl := Option.some.inj (p1.symm.trans q1)
      obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := p7 q5
      obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := p8 q6
      exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem ExecProbe.live (p : ExecProbe o M A L φ i j J ψ P n)
    (z : A ⊆ L) : A ⊆ J := by
  cases p with
  | merge _ _ _ _ d => exact d.live z
  | left _ w _ | right _ w _ =>
    exact fun _ m => mem_erase.mpr ⟨fun a => w (a ▸ m),z m⟩
  | _ => exact z

theorem ExecProbe.identical (p : ExecProbe o M A L φ i j J ψ P n)
    (q : ExecProbe o M A L φ i j R ξ Q m) (z : A ⊆ L) :
    J = R ∧ ψ = ξ ∧ P = Q ∧ n = m := by
  have u : i ∈ A → i ∈ L := @z i
  have v : j ∈ A → j ∈ L := @z j
  cases p <;> cases q <;> grind only [ExecDuel.same,Arrange.same]

end FastLDMI.Arms.Dag

