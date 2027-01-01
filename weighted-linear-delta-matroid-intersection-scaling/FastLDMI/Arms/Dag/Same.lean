import FastLDMI.Arms.Dag.Archive

open Finset LDMI
namespace FastLDMI.Arms.Dag

variable {I K : Type} [Fintype I] [LinearOrder I] [Field K] [DecidableEq K]
    {o : Order I} {M : I → Symbol I K} {x y : Symbol I K} {φ ψ ξ : I → I}
    {A L J s t u v w R W : Finset I} {P Q : Script I K} {a b i j k l g : I}
    {n m : ℕ}

omit [Fintype I] in
theorem Arrange.same (p : Arrange s i t j u a v b) (q : Arrange s i t j w k R l) :
    u = w ∧ a = k ∧ v = R ∧ b = l := by
  cases p <;> cases q <;> grind

theorem ExecThin.same (p : ExecThin o M A x y L J P n) (q : ExecThin o M A x y L R Q m) :
    J = R ∧ P = Q ∧ n = m := by
  induction p generalizing R Q m <;> cases q <;> grind

theorem ExecThin.live (p : ExecThin o M A x y L J P n) (z : A ⊆ L) : A ⊆ J := by
  induction p with
  | done _ => exact z
  | step e _ ih =>
    have w := (o.high _ _ _).mp e
    exact ih (fun _ m => mem_erase.mpr ⟨fun a => (mem_sdiff.mp w.1).2 (a ▸ m),z m⟩)

theorem ExecDuel.live (p : ExecDuel o M A φ L s i x t j J u a P n) (z : A ⊆ L) :
    A ⊆ J := by
  induction p with
  | dark _ v | outside _ _ _ _ v => exact v.live z
  | leaf => exact z
  | omitZero _ _ _ w _ ih | omitTemp _ _ _ _ w _ ih =>
    exact ih (fun _ m => mem_erase.mpr ⟨fun a => w (a ▸ m),z m⟩)
  | pair _ _ _ _ _ _ _ ih jh | temp _ _ _ _ _ _ _ ih jh => exact jh (ih z)

end FastLDMI.Arms.Dag
