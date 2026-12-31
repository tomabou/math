import NR53.TieLabPairStatement

/-! Transfer the explicit execution theorem to every legally paired matrix. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Paired
open Matrix Finset
variable {F : Type} [Field F] [DecidableEq F]
    {r p n W : ℕ} {ε : ℝ}

theorem explicit (h : 0 < ε) (g : Flow.ExplicitGoal F ε) : Statement F ε := by
  obtain ⟨s,C,d,hC,u⟩ := g
  obtain ⟨B,q,ready⟩ := charged_arrange F
  refine ⟨q,s,B,C+4*B,d,by omega,ready,?_⟩
  intro r p n A w π W a x base task copies
  obtain ⟨⟨y,t⟩,⟨e,k,f,o,m⟩,_⟩ := u (arrange x) W (input_bound A w π a)
  have seq := arranged_run q (Flow.materialize s) x (ready x).1 e
  refine ⟨(y,(q.run x).2+t),⟨seq,input_correct A w π y k,
    within_insert (r:=r) (p:=p) h f (ready x).2,?_,?_⟩,
    fun _ l => Prod.ext (Flow.unique l.1 seq).1 (Flow.unique l.1 seq).2⟩
  · unfold task base
    rw [(ready x).1]
    exact o
  unfold task base
  rw [(ready x).1]
  exact congrArg (fun a => (q.run x).2+a) m

end NR53.Paired
