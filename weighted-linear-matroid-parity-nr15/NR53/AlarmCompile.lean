import NR53.AlarmCharge
import NR53.AlarmStackCost

/-! Compile the four frame operations uniformly for all clients and legal requests. The same code handles the whole execution, independently of the selected pair at each step. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Alarm
open Finset
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {n m k p i j h r s t w c l d : ℕ}
variable {x : I → X} {u : X → Plan} {R : I → Addr → Bool}

attribute [local irreducible] test report point winning discard limit
theorem Reader.compile (y : Reader F x u R T) (l : Fixed F u)
    (s : ∀ i, Sized (u (x i))) (w : ∀ i, Fits (u (x i)) (T i)) :
    ∃ l q g j c₁ c₂ c₃ c₄, ∀ i,
      Steps (F:=F) (u (x i)) (R i) (x i) (T i) l q g j c₁ c₂ c₃ c₄ := by
  obtain ⟨l₀,c₁,a⟩ := end_paid (F:=F) (x:=x) (T:=T) (fun i => (w i).one)
  obtain ⟨q,c₂,b⟩ := checkAt_paid l w
  obtain ⟨g,c₃,c⟩ := nextAt_paid l s w y
  obtain ⟨j,c₄,d⟩ := mergeAt_paid l w
  refine ⟨l₀,q,g,j,c₁,c₂,c₃,c₄,fun i => ⟨(w i).one,?_,?_,?_,?_⟩⟩
  · exact fun z D => a (i,z,D)
  · exact fun z D => b (i,z,D)
  · exact fun z D h => c ⟨(i,z,D),h⟩
  · exact fun z D f => d ((i,z,D),f)

end NR53.Alarm
