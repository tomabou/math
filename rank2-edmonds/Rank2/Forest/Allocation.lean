import Rank2.Forest.Arrives

/-! One Boolean slot per possible location, plus the end marker.
This linear allocation is reserved once for each nonempty node.
Node processing in the online evaluator is charged against it. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Secant
open Code Run
variable {A : Wire} {K : Type} [Field K] [DecidableEq K]

def allocate (m : ℕ) : Code A A :=
  .keep (.tab fun _ : Fin (m+1) => .flag false) .fst

theorem allocated (h : K → ℕ) (a : A K) (m : ℕ) :
    ((allocate m : Code A A).run h a) = ⟨a,3*(m+1),0⟩ := by
  simp [allocate,Code.run,Run.bind,Run.tab,Run.step,Run.pure,Nat.mul_comm]

theorem earmark {m w v b : ℕ} {g : Gauge K} {a : A K} {I : Type}
    {V : I → Wire} {P : ∀ i, V i K → Prop} {f : Flow A V}
    (hw : 3*(m+1)+w ≤ v) (hf : Arrives g f a P w b) :
    Arrives g (Flow.after (allocate m) f) a P v b := by
  have hs : Meets ((allocate m : Code A A).run (height g) a) a (3*(m+1)) 0 :=
    by rw [allocated]; exact ⟨rfl,le_rfl,le_rfl⟩
  exact (Arrives.after hs hf).weaken hw (Nat.zero_max b).le

end Rank2.Forest.Secant

