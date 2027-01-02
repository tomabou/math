import NR15.Root.HiEdges

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.High
open NR53 Finset
open scoped Classical

namespace Lines
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ} {x : I → Core F}

def bound (x : Core F) := (2 + x.1.1.1 * (6 + 2*x.1.1.2))*logFactor (2*x.1.1.1)

theorem supply (l : ∀ i, (bound (x i):ℝ) ≤ T i) (p : ∀ i, Proper (x i)) :
    ∃ s, (∀ i, Search.Optimal (graph F) (prepare (x i)) (s i)) ∧ Paid F x s T := by
  have y (i : I) : ((x i).1.1.1 : ℝ) + 1 ≤ T i := by
    apply le_trans _ (l i);unfold bound
    push_cast
    apply le_trans _ (le_mul_of_one_le_right (by positivity) (Nat.one_le_cast.mpr (logFactor_pos _)))
    nlinarith [Nat.cast_nonneg (α:=ℝ) (x i).1.1.1,Nat.cast_nonneg (α:=ℝ) (x i).1.1.2]
  have a := Paid.input (F:=F) (a:=x) (T:=T)
  have b : Paid F x (fun i => prepare (x i)) T :=
    a.pair ((a.fst.fst.fst.pair a.fst.snd.fst).seq
      (Chain.paid (fun i => by linarith [y i,Nat.cast_nonneg (α:=ℝ) (x i).1.1.1])
        (fun i => (le_add_of_nonneg_right zero_le_one).trans (y i))))
  obtain ⟨s,v,q⟩ := fast.solve (fun i => ok (p i)) (fun i =>
    (Nat.cast_le.mpr (budget (x i))).trans (l i))
  exact ⟨s,v,b.seq q⟩

end Lines
end NR15.Root.High
