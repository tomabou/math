import NR15.Tier.SliceEqual
/-! Restricting computation changes no output, even when the
terminal solver is specified abstractly as a uniform program. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Deal.Cell
open NR53 SignedTerminal NR15.Digit
variable {F : Type} [Field F] [DecidableEq F] {σ : ℝ}
variable (r : Passes F σ) (s : SignedTerminal.Solver r)

variable (d : Cell F)

theorem local_scene : scene d.reduced.x = scene d.x := by
  unfold scene tone
  rw [d.local_grid,d.local_needle]
  rfl

theorem local_save (p : 0 < rows d.x) (y : Output) : save d.reduced.x y = save d.x y := by
  unfold save edit pack colors
  rw [d.local_scene,d.local_map p]
  rfl

theorem local_job (p : 0 < rows d.x) :
    (d.reduced.job p).input = (d.job p).input := by
  refine Prod.ext (Prod.ext ?_ rfl) d.local_needle
  change Deal.input d.reduced.x = Deal.input d.x
  exact Prod.ext rfl (Prod.ext d.local_grid rfl)

theorem identical {A B : Type} {I : Type*} {a : I → A} {b : I → B}
    {t : I → ℝ} {q : I → ℕ} (h : Paced F a b t q)
    {i j : I} (e : a i = a j) : b i = b j := by
  obtain ⟨f,_,D,l⟩ := h
  have r := (l i 0 (D*q i) (Nat.zero_le _) le_rfl).1
  have u := (l j 0 (D*q j) (Nat.zero_le _) le_rfl).1
  rw [e] at r
  exact r.symm.trans u

theorem local_finish : d.reduced.finish r s = d.finish r s := by
  by_cases p : 0 < rows d.x
  · have v : 0 < rows d.reduced.x := p
    rw [finish,ite_eq_left v,finish,ite_eq_left p,output,dite_eq_left v,output,dite_eq_left p,
      identical s.cost (d.local_job p)]
    exact d.local_save p _
  have v : ¬0 < rows d.reduced.x := p
  rw [finish,ite_eq_right v,finish,ite_eq_right p]
  rfl

theorem paid_sliced (a : 5/4 < σ) :
    Paced F (localRequest (F:=F)) (fun d => d.finish r s)
      (fun d => d.fee r s) (fun d => d.lag r) :=
  (paid_reduced r s a).congr fun d => d.local_finish r s

end NR15.Tier.Deal.Cell

