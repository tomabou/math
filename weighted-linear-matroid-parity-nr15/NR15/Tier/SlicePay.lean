import NR15.Tier.SliceFee
/-! A local job begins with a directory and a shared packet of
unsolved rectangles. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Deal.Cell
open NR53 SignedTerminal NR15.Digit
variable {F : Type} [Field F] [DecidableEq F] {σ : ℝ}
variable (r : Passes F σ) (s : SignedTerminal.Solver r)

theorem paid_ticket {I : Type*} (x : I → Hand F) (M : I → Wire.GridOp.Rects F)
    {T : I → ℝ} (u : ∀ i, yard (x i) ≤ T i) (h : ∀ i, ((file (x i)).1:ℝ) ≤ T i) :
    Paid F (fun i => (x i,M i)) (fun i => ticket (x i) (M i)) T := by
  have b := (yard_budget x).grow u
  have z := Paid.input (F:=F) (a:=fun i => (x i,M i)) (T:=T)
  have f := Fixed.payTab fixed_twice (Fixed.num 0)
    (show Fixed F (fun z : Hand F × ℕ => axisAt z.1 z.2) by circuit) x b
    (fun d => (yard_line (x d)).trans (u d))
  have g := Fixed.enumerate (show Fixed F (fun z : Hand F => (file z).1) by circuit)
    (show Fixed F (fun z : Hand F × ℕ => owns z.1 z.2) by circuit) x b
    h
  have a := fixed_rows.paid x b
  have m := fixed_twice.paid x b
  exact (z.fst.seq (a.pair (g.fst.pair m))).pair ((z.fst.seq (g.snd.pair f)).pair z.snd)

theorem paid_skeleton :
    Paid F (localRequest (F:=F)) localTicket (fun d => d.fee r s) := by
  let x := fun d : Cell F => skeleton d.x
  let M := fun d : Cell F => (Wire.Reader.prepare (file d.x)).2
  have a (d : Cell F) : yard (x d) ≤ d.fee r s := by
    change yard d.x ≤ branchFee σ r.degree s.degree d.x
    exact yard_branch _ _ _
  have l (d : Cell F) : ((file (x d)).1:ℝ) ≤ d.fee r s := by
    change ((file d.x).1:ℝ) ≤ branchFee σ r.degree s.degree d.x
    exact file_branch _ _ _
  exact (paid_ticket x M a l).congr (fun _ => rfl)

theorem paid_local :
    Paid F (localRequest (F:=F)) (fun d => d.reduced.x)
      (fun d => d.fee r s) := by
  let T := fun d : Cell F => d.fee r s
  have b : Budget T := fun d => d.initial r s
  have z := Paid.input (F:=F) (a:=localRequest (F:=F)) (T:=T)
  have e := paid_skeleton r s
  have u (d : Cell F) : yard d.x ≤ d.fee r s := yard_branch _ _ _
  have y := e.seq ((Wire.Partial.paid localTicket (fun d => d.site.slots_positive)).mono
    (fun d => d.local_cost.trans (u d)))
  exact (z.fst.pair y).thenFixed
    (show Fixed F (fun z : Hand F × Grid F × Grid F => changeGrid z.1 z.2) by circuit) b

theorem paid_reduced (a : 5/4 < σ) :
    Paced F (localRequest (F:=F)) (fun d => d.reduced.finish r s)
      (fun d => d.fee r s) (fun d => d.lag r) :=
  ((paid_local r s).paced _).seq ((paid r s a).pull reduced)

end NR15.Tier.Deal.Cell

