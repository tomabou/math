import NR15.Tier.CellFee
/-! The weighted-tier computation for one component, including the
positive and rank-zero paths. Recursive delay is inherited from
the ordinary digit stages. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Deal.Cell
open NR53 SignedTerminal NR15.Digit
variable {F : Type} [Field F] [DecidableEq F] {σ : ℝ}
  (r : Passes F σ) (s : SignedTerminal.Solver r)
  {I : Type*} (d : I → Cell F) (p : ∀ i, 0 < rows (d i).x) (a : 5/4 < σ)
include p a

theorem trial_paid :
    Paced F (fun i => (d i).x) (fun i => ((d i).job (p i)).input)
      (fun i => (d i).fee r s) (fun i => (d i).lag r) := by
  let x := fun i => (d i).x
  let v := fun i => (d i).repaired.prepare (p i)
  let T := fun i => (d i).fee r s
  let D := fun i => (d i).lag r
  have e (i) : yard (x i) ≤ T i := yard_branch _ _ _
  have g (i) := sizes (σ:=σ) (p i) r.degree s.degree
  have z := paid_data x e (fun i => file_branch _ _ _)
  have b := z.seq (((Sector.Prepared.pay (F:=F) a).pull v).mono fun i => (g i).1)
  exact (b.paced D).pair (((paid_needle x).mono e).paced _)

theorem odd_paid :
    Paced F (fun i => (d i).x) (fun i => (d i).output r s)
      (fun i => (d i).fee r s) (fun i => (d i).lag r) := by
  have v := s.cost.pull (fun i => (d i).job (p i))
  exact ((trial_paid r s d p a).seq
    (v.mono (fun i => (sizes (p i) _ _).2.2))).congr (fun i => by
      rw [Cell.output,dite_eq_left (p i)])

theorem nonempty :
    Paced F (fun i => (d i).x) (fun i => (d i).finish r s)
      (fun i => (d i).fee r s) (fun i => (d i).lag r) := by
  let y := fun i => (d i).output r s
  have t (i) : Profile (d i).x (d i).Z (y i) := by
    dsimp only [y]
    rw [output,dite_eq_left (p i)]
    exact ((d i).produced r (p i) _ (s.spec ((d i).job (p i)))).2
  have z := paid_save (fun i => (d i).x) y (fun i => (d i).Z)
    t (fun i => ((d i).proof r s).validList)
    (fun i => (d i).cap.trans (rack_bound _))
  exact ((Paced.input.pair (odd_paid r s d p a)).thenPaid
    (z.mono (fun i => expense_le _ _ _))).congr (fun i => by rw [finish,ite_eq_left (p i)])

omit p in
theorem paid :
    Paced F (x (F:=F)) (fun d => d.finish r s)
      (fun d => d.fee r s) (fun d => d.lag r) := by
  let T := fun d : Cell F => d.fee r s
  let D := fun d : Cell F => d.lag r
  have b : Budget T := fun d => d.initial r s
  have t := (show Fixed F (fun z : Hand F => decide (0 < rows z)) by circuit).paid x b
  let test := fun d : Cell F => decide (0 < rows d.x)
  have w : Paced F (x (F:=F))
      (fun d => if test d then d.finish r s else smallSave d.x) T D := by
    apply Paced.choose b (t.paced D)
    · let E := {d : Cell F // test d = true}
      let f : E → Cell F := Subtype.val
      have u (j : E) : 0 < rows (f j).x := of_decide_eq_true j.property
      exact nonempty r s f u a
    let E := {d : Cell F // test d = false}
    have u (j : E) : rows j.val.x = 0 := Nat.eq_zero_of_not_pos (of_decide_eq_false j.property)
    exact ((paid_small (fun j : E => j.val.x) (fun j => (j.val.basic (u j)).validList)).mono
      (fun _ => yard_branch _ _ _)).paced _
  apply w.congr
  intro z
  by_cases k : 0 < rows z.x
  · exact ite_eq_left (decide_eq_true k)
  rw [ite_eq_right (show test z ≠ true from mt of_decide_eq_true k),finish,ite_eq_right k]

end NR15.Tier.Deal.Cell
