import NR53.LookRank

/-! Absolute frame counts on ordinary moves, charged by the
integer width actually spent at the current axis. -/
set_option autoImplicit false
noncomputable section
namespace NR15.Flag
open NR53 NR53.Wedge NR53.Front NR53.Skew Finset
variable {F : Type} [Field F] [DecidableEq F] {n : ℕ}
  {U H : Type} [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin n)}
  {x y : Cabinet F}

theorem walk_depth (m : Walk R x P y) (i : Fin n) :
    (piles n y i).2.1 ≤ (piles n x i).2.1 + leftTime x := by
  induction m with
  | stop _ _ => exact Nat.le_add_right _ _
  | @step _ _ _ _ _ x z _ w _ ih =>
    have c := (w.charge i).1
    rw [Look.spent] at ih
    have l := w.pos
    have t := w.le
    omega

theorem walk_height (m : Walk R x P y) :
    heightSum y ≤ heightSum x + n * leftTime x := by
  have k : x.1.1.1.1.1.1 = n := by
    cases m with
    | stop a _ => exact a.root.data.length
    | step w _ => exact w.state.root.data.length
  rw [heightSum,heightSum,m.finished.2.2,k]
  have e := sum_le_sum (s:=univ) fun i _ => walk_depth m i
  rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at e
  exact e

end NR15.Flag
