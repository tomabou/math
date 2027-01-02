import NR15.Tier.TlPack
import NR15.Tier.SyCircuit
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Chamber.Vault
open NR53 Front Phys Classical

open NR53.Phys.Uncut NR15.Small.Screen
variable {F : Type} [Field F] [DecidableEq F] {n a k : ℕ}
  {x : Library F} {z : Cabinet F} {v : Dual.View F}
variable {I : Type*} {T : I → ℝ}
set_option maxHeartbeats 900000

theorem scheduled_eq (u : NR15.Petal.Moment F) :
    NR15.Petal.scheduled u ↔ u.2.2.2 ≠ 0 ∧ 0 ≤ u.2.2.1 ∧ u.2.2.1.toNat % 2 = 0 := by
  rw [NR15.Petal.scheduled]
  exact and_congr_right fun _ => and_congr_right fun _ => by omega

theorem fixed_header :
    Fixed F (fun p : Library F × ℕ => header (shelf p.1) (stack p.1 p.2)) := by
  unfold header top read Spine.row Spine.totals NR15.Petal.payment NR15.Petal.used NR15.Petal.signal
  simp only [scheduled_eq]
  wireStep

theorem fixed_fresh :
    Fixed F (fun p : (Library F × Mem (Pile F)) × ℕ =>
      fresh (stack p.1.1 p.2) (p.1.2 p.2)) := by wireStep

theorem show_cost (l : I → Library F) (b : Budget T)
    (u : ∀ i, (extent (l i) : ℝ) ≤ T i) :
    Paid F l (fun i => showAll (l i)) T :=
  (show Fixed F (@extent F) from Fixed.var.fst.fst).payTab
    (show Fixed F (fun _ : Library F => blankPile F) by wireStep) fixed_header l b u

theorem renew_cost (l : I → Library F × Mem (Pile F)) (b : Budget T)
    (u : ∀ i, (extent (l i).1 : ℝ) ≤ T i) :
    Paid F l (fun i => renewed (l i).1 (l i).2) T := by
  have d : Fixed F (fun p : Library F × Mem (Pile F) => extent p.1) := by wireStep
  have r : Fixed F (fun p : Library F × Mem (Pile F) =>
      ((extent p.1,rows p.1,rounds p.1+1),later p.1 (fun _ => 0))) := by wireStep
  have t := d.payTab (show Fixed F (fun _ : Library F × Mem (Pile F) => reset F) by wireStep)
    fixed_fresh l b u
  exact (r.fst.paid l b).pair ((r.snd.paid l b).pair t)

end NR15.Chamber.Vault

