import NR15.Tier.ToStore
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Chamber.Desk
open NR53 Front Classical NR15.Petal
variable {F : Type} [Field F] [DecidableEq F] {i j k n t m cap goal : ℕ}
  {z : Agenda F} {s : Series F} {cards : Fin n → Agenda F}
  {pairs : Fin n → Fin n × Fin n}
  {I : Type*} {T : I → ℝ}
set_option maxHeartbeats 800000
open Vault
variable {S : Table F}
set_option maxRecDepth 4000

theorem pay_renew (v : I → Work F)
    (p : ∀ i, (times (v i)).1 ≤ 2*extent (bookLib (v i))) :
    Paid F v (fun i => renew (v i)) (fun i => bill (extent (bookLib (v i)))) := by
  let n := fun i => extent (bookLib (v i))
  let T := fun i => bill (n i)
  let U := fun i => (logFactor (times (v i)).1:ℝ)
  have b : Budget T := fun _ => bill_pos _
  have h : Budget U := fun _ => Nat.one_le_cast.mpr (logFactor_pos _)
  have c : Fixed F (fun w : Work F => extent (bookLib w)) := by wireStep
  have g : Fixed F (fun _ : Work F => Vault.reset F) := by wireStep
  have z : Fixed F (fun w : Work F =>
      ((extent (bookLib w),rows (bookLib w),rounds (bookLib w)+1),
        later (bookLib w) (times w).2)) := by wireStep
  refine (z.fst.paid v b).pair ((z.snd.paid v b).pair
    (Paid.tabulate (n:=n) b h 1 ?_ (c.paid v b) (g.paid v b) (pay_visit _)))
  intro i
  rw [Nat.cast_one,one_mul]
  apply mul_le_mul _ _ (le_trans zero_le_one (h _)) (Nat.cast_nonneg _)
  · exact Nat.cast_le.mpr (by omega)
  exact (Nat.cast_le.mpr (logFactor_mono (p i))).trans (le_add_of_nonneg_right zero_le_one)

end NR15.Chamber.Desk

