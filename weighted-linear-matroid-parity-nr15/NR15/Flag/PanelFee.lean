import NR15.Flag.Panel

/-! All modes use one common fee. No ordering information enters
the fee, and the program does not read the proof-only parameters. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Replay
open NR53 NR15.Run Roster Finset Lane
variable {F : Type} [Field F] [DecidableEq F]
    {m n i j k l t L c p : ℕ}
    {δ : ℝ} {ι : Type*} {T : ι → ℝ}


def charge (δ : ℝ) (x : Input F) (n c p : ℕ) := bill δ (ordered x 1) n c p

namespace Valid
variable {x : Input F} (u : Valid x n c p)
include u

theorem floor : 1 ≤ charge δ x n c p := (u.ord _ one_pos).floor
theorem area (d : 0 < δ) : (cols x.1:ℝ)*rows x.1 ≤ charge δ x n c p :=
  (u.ord _ one_pos).area d

theorem dimensions (d : 0 < δ) : (rows x.1:ℝ) ≤ charge δ x n c p ∧
    (cols x.1:ℝ) ≤ charge δ x n c p ∧
    (rows x.1:ℝ) * cols x.1 ≤ charge δ x n c p := by
  have p := (u.ord _ one_pos).plan
  have r : 1 ≤ (rows x.1:ℝ) := Nat.one_le_cast.mpr p.yPos
  have c : 1 ≤ (cols x.1:ℝ) := Nat.one_le_cast.mpr p.xPos
  exact ⟨(le_mul_of_one_le_left (Nat.cast_nonneg _) c).trans (u.area d),
    (le_mul_of_one_le_right (Nat.cast_nonneg _) r).trans (u.area d),
    (mul_comm ..).le.trans (u.area d)⟩

theorem price_eq : bill δ (priced x k) n c p = charge δ x n c p := by
  unfold charge Lane.bill Assembly.fee Assembly.setup Assembly.cells Assembly.side
  simp only [Assembly.rows,Assembly.cols,Assembly.stages,problem,priced,ordered,rows,Lane.cols,len,Assembly.scale,cap,u.equal]

end Valid

variable {x : ι → Input F} {n c p k : ι → ℕ}
    (d : 0 < δ) (u : ∀ i, Valid (x i) (n i) (c i) (p i))
include d u

theorem paid_price (e : ∀ i, k i ≠ 0) :
    Paid F (fun i => (x i,k i)) (fun i => result (priced (x i) (k i)))
      (fun i => charge δ (x i) (n i) (c i) (p i)) :=
  ((show Fixed F (fun z : Input F × ℕ => priced z.1 z.2) by circuit).paid _
    (fun i => (u i).floor)).seq
    ((Permit.paid_result d n c p (a:=fun i => priced (x i) (k i))
      (fun i => (u i).fee _ (e i))).mono (fun i => (u i).price_eq.le))

theorem paid_order (e : ∀ i, 0 < k i) :
    Paid F (fun i => (x i,k i)) (fun i => result (ordered (x i) (k i)))
      (fun i => charge δ (x i) (n i) (c i) (p i)) :=
  ((show Fixed F (fun z : Input F × ℕ => ordered z.1 z.2) by circuit).paid _
    (fun i => (u i).floor)).seq
    (Permit.paid_result d n c p (a:=fun i => ordered (x i) (k i))
      (fun i => (u i).ord _ (e i)))

end NR15.Flag.Replay
