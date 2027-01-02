import NR15.Tier.DecodeBatch
/-! The terminal capsule has the same physical support dimensions
as the initial cabinet. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Study.Witness.Endpoint
open NR53 NR53.Phys NR53.Skew NR53.Front Finset Classical Matrix
open NR53.Branched NR15.Digit NR53.Phase NR53.Wedge NR53.Wedge.Recover
open NR15.Root.Tags NR15.Flag.Ordered NR15.Root.DNS.Spine NR15.Run
open NR15.Root.Flag (Sequence LexNormal)
variable {F : Type} [Field F] [DecidableEq F] {t : Stage F} {x : Digit.Frame F}
  {b : Witness t x} {a : Mem F} {e : b.Endpoint a}
variable {d : Family e}
  (v : Crown.Valid d e.d.R (arrival t x a) e.Q)
  (r : e.Registered)
  {A : Sequence (Crown.Cells d) F}
  {ι : Crown.Cells d → ℕ} {B : Crown.Output F}
  (s₀ : Crown.Stored d e.d.R (arrival t x a) ι B)
  {N : ℕ} {Z₀ : ℝ}
local notation "χ" => Crown.ink d e.d.R (Front.paint b.n (Prod.fst (Prod.fst (arrival t x a))))

def budget (t : Stage F) (Z₀ : ℝ) :=
  3 * ((span t:ℝ) + 1) * ((rank t:ℝ) + 1) * Z₀

theorem budget_one (t : Stage F) (w : 1 ≤ Z₀) : 1 ≤ budget t Z₀ := by
  apply one_le_mul_of_one_le_of_one_le _ w
  apply one_le_mul_of_one_le_of_one_le _ (le_add_of_nonneg_left (by positivity))
  exact one_le_mul_of_one_le_of_one_le (by norm_num) (le_add_of_nonneg_left (by positivity))

include v r

theorem counts : Fintype.card (Crown.Cells d) ≤ span t ∧
    #(dark χ univ) ≤ 2*t.rows := by
  have a₀ : Digit.width x = b.n := b.q.filed.length
  have u := b.cert.openFrame.span
  have y : (arrival t x a).1.1.1.1.1.2 = Digit.height x :=
    congrArg Prod.snd (Window.final_dims (clock t x a))
  refine ⟨(Crown.size v r).trans_le ?_,
    (Crown.black v r).trans (y.trans_le b.cert.openFrame.rows)⟩
  unfold span
  change Digit.width x ≤ 2*(t.pairs+t.rows) at u
  omega

theorem bill (w : 1 ≤ Z₀) : OA.fee χ Z₀ ≤ budget t Z₀ := by
  have u := counts v r
  have y : #(dark χ univ) ≤ rank t := u.2.trans (by unfold rank;omega)
  have h := u.1
  simp only [OA.fee,OA.localBill,budget,mul_assoc]
  gcongr

theorem length (m : LinearIndependent F (TF.emitted A)) : A.length ≤ span t := by
  have y := m.fintype_card_le_finrank
  rw [Fintype.card_fin,Module.finrank_pi] at y
  exact y.trans (counts v r).1

omit v r in
theorem amount (l : N ≤ span t) (w : 1 ≤ Z₀) :
    (N:ℝ) * (3 * (↑(2*t.rows+2):ℝ) + 1) ≤ budget t Z₀ := by
  have u : (2*t.rows+2:ℕ) ≤ rank t := by have := t.bounds; unfold rank;omega
  apply le_trans _ (le_mul_of_one_le_right (by positivity) w)
  rw [mul_right_comm, mul_assoc]
  have o := Nat.cast_le (α:=ℝ) |>.mpr u
  nlinarith [Nat.cast_le (α:=ℝ) |>.mpr l,
    mul_le_mul (Nat.cast_le (α:=ℝ) |>.mpr l) o (by positivity) (by positivity)]

end NR15.Tier.Study.Witness.Endpoint
