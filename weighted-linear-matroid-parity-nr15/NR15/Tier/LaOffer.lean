import NR53.WideLabLedgerSelected
import NR15.Tier.KiRoot
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge.Spin.Deferred.Thaw
open Matrix Finset Module Skew Substitute Substitute.Pool
variable {F : Type} [Field F] {N m i j k : ℕ}
  {a b : Fin N} {L S : Set (Fin N)} {p s : Fin N → ℤ}
  {M : (Fin N → F) ≃ₗ[F] (Fin N → F)} {A : Form F (Fin N → F)}
  {G : Ext F (Fin N → F) ≃ₗ[F] Ext F (Fin N → F)}
  {v z : Mem F} {l : ℤ} {P : Recover.Tagged F (Fin N) (Fin m)}
open NR53.Recovery
variable [DecidableEq F] {δ : ℝ} {solver : Book.Solver F} {C : ℕ} {R : Region}

open CutInput
variable {y : CutInput F}

structure Issued (y : CutInput F) (P : Recover.Tagged F (Fin N) (Fin m)) (R : Region)
    (L S : Set (Fin N)) (p s : Fin N → ℤ) (a b : Fin N) (l : ℤ)
    (M : (Fin N → F) ≃ₗ[F] (Fin N → F)) (A : Form F (Fin N → F))
    (G : Ext F (Fin N → F) ≃ₗ[F] Ext F (Fin N → F)) : Prop where
  compact : Compact L S p s a b M A G
  stored : y.1.1.Represents L S (switch a p) M
  pin : y.1.2 = a.val
  empty : P ∅ 0 0 1 1
  stars : Realizes (stretch p a l) s (Recover.forget P) (stars F a L)
  count : Recovery.Labels.count (y.2,fun _ => (0:F)) = m
  pages : ∀ (u : Mem F) w d, Recover.Query (stretch p a l) s a L w d (atN N u) →
    Book.Double.Serves (y.2,u) R (Book.responseTo P a u)


theorem Issued.query (r : Issued y P R L S p s a b l M A G)
    (t : band L (switch a p) (switch a s) b (atN N z))
    (u : atN N z ≠ 0) (e : y.requires (y.1.1.back z) = true) :
    Recover.Query (stretch p a l) s a L (switch a p b-l) (switch a s b)
      (atN N (y.1.1.back z)) := by
  rw [r.stored.back_eq]
  apply r.compact.query l t u
  rw [← r.stored.back_eq]
  rw [requires,r.pin] at e
  exact of_decide_eq_true e

theorem Issued.solved (r : Issued y P R L S p s a b l M A G)
    (h : Book.Double.Solves δ solver C)
    (t : band L (switch a p) (switch a s) b (atN N z))
    (u : atN N z ≠ 0) (e : y.requires (y.1.1.back z) = true) :
    let o := solver.run (y.2,y.1.1.back z)
    Book.responseTo P a (y.1.1.back z) o.1 ∧ (o.2:ℝ) ≤ C * Book.Double.bill (9/4+δ) R m o.1 := by
  have d := h _ _ _ (r.pages _ _ _ (r.query t u e))
  have f : Recovery.Labels.count (y.2,y.1.1.back z) = m := r.count
  rw [f] at d
  exact d


theorem Issued.answer (r : Issued y P R L S p s a b l M A G)
    (h : Book.Double.Solves δ solver C)
    (t : band L (switch a p) (switch a s) b (atN N z))
    (u : atN N z ≠ 0) :
    let v := y.reply solver z
    v.1 = 0 ∧ band L (switch a p) (switch a s) b (atN N v.2.1) ∧
      Delivered (sent P p s a b M A G (Pool.chosen m v.2.2)) b (atN N v.2.1) ∧
      atN N z ⬝ᵥ atN N v.2.1 ≠ 0 := by
  refine ⟨rfl,?_⟩
  by_cases e : y.requires (y.1.1.back z) = true
  · have v := (r.solved h t u e).1
    have q := r.query t u e
    unfold Book.responseTo at v
    have w := v.named r.stars q
    have g := v.unit
    rw [r.stored.back_eq] at g
    have a₀ : incoming M (switch a p) (atN N z) a = 0 := by
      rw [← r.stored.back_eq]
      exact q.zero
    simp only [reply,chooseOld,ite_eq_left e,transmit,r.pin,r.stored.forward_eq,
      insert_clear _ _ _ v.clear]
    exact r.compact.picked_offer a₀ w g
  have a₀ : incoming M (switch a p) (atN N z) a ≠ 0 := by
    rw [← r.stored.back_eq]
    simpa [requires,r.pin,atN] using e
  have m₀ : atN N (store (fun _ => (0:F)) a.val 1) = axis F a := by
    have k := insert_clear (fun _ => 0) a (1:F) rfl
    rw [k,carried,one_smul,show atN N (fun _ => (0:F)) = 0 from rfl,add_zero]
  simp only [reply,chooseOld,ite_eq_right e,transmit,Pool.empty,
    r.pin,r.stored.forward_eq,m₀]
  exact r.compact.empty_offer l t (P:=P (Pool.chosen m noneChosen))
    (by rw [show Pool.chosen m noneChosen = ∅ from Pool.chosen_empty];exact r.empty) a₀



theorem Issued.fits (r : Issued y P R L S p s a b l M A G)
    (h : Book.Double.Solves δ solver C) (e : 0 < δ)
    (t : band L (switch a p) (switch a s) b (atN N z))
    (u : atN N z ≠ 0) {w : ℝ} {W : ℕ}
    (b₀ : y.1.1.charge + Mid.balance (9/4+δ) R ≤ w)
    (g : 64*R.N ≤ W) :
    Fits solver C y z (w + Recovery.Upper.stake (9/4+δ) W
      (Pool.chosen m (y.reply solver z).2.2).card) := by
  have a₀ : 2 < 9/4+δ := by linarith
  have nn := Recovery.Upper.unitFee_nn a₀
  constructor
  · refine le_trans (le_trans ?_ b₀) (le_add_of_nonneg_right
      (mul_nonneg (mul_nonneg nn (Nat.cast_nonneg _)) (excess_nn ..)))
    exact le_add_of_nonneg_right (sum_nonneg (fun _ _ => Mid.allot_nn a₀ _ _ _ _))
  intro r₀
  have v := (r.solved h t u r₀).2
  apply v.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply add_le_add ((le_add_of_nonneg_left (zero_le_one.trans y.1.1.one)).trans b₀)
  simp only [reply,chooseOld,ite_eq_left r₀,transmit]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr g) nn)
    (excess_nn ..)

end NR53.Wedge.Spin.Deferred.Thaw

