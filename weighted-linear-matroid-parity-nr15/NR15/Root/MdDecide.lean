import NR15.Root.MdQueryPay
import NR15.Flag.ArcBill
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Rank
open NR53 NR53.Nested NR53.Wedge NR53.Wedge.Spin NR53.Wedge.Spin.Deferred.Ledger
open NR53.Wedge.Spin.Deferred.Ledger.Masks
open NR53.Phys NR53.Repair NR53.Repair.Actual NR53.Postorder
open Matrix Finset NR15.Run
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
  {n d N H Q b a M t u k q r : ℕ} {A : Assay F} {c : Duo F}
  {ι : Type*} {S : ι → ℝ} {δ : ℝ} {D : ℕ}
  {N₀ H₀ M₀ D₀ d₀ : ι → ℕ} {e : Fin n ↪ Fin d}


theorem canvas_restrict (v : A.Ready e) :
    A.restrict (Canvas.masked A.query) = A.result := by
  unfold Assay.result Assay.restrict
  funext k
  by_cases p : k < A.count
  · rw [tab_in _ _ p,tab_in _ _ p]
    funext i
    by_cases u : i < A.width
    · rw [tab_in _ _ u,tab_in _ _ u]
      let j : Fin n := ⟨_,u.trans_eq v.current⟩
      by_cases z : A.zone k i = true
      · have u₁ : (e j).val < A.size := (e j).isLt.trans_eq v.extended.symm
        have y : A.land k (e j).val = true :=
          (reused_in A.zone p u₁).mpr (by rw [v.backwards];exact ⟨u,z⟩)
        rw [ite_eq_left z,ite_eq_left z,show A.dst i = _ from v.forward j,
          Canvas.masked,rectangle_in _ (show k < A.query.1.count from p) (show (e j).val < A.query.1.width from u₁)]
        exact ite_eq_left y
      rw [ite_eq_right z,ite_eq_right z]
    rw [tab_out _ _ (le_of_not_gt u),tab_out _ _ (le_of_not_gt u)]
  rw [tab_out _ _ (le_of_not_gt p),tab_out _ _ (le_of_not_gt p)]

def price (δ : ℝ) (N H M d : ℕ) :=
  ((H*H : ℕ):ℝ)*N + Canvas.Arc.bill δ N H d +
  (if 2*(M*M) ≤ H then 0 else
    WideChoice.tariff (9/4+δ) (H*H) N * ((logFactor N:ℝ)+1))

structure Admissible (A : Assay F) (N H M d : ℕ) : Prop where
  ready : A.Accepted
  size : Canvas.Size A.batch N H H
  short : 2*(M*M) ≤ H → Canvas.Short A.batch H
  count : #A.batch.live ≤ d

namespace Admissible
variable (v : Admissible A N H M d)
include v

theorem area : work A.count A.size ≤ ((H*H : ℕ):ℝ)*N := by
  have b : A.batch.overhead ≤ ((H*H : ℕ):ℝ)*N := by
    rw [Nat.cast_mul];exact v.size.area
  refine le_trans ?_ b
  change work A.count A.size ≤ ((A.count:ℝ)+1)*(A.size+A.count+1)
  unfold work;gcongr
  exact le_add_of_nonneg_right (Nat.cast_nonneg _)

theorem invoice (w : 0 < δ) :
    Canvas.Arc.invoice (9/4+δ) A.batch H ≤ Canvas.Arc.bill δ N H d :=
  Canvas.Arc.control v.size v.count w

theorem wild (e : 0 < δ) :
    A.batch.bill (9/4+δ) ≤
      WideChoice.tariff (9/4+δ) (H*H) N * ((logFactor N:ℝ)+1) := by
  have f : A.batch.width ≤ N := by
    have h := v.size.breadth
    unfold Grove.breadth at h
    omega
  exact mul_le_mul (WideChoice.increase (by linarith : (2:ℝ) ≤ 9/4+δ)
    v.size.mass v.size.breadth)
    (add_le_add_left (Nat.cast_le.mpr (logFactor_mono f)) _)
    (by positivity) (WideChoice.nonneg ..)

end Admissible

theorem base (δ : ℝ) (N H M d : ℕ) :
    ((H*H : ℕ):ℝ)*N ≤ price δ N H M d ∧ Canvas.Arc.bill δ N H d ≤ price δ N H M d := by
  have u : 0 ≤ Canvas.Arc.bill δ N H d := by unfold Canvas.Arc.bill;positivity
  unfold price
  have p := WideChoice.nonneg (9/4+δ) (H*H) N
  split <;> constructor <;> linarith [show 0 ≤ ((H*H : ℕ):ℝ)*N by positivity,
    show 0 ≤ WideChoice.tariff (9/4+δ) (H*H) N * ((logFactor N:ℝ)+1) by positivity]

theorem paid (h : 0 < δ) (a : ι → Assay F)
    (v : ∀ i, Admissible (a i) (N₀ i) (H₀ i) (M₀ i) (d₀ i)) :
    Paid F (fun i => (a i,H₀ i,M₀ i))
      (fun i => (a i).result) (fun i => price δ (N₀ i) (H₀ i) (M₀ i) (d₀ i)) := by
  let A := fun i => (a i,H₀ i,M₀ i)
  let T := fun i => price δ (N₀ i) (H₀ i) (M₀ i) (d₀ i)
  have w (i) : work (a i).count (a i).size ≤ T i :=
    (v i).area.trans (base ..).1
  have p : Budget T := fun i => (work_budget ..).trans (w i)
  have f : Fixed F (fun x : ℕ × ℕ => decide (2*(x.2*x.2) ≤ x.1)) := by circuit
  let u := fun i => decide (2*(M₀ i*M₀ i) ≤ H₀ i)
  have r : Paid F A A T := Paid.input
  apply Paid.split (p:=u) p (r.snd.thenFixed f p)
  · let J := {i // u i = true}
    let z := fun i : J => a i.val
    have c := fun i : J => (v i.val).short (of_decide_eq_true i.property)
    have r := (Assay.paid_query z).mono (fun i => w i.val)
    have s := r.seq ((Canvas.Arc.paid_masked (square_product F δ h)
      (by linarith) _ c).mono
      (U:=fun i : J => T i.val) (fun i => ((v i.val).invoice h).trans (base ..).2))
    have b : Paid F z z (fun i => T i.val) := Paid.input
    have k := (b.pair s).seq ((Assay.paid_restrict _).mono (fun i => by
      obtain ⟨_,_,_,q⟩ := (v i.val).ready
      apply le_trans _ (w i.val)
      exact mul_le_mul_of_nonneg_left (add_le_add (Nat.cast_le.mpr q.small) le_rfl) (by positivity)))
    exact Paid.input.fst.seq (k.congr (fun i => by
      obtain ⟨_,_,_,q⟩ := (v i.val).ready
      exact canvas_restrict q))
  let J := {i // u i ≠ true}
  exact Paid.input.fst.seq (Assay.paid (square_product F δ h) (by linarith)
    (fun i : J => a i.val) (fun i => (v i.val).ready) (fun i => by
      have q := (v i.val).wild h
      have d : ¬2*(M₀ i.val*M₀ i.val) ≤ H₀ i.val := fun x => i.property (decide_eq_true x)
      change _ ≤ price δ (N₀ i.val) (H₀ i.val) (M₀ i.val) (d₀ i.val)
      rw [price,ite_eq_right d]
      exact q.trans (le_add_of_nonneg_left (by unfold Canvas.Arc.bill;positivity))))

structure Funded (c : Duo F) (N H M d : ℕ) : Prop where
  left : Admissible (c.2.2.1.assay c.1) N H M d
  right : Admissible (c.2.2.2.assay c.1) N H M d
  cost : charge c.1 ≤ ((H*H:ℕ):ℝ)*N

theorem counted (h : 0 < δ) (a : ι → Duo F)
    (v : ∀ i, Funded (a i) (N₀ i) (H₀ i) (M₀ i) (d₀ i)) :
    Paid F (fun i => (a i,H₀ i,M₀ i))
      (fun i => (a i).output) (fun i => price δ (N₀ i) (H₀ i) (M₀ i) (d₀ i)) := by
  let A := fun i => (a i,H₀ i,M₀ i)
  let T := fun i => price δ (N₀ i) (H₀ i) (M₀ i) (d₀ i)
  have l (i) : charge (a i).1 ≤ T i := (v i).cost.trans (base ..).1
  have b : Budget T := fun i => (charge_pos _).trans (l i)
  have c (i) : ((a i).1.plan.1:ℝ) ≤ T i := by
    have g := l i
    unfold charge at g
    linarith [show (0:ℝ) ≤ (a i).1.count+(a i).1.total by positivity]
  have x : Paid F A A T := Paid.input
  have e := x.fst
  have p := (e.snd.snd.fst.pair e.fst).seq (Call.paid_assay _ b l)
  have q := (e.snd.snd.snd.pair e.fst).seq (Call.paid_assay _ b l)
  have u := (p.pair x.snd).seq (paid h _ (fun i => (v i).left))
  have w := (q.pair x.snd).seq (paid h _ (fun i => (v i).right))
  exact ((e.fst.snd.fst.pair e.snd.fst).pair (u.pair w)).seq (paid_mix _ b c)


end NR15.Root.Rank

