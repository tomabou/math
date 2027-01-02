import NR15.Port.ReadIdle
import NR15.Port.TagPay
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Port

open NR53 NR53.Branched NR53.Branched.Restart NR53.Branched.UpperFile
open NR53.Phys NR53.Phys.Reader.Collect.Balance NR53.Front
open NR53.Postorder NR53.Postorder.Split NR53.Postorder.Split.Pages
open NR53.Postorder.Split.Pages.Compressed
open NR15.Tier.Study (span radius)
open NR15.Digit NR15.Flag NR15.Flag.Renew Finset
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {δ : ℝ}
  {t : Stage F} {x : Digit.Frame F} {n p h m d j k b N H : ℕ}
  {T : I → Stage F} {X : I → Digit.Frame F} {U : I → ℝ}

theorem paid_issue (p : 0 < δ) (c : ∀ i, Polished (T i) (X i))
    (h : ∀ i, Renew.time δ (T i) (X i) ≤ U i)
    (l : ∀ i, (span (T i):ℝ) ≤ U i)
    (k : ∀ i, 2*((T i).rows:ℝ)*(span (T i)) ≤ U i) :
    Paid F (fun i => (T i).record (X i)) (fun i => issue (T i) (X i)) U := by
  let R := fun i => (T i).record (X i)
  have z := Paid.input (F:=F) (a:=R) (T:=U)
  let y := fun i => labelsFor (T i) (X i)
  let a := z.snd.fst.snd.snd
  have b : Budget U := fun i => ((c i).toState.stay.one p).trans (h i)
  have dim (i) : Digit.width (X i) ≤ span (T i) := by
    have v : Digit.width (X i) ≤ 2*((T i).pairs + (T i).rows) := (c i).stored.span
    unfold Tier.Study.span
    omega
  have w (i) : (Digit.width (X i):ℝ) ≤ U i := (Nat.cast_le.mpr (dim i)).trans (l i)
  have r : Room y U := by
    refine ⟨b,w,fun i => ?_,fun i => ?_⟩
    · apply le_trans _ (l i)
      exact Nat.cast_le.mpr (show (T i).pairs ≤ span (T i) by unfold Tier.Study.span;omega)
    · apply le_trans _ (l i)
      exact Nat.cast_le.mpr (show (T i).rows ≤ span (T i) by unfold Tier.Study.span;omega)
  have g : Paid F R y U :=
    (a.fst.fst.fst.fst.fst.fst.pair (z.fst.fst.fst.snd.pair z.fst.fst.fst.fst)).pair
      (a.snd.snd.pair (a.fst.fst.fst.fst.snd.fst.pair z.snd.fst.fst.snd))
  have m := g.seq (labels_paid y r)
  have s := (pay_solo p c).mono h
  let f : I → Paint F := fun i =>
    ((Digit.width (X i),Digit.height (X i)),(y i).tags.2.2.2,(press (X i)).1)
  have q : Paid F R f U := a.fst.fst.fst.fst.fst.pair (m.snd.snd.snd.pair s.fst)
  have u := q.seq (paid_quiet f b (fun i => by
    have g : Digit.height (X i) ≤ 2*(T i).rows := (c i).stored.rows
    refine ⟨(Nat.cast_le.mpr (show Digit.height (X i) ≤ span (T i) by unfold Tier.Study.span;omega)).trans
      (l i),w i,?_⟩
    change (Digit.height (X i):ℝ) * (Digit.width (X i)) ≤ U i
    apply le_trans _ (k i)
    have v : (Digit.height (X i):ℝ) ≤ 2*((T i).rows:ℝ) := by exact_mod_cast g
    exact mul_le_mul v (Nat.cast_le.mpr (dim i)) (by positivity) (by positivity)))
  have j := (Fixed.bit (F:=F) (X:= (Input F × Phase.TreeData) × Digit.Bare F) false).empty.paid R b
  have v := (u.pair s.snd.fst).pair (m.snd.snd.fst.pair j)
  exact (m.fst.pair (m.snd.fst.pair (v.pair s.snd.snd))).pair
    (z.snd.fst.fst.pair (z.snd.fst.snd.fst.pair z.snd.snd))


end NR15.Port
