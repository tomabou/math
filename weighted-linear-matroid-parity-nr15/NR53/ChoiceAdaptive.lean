import NR53.ChoiceBoth
import NR53.ChoiceSystem

/-! Local setup costs for both orientations, independent of all recursive query fees. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Substitute
open Matrix Finset Elim
variable {F Y X : Type} [Field F] {I : Type*}
  [DecidableEq F]

section
variable {U V : Type}
namespace Batch
variable {L : Batch F X U I} {R : Batch F Y V I} {E : I → Grid F} {s : ℝ}
  {P : I → ℕ → Pick F U → Prop} {Q : I → ℕ → Pick F V → Prop}
open Branch

def localCost (L : Batch F X U I) (R : Batch F Y V I) (s : ℝ) (i : I) :=
  (L.t i:ℝ)*R.t i + WideChoice.invoice s L.length L.t i + WideChoice.invoice s R.length R.t i

namespace Criteria
variable (h : L.Criteria R E s P Q)
include h

theorem bounds (i : I) :
    let T := L.localCost R s i
    1 ≤ T ∧ WideChoice.invoice s L.length L.t i ≤ T ∧ WideChoice.invoice s R.length R.t i ≤ T ∧
    (L.t i:ℝ) ≤ T ∧ (R.t i:ℝ) ≤ T ∧ (L.t i:ℝ)*R.t i ≤ T := by
  have l := h.l.limit i
  have r := h.r.limit i
  have c : (L.t i:ℝ) ≤ WideChoice.invoice s L.length L.t i :=
    (WideChoice.panel (h.l.pos i) (h.l.box i) h.l.gt.le).2.1
  have d : (R.t i:ℝ) ≤ WideChoice.invoice s R.length R.t i :=
    (WideChoice.panel (h.r.pos i) (h.r.box i) h.r.gt.le).2.1
  have u : 0 ≤ (L.t i:ℝ)*R.t i := by positivity
  unfold localCost
  dsimp only
  exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith,by linarith⟩

theorem toRows :
    Paid F (L.joint R E) (fun i => (h.readyL.root i).arg) (L.localCost R s) := by
  have u := Paid.input (F:=F) (a:=L.joint R E) (T:=L.localCost R s)
  have n := u.fst
  have l := u.snd.snd.fst
  have r := u.snd.snd.snd
  have a := u.snd.fst
  have b : Budget (L.localCost R s) := fun i => (h.bounds i).1
  have w := fun i => (h.bounds i).2.2.2
  have col := r.snd.snd.snd.thenFixed (Fixed.var.pair (Fixed.bit false)).empty b
  have p := paid_collapse b w (fun i => (h.r.pos i).trans_le (h.r.box i))
    (fun i => (h.dim i).symm.le.trans (h.r.box i)) l.fst r.fst n r.snd.fst a col
  exact (n.pair (l.fst.pair (l.snd.fst.pair (l.snd.snd.fst.pair
    (p.pair l.snd.snd.snd))))).seq (h.readyL.prep.fst.grow 4 (fun i => by
      rw [Nat.cast_ofNat]
      exact mul_le_mul_of_nonneg_left (h.bounds i).2.1 (by norm_num)))

theorem toCols :
    Paid F (fun i => (L.joint R E i,L.rows R E i)) (fun i => (h.readyR.root i).arg)
      (L.localCost R s) := by
  have k := Paid.input (F:=F) (a:=fun i => (L.joint R E i,L.rows R E i)) (T:=L.localCost R s)
  have l := k.fst.snd.snd.fst
  have r := k.fst.snd.snd.snd
  have b : Budget (L.localCost R s) := fun i => (h.bounds i).1
  have w := fun i => (h.bounds i).2.2.2
  have m : Paid F (fun i => (L.joint R E i,L.rows R E i)) R.length (L.localCost R s) :=
    k.fst.fst.congr (fun i => (h.dim i).symm)
  have g := paid_flip b w l.fst r.fst k.fst.snd.fst
  have q := paid_collapse b (fun i => ⟨(w i).2.1,(w i).1,by
    rw [mul_comm]; exact (w i).2.2⟩) (fun i => (h.l.pos i).trans_le (h.l.box i))
    (fun i => (h.dim i).le.trans (h.l.box i)) r.fst l.fst m l.snd.fst g k.snd
  exact (m.pair (r.fst.pair (r.snd.fst.pair (r.snd.snd.fst.pair
    (q.pair r.snd.snd.snd))))).seq (h.readyR.prep.fst.grow 4 (fun i => by
      rw [Nat.cast_ofNat]
      exact mul_le_mul_of_nonneg_left (h.bounds i).2.2.1 (by norm_num)))

end Criteria

end Batch
end

/-! At a padded root only matrix operations grow with padding. No child fee is enlarged by padding or by geometric summation. -/
namespace Batch
variable {A : Batch F X Y I} {s : ℝ}
open Branch
variable {U V : Type}
variable {B : I → Grid F}

def sumFee (A : Batch F X Y I) (i : I) := ∑ j : Fin (A.length i), A.fee i j.val

theorem Ready.basis (h : A.Ready B s) (i : I) :
    (h.root i).credit s ≤ factor s * (2:ℝ)^(s+1) * WideChoice.invoice s A.length A.t i + A.sumFee i := by
  have l := pad_side (by decide : 1 < 2) (h.dense.pos i)
  have u : span (A.length i) ≤ 2*A.length i := l
  have p := h.dense.box i
  have e := spread (A.length i)
  have a : (h.root i).cost s ≤ (2:ℝ)^(s+1) * WideChoice.invoice s A.length A.t i := by
    have q := WideChoice.up s h.dense.gt.le u
      (show A.t i+diff (A.length i) ≤ 2*A.t i by omega)
    exact q
  have f : (h.root i).addFee = A.sumFee i := by
    change (∑ j : Fin (span (A.length i)), A.larger.fee i (0+j.val)) = _
    rw [← spread,Fin.sum_univ_add]
    simp [larger,sumFee]
  rw [Job.credit,f,mul_assoc]
  exact add_le_add_left (mul_le_mul_of_nonneg_left a
    (show 0 ≤ factor s by linarith [factor_low h.dense.gt])) _

end Batch

/-! Two phases in one recursive computation. The column problem is prepared only after the true row substitution. The price of every external call is counted once. -/
section
variable {U V : Type}
namespace Batch
variable {L : Batch F X U I} {R : Batch F Y V I} {E : I → Grid F} {s : ℝ}
  {P : I → ℕ → Pick F U → Prop} {Q : I → ℕ → Pick F V → Prop}
open Branch

def load (s : ℝ) := 1 + factor s * (2:ℝ)^(s+1)

namespace Criteria
variable {A B : Type} (h : L.Criteria R E s P Q) (ht : I → ℕ)
    (m : Port F (Data F (ℕ × X)) A) (n : Port F (Data F (ℕ × Y)) A)
    (u : Port F (Picks F U) B) (v : Port F (Picks F V) B)
    {D : Request A B → Prop} {r : I → Request A B} {z : B} {fee : I → ℝ}

include h in
theorem adaptive
    (down : ∀ i, ht i + 1 + Nat.clog 2 (L.length i) < (r i).height)
    (l : ∀ j : L.larger.Job, D (ticket m u ht s j))
    (q : ∀ j : R.larger.Job, D (ticket n v ht s j))
    (low : ∀ i, L.localCost R s i ≤ fee i)
    (cap : ∀ i, load s * fee i + (L.sumFee i + R.sumFee i) ≤ (r i).time)
    (enter : Paid F (fun i => (r i).arg) (L.joint R E) fee)
    (leave : Paid F (fun i => ((r i).arg,L.both R E i)) (fun i => (r i).val) fee) :
    System F z D r := by
  have b : Budget fee := fun i => (h.bounds i).1.trans (low i)
  refine System.two b (fun i => ticket m u ht s (h.readyL.root i))
    (fun i => ticket n v ht s (h.readyR.root i)) (fun i => ⟨l _,down i⟩)
    (fun i => ⟨q _,?_⟩) ?_ ?_ ?_ ?_
  · change ht i + 1 + Nat.clog 2 (R.length i) < _
    rw [h.dim i]
    exact down i
  · intro i
    apply le_trans _ (cap i)
    have a := h.readyL.basis i
    have c := h.readyR.basis i
    have w : WideChoice.invoice s L.length L.t i + WideChoice.invoice s R.length R.t i ≤ fee i := by
      apply le_trans _ (low i)
      unfold localCost
      rw [add_assoc]
      exact le_add_of_nonneg_left (by positivity)
    have e := mul_le_mul_of_nonneg_left w (show 0 ≤ factor s * (2:ℝ)^(s+1) from by
      have : 0 ≤ factor s := by linarith [factor_low h.l.gt]
      positivity)
    dsimp only [ticket,load]
    linarith only [a,c,e]
  · exact (enter.seq (h.toRows.mono low)).thenFixed m.send b
  · have x := Paid.input (F:=F) (a:=fun i => ((r i).arg,u.put (L.rows R E i))) (T:=fee)
    exact (((x.fst.seq enter).pair (x.snd.seq (u.input _ b))).seq
      (h.toCols.mono low)).thenFixed n.send b
  · have x := Paid.input (F:=F)
      (a:=fun i => (((r i).arg,u.put (L.rows R E i)),v.put (R.output (L.colTest R E) i)))
      (T:=fee)
    exact (x.fst.fst.pair ((x.fst.snd.seq (u.input _ b)).pair
      (x.snd.seq (v.input _ b)))).seq leave

end Criteria

end Batch
end

end NR53.Substitute
