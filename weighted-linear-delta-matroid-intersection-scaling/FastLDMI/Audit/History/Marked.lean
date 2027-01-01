import FastLDMI.Audit.History.Transport
import FastLDMI.Global.Marked.Request
import FastLDMI.Repair.Chart

/-! # Explicit bounds at the physical watch and exchange handlers

The payment of a newly observed pair rises by four on each of its
two ordinary coordinates. Transport through the pivot costs no
displacement, independent of the size of the prices being flipped.
-/

open Finset Sum LDMI
namespace FastLDMI.Audit.History
open Arbor Global Global.Marked

variable {T I K : Type} [Fintype T] [Fintype I] [DecidableEq T] [DecidableEq I] [Field K]
  {A : Mat (Axes T I) K} {y : Numeric.Face T I K} {F G : Chart T I K}
  {X Y Z : Store (Axes T I) K} {L J H : Square T I K}
  {N M R τ fee : ℕ} {t : Finset T} {d : Finset I} {h : Handler T I K}

theorem fee_change (a : ∀ i, G.fee i - F.fee i ≤ if i ∈ d then 4 else 0)
    (q : RiseStep F G X Y L J) : jump X.q Y.q ≤ 8*d.card := by
  have u : ∑ i, (G.fee i - F.fee i) ≤ (d.card : ℤ) * 4 := by
    have h := sum_le_sum (s:=univ) (fun i _ => a i)
    simpa only [← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul] using h
  have r := repaired q.repair (Span.all _)
  apply r.trans
  simp only [Rise.increase,id_eq,plant,Axes,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,
    sub_zero,sum_const_zero,zero_add]
  omega

theorem watch (w : Handles h N M R τ fee)
    (a : Prepared M R y.chart X L) (f : 128*M < y.chart.live.card)
    (r : ∀ i, (y.marks i).seen = none) :
    let Q := (y.watch univ).chart
    let p := h.watch X (table y.chart L) y.chart.mat y.chart.live
      (plant y.chart).pay (plant Q).pay
    jump X.q p.val.1.q ≤ 8*Fintype.card I := by
  obtain ⟨J,v,_⟩ := w.watch a f r
  rw [← card_univ]
  apply fee_change _ v
  intro i
  simp only [Numeric.Face.watch,mem_univ,true_and,if_true]
  split <;> omega

theorem exchange (w : Handles h N M R τ fee)
    (a : Prepared M R y.chart X L)
    (seen : Chart.Seen y.marks y.origin)
    (strict : ∀ e, y.chart.tight ∅ e → e = ∅)
    (s : y.chart.Step t d A) (z : y.chart.saturated t d) (u : 0 < t.card) :
    let Q := (y.markedPivot A t d).chart
    let p := h.exchange X (table y.chart L) y.chart.mat y.chart.live
      (plant y.chart).pay A t d (plant Q).pay
    jump X.q p.val.1.q ≤ 8*d.card := by
  obtain ⟨Z,H,J,b,r,_⟩ := w.exchange a seen strict s z u
  have f := pivot (Distance.pivotAt s a.matched) a.forest b
  apply le_trans (triangle _ Z.q _)
  rw [f,zero_add]
  apply fee_change _ r
  intro i
  simp only [Numeric.Face.markedPivot,Chart.forward]
  split_ifs <;> omega

end FastLDMI.Audit.History
