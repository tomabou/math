import NR53.RatioPanel
import NR53.ChoiceSchur

/-! Costs of the scalar accumulators and Schur updates. Even the
unneeded candidates on either side of the split are paid for. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Substitute
open Matrix Finset Elim
variable {F Y X : Type} [Field F] {I : Type*}
  [DecidableEq F] {s : ℝ} {b n t : I → ℕ} {a : I → X} {o : I → Mem ℕ}
  {Z : I → Grid F} {v : I → Picks F Y}

section
variable {T : I → ℝ} (h : Budget T) (p : Budget (fun i => (t i:ℝ)))
  (r : ∀ i, (n i:ℝ)*t i ≤ T i) (hn : Paid F a n T) (ht : Paid F a t T)
  (hb : Paid F a b T) (ho : Paid F a o T)
  (hz : Paid F a Z T) (hv : Paid F a v T)
include h p r hn ht hb ho hz hv

theorem paid_accumulate :
    Paid F a (fun i => gather (n i) (t i) (b i) (o i) (Z i) (v i)) T := by
  have x := hn.pair (ht.pair (hb.pair (ho.pair (hz.pair hv))))
  apply x.seq
  let A := ℕ × ℕ × ℕ × Mem ℕ × Grid F × Picks F Y
  let W := fun i => (n i,t i,b i,o i,Z i,v i)
  have q := Fixed.var (F:=F) (X:=A)
  apply Paid.tabulate (n:=n) (U:=fun i => (t i:ℝ)) h p 1 _
    (q.fst.paid W h) ((Fixed.lit 0).empty.paid W h)
  · have a := Fixed.var (F:=F) (X:=A × ℕ)
    have y := Fixed.var (F:=F) (X:=((A × ℕ) × ℕ) × Mem F)
    have u := y.fst.fst.fst.snd.snd
    have k := y.fst.snd
    have j := u.snd.fst.get k
    have f := (u.snd.snd.fst.get y.fst.fst.snd).get k
    have c := (u.snd.snd.snd.get (j.dec u.fst)).fst.get k
    exact a.fst.snd.fst.payScan (Fixed.lit 0).empty
      (y.snd.put j ((y.snd.get j).add (f.mul c))) (fun i : Tick n => (W i.1,i.2.val))
      (fun i => p i.1) (fun _ => le_rfl)
  · simpa using r

end

variable (h : Dense F s n t) (hn : Paid F a n (WideChoice.invoice s n t)) (ht : Paid F a t (WideChoice.invoice s n t))
  (hb : Paid F a b (WideChoice.invoice s n t)) (ho : Paid F a o (WideChoice.invoice s n t))
  (hz : Paid F a Z (WideChoice.invoice s n t)) (hv : Paid F a v (WideChoice.invoice s n t))
include h hn ht hb ho hz hv

theorem paid_gather :
    Paid F a (fun i => gather (n i) (t i) (b i) (o i) (Z i) (v i)) (WideChoice.invoice s n t) := by
  exact paid_accumulate h.limit (Budget.of_nat (fun i => (h.pos i).trans_le (h.box i)))
    (fun i => (WideChoice.panel (h.pos i) (h.box i) h.gt.le).2.2) hn ht hb ho hz hv

theorem paid_apply :
    Paid F a (fun i => applyTo (n i) (t i) (b i) (o i) (Z i) (v i)) (WideChoice.invoice s n t) := by
  have g := paid_gather h hn ht hb ho hz hv
  have u := Fixed.var (F:=F) (X:=ℕ × ℕ × Grid F)
  have k := Fixed.var (F:=F) (X:=((ℕ × ℕ × Grid F) × ℕ) × ℕ)
  exact (hn.pair (hb.pair g)).seq (u.fst.payRect u.fst
    ((k.fst.fst.snd.snd.get k.fst.snd).get (k.fst.fst.snd.fst.inc k.snd)) _ h.limit h.corner)

theorem paid_update :
    Paid F a (fun i => update (n i) (t i) (b i) (o i) (Z i) (v i)) (WideChoice.invoice s n t) := by
  have e := fun i => WideChoice.panel (h.pos i) (h.box i) h.gt.le
  have u := Fixed.var (F:=F) (X:=ℕ × ℕ × Grid F)
  have k := Fixed.var (F:=F) (X:=((ℕ × ℕ × Grid F) × ℕ) × ℕ)
  have l : Paid F a (fun i => lower (n i) (t i) (Z i)) (WideChoice.invoice s n t) :=
    (hn.pair (ht.pair hz)).seq (u.fst.payRect u.snd.fst
      ((k.fst.fst.snd.snd.get (k.fst.fst.fst.inc k.fst.snd)).get k.snd) _ h.limit e)
  have A := paid_apply h hn ht hb ho hz hv
  have C := paid_apply h hn ht hb ho l hv
  have W := h.diagonal hn C (h.inverse hn A).snd
  have j := (((hn.pair hn).pair (W.pair hz)).pair ht).seq
    (WideChoice.multiply h.prod h.gt.le (fun i => ((n i,n i),correction (n i) (t i) (b i) (o i) (Z i) (v i),Z i))
      t h.pos h.box (fun _ => le_rfl))
  have x := Fixed.var (F:=F) (X:=ℕ × ℕ × Grid F × Grid F)
  have y := Fixed.var (F:=F) (X:=((ℕ × ℕ × Grid F × Grid F) × ℕ) × ℕ)
  have r := y.fst.fst.snd.snd
  exact (hn.pair (ht.pair (hz.pair j))).seq (x.fst.payRect x.snd.fst
    (((r.fst.get (y.fst.fst.fst.inc y.fst.snd)).get y.snd).sub
      ((r.snd.get y.fst.snd).get y.snd)) _ h.limit e)

end NR53.Substitute
