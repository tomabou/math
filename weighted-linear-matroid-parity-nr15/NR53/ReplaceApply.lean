import NR53.RatioPanel
import NR53.ReplaceMap

/-! The restricted coefficient table and the wide product are evaluated before adding the input rows. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Replace
open Matrix Finset Elim
variable {F : Type} [Field F] {X : Type} {I : Type*} {n t i b d : ℕ}
variable [DecidableEq F] {s : ℝ} {a : I → X} {p q : I → ℕ}
  {Z : I → Grid F} {u v : I → Report F}

theorem apply_paid (h : Dense F s p q) (hp : Paid F a p (WideChoice.invoice s p q))
    (hq : Paid F a q (WideChoice.invoice s p q)) (hz : Paid F a Z (WideChoice.invoice s p q))
    (hu : Paid F a u (WideChoice.invoice s p q)) :
    Paid F a (fun i => applyMany (p i) (q i) (Z i) (u i)) (WideChoice.invoice s p q) := by
  have x := Fixed.var (F:=F) (X:=ℕ × Grid F × Mem (Change F))
  have y := Fixed.var (F:=F) (X:=((ℕ × Grid F × Mem (Change F)) × ℕ) × ℕ)
  have e := y.fst.fst.snd
  have R : Paid F a (fun i => restrict (p i) (Z i) (u i)) (WideChoice.invoice s p q) :=
    (hp.pair (hz.pair hu.fst)).seq (x.fst.payRect x.fst
      ((e.fst.get y.fst.snd).get (e.snd.get y.snd).fst) _ h.limit h.corner)
  have A := (((hp.pair hp).pair (R.pair hu.snd.fst)).pair hq).seq
    (WideChoice.multiply h.prod h.gt.le (fun i => ((p i,p i),restrict (p i) (Z i) (u i),(u i).2.1))
      q h.pos h.box (fun _ => le_rfl))
  have b := Fixed.var (F:=F) (X:=ℕ × ℕ × Grid F × Grid F)
  have c := Fixed.var (F:=F) (X:=((ℕ × ℕ × Grid F × Grid F) × ℕ) × ℕ)
  have d := c.fst.fst.snd.snd
  exact (hp.pair (hq.pair (hz.pair A))).seq (b.fst.payRect b.snd.fst
    (((d.fst.get c.fst.snd).get c.snd).add ((d.snd.get c.fst.snd).get c.snd))
    _ h.limit (fun i => WideChoice.panel (h.pos i) (h.box i) h.gt.le))

theorem append_paid {Y : Type} {z : Y} {T : I → ℝ} {l r : I → Mem Y}
    (h : Budget T) (v : ∀ i, (p i:ℝ) ≤ T i)
    (e : Fixed F (fun _ : ℕ × Mem Y × Mem Y => z))
    (hp : Paid F a p T) (hl : Paid F a l T) (hr : Paid F a r T) :
    Paid F a (fun i => append z (p i) (l i) (r i)) T := by
  have x := Fixed.var (F:=F) (X:=ℕ × Mem Y × Mem Y)
  have y := Fixed.var (F:=F) (X:=(ℕ × Mem Y × Mem Y) × ℕ)
  have f := Fixed.by_test (y.snd.lt y.fst.fst)
    (y.fst.snd.fst.get y.snd) (y.fst.snd.snd.get (y.snd.dec y.fst.fst))
  apply (hp.pair (hl.pair hr)).seq
  apply ((x.fst.inc x.fst).payTab e f _ (T:=fun i => 2*T i)
    (fun i => by linarith [h i]) (fun i => by push_cast; linarith [v i])).grow 2
  intro i
  simp

end NR53.Replace
