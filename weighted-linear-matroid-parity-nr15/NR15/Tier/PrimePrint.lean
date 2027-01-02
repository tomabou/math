import NR15.Tier.PrimeTail
/-! Read the actual terminal frame. Project masks and prices to
real columns and print the short dual sheet. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Digit.Close
open NR53 NR53.Phase NR53.Branched NR53.Phys NR53.Phys.Bands NR53.Front
open NR15.Tier.Study Finset NR53.Substitute.Pool
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {t : Stage F} {x : Digit.Frame F}
  {σ : ℝ} {k d : ℕ}

variable (X : Stage F → Digit.Frame F) (s : 3/2 ≤ σ) (u : ∀ t, CompactEnd t (X t))

abbrev source (t : Stage F) := (t.input,panel (X t))
include s u

theorem pay_parts :
    Paid F (source X) (fun t => parts t (X t)) (fee σ) := by
  have b : Budget (fee σ (F:=F)) := fun t => room s t
  have w := Paid.input (F:=F) (a:=source X) (T:=fee σ)
  let m := fun t : Stage F => Roll.labels t.x (X t).1.1.1
  let v := fun t => addr (X t)
  have a := fun t : Stage F => TerminalWork.sizes s t
  have p (t : Stage F) : CompletePairs t.x.matrix (t.x.decode (X t).1.1.1) := by
    exact (u t).cert.decoded.1
  have z := w.fst.fst
  have y := (z.pair w.snd.fst.fst.fst).seq
    (Terminal.labels_cost (fun t => (t.x,(X t).1.1.1)) p b
      (fun t => (a t).1) (fun t => (a t).2.1))
  have g := w.snd.fst.snd.snd
  have r := ((z.fst.snd.pair y).pair g.snd.snd).seq
    (Terminal.translate_cost (fun t => t.x.pairs) m v b (fun t => (a t).2.1) (fun t => (a t).2.2))
  have q := (g.fst.thenFixed
    ((Fixed.var.pair (Fixed.num 0)).seq (Branched.fixed_start (F:=F))) b).seq
    ((Level.Print.paid_file (fun t => Digit.width (X t)) (fun t => board (depot (X t)))
      (fun t => (u t).cert.sound)).mono (fun t => TerminalWork.read s (u t)))
  exact z.fst.pair ((y.pair r).pair q)

theorem pay_emit (m : 2 ≤ k) :
    Paid F (source X) (fun t => emit t (X t)) (fun t => t.bill σ k) := by
  have w := Paid.input (F:=F) (a:=source X) (T:=fee σ)
  have a := (pay_parts X s u).seq
    ((Branched.Tight.realize_cost.pull (fun t => parts t (X t))).mono
      (fun t => TerminalWork.pay_grid s (u t)))
  exact (w.snd.fst.fst.fst.pair (w.snd.snd.fst.pair
    (a.fst.snd.snd.pair a.snd))).grow _ (fun t => allowance s t m)

end NR15.Digit.Close
