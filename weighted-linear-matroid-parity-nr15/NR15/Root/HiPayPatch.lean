import NR15.Root.HiProvision

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.High
open NR53 Finset
open scoped Classical

namespace Logbook
open NR53.Branched NR53.Branched.Restart NR53.Phys NR53.Front
open NR15.Flag NR15.Flag.Renew
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {δ : ℝ}
   {T : I → Digit.Stage F} {X : I → Digit.Frame F} {U : I → Ordinary.Answer}
   {M P R Q : I → ℕ} {W : I → Grid F} {A : I → Branched.Sheet F}
   {B : I → ℝ} {v : Branched.Sheet F} {m k n b d : ℕ}

set_option maxHeartbeats 1200000 in
theorem pay_rebuild (p : 0 < δ)
    (q : ∀ i, Press.Ready δ (T i) (X i) (U i) (M i) (Q i) (P i) (R i))
    (W : I → Grid F) :
    Paced F (fun i => (input (T i) (X i) (U i),W i))
      (fun i => ((Digit.bare (turn (T i) (X i) (U i)),(Renew.order (T i) (X i) (U i)).2),
        let a := page (T i) (X i) (U i)
        let d := (Restart.resume a).1.1
        sparseShade (Digit.width (X i)) (Digit.height (X i)) (Branched.start (Window.control d) 0)
          (Restart.sparseInput a).2 (Restart.press a).2 (Restart.limited a).1.2 (W i) d.1.1.1.2.2.2))
      (fun i => Press.bill δ (M i) (Q i) (P i)) (fun i => logFactor (P i)) := by
  have y := provision q
  have w := Paced.input (F:=F) (a:=fun i => (input (T i) (X i) (U i),W i))
    (T:=fun i => Press.bill δ (M i) (Q i) (P i)) (Q:=fun i => logFactor (P i))
  have u := w.fst.thenPaid (pay_data p q)
  have r := w.fst.seq (Press.pay_start p q)
  have z := r.fst.fst.snd.snd.fst
  have g := ((u.pair z).pair w.snd)
  have val := Fixed.var (F:=F) (X:=Depot F)
  have c := (val.pair (.num 0)).seq Branched.fixed_start
  apply r.pair
  apply g.thenPaid
  let a := fun i => ((((limited (page (T i) (X i) (U i))).1,
      (sparseInput (page (T i) (X i) (U i))).2,(Restart.press (page (T i) (X i) (U i))).2),
      Window.control (Restart.resume (page (T i) (X i) (U i))).1.1),W i)
  have h := Paid.input (F:=F) (a:=a) (T:=fun i => Press.bill δ (M i) (Q i) (P i))
  have s := h.fst.fst.fst
  have n := s.fst.fst.fst.fst
  exact y.pay_sparse n.fst (h.fst.snd.thenFixed c y.budget) h.fst.fst.snd.fst
    h.fst.fst.snd.snd s.snd n.snd h.snd h.fst.snd.fst.fst.fst.snd.snd.snd

end Logbook
end NR15.Root.High
