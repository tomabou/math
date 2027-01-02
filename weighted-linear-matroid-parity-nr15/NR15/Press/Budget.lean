import NR15.Canvas.Grants
import NR15.Shell.Paid
import NR15.Flag.Slide
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Press

open NR53 NR53.Branched NR53.Branched.Restart NR53.Branched.Refill NR53.Front NR53.Phys
open NR53.Ordinary NR53.Phys.Reader NR53.Postorder.Split NR53.Postorder.Split.Pages
open NR53.Postorder.Split.Pages.Compressed
variable {F : Type} [Field F] [DecidableEq F] {ι : Type*} {T : ι → ℝ}
  {i j k t h n l c m d : ℕ} {δ : ℝ}
  {y : Revision F} {u : Branched.Sheet F} {a : ι → Branched.Sheet F}

def number (y : Revision F) := (Flip.build (instruction y)).2.1.1

structure Covered (y : Revision F) (s : ℝ) : Prop where
  one : 1 ≤ s
  pairs : (y.1.1.1:ℝ) ≤ s
  rows : (y.1.1.2.1:ℝ) ≤ s
  size : (y.1.1.2.2:ℝ) ≤ s
  span : (y.2.1.1:ℝ) ≤ s
  flips : (number y:ℝ) ≤ s
  area : (number y:ℝ)*y.2.1.1 ≤ s

theorem pay_compile (a : ι → ArchiveIn F) (g : ∀ i, Covered (a i).1 (T i)) :
    Paid F a (fun i => compileJob (a i)) T := by
  have b : Budget T := fun i => (g i).one
  have e := Paid.input (F:=F) (a:=a) (T:=T)
  have f := e.fst.fst
  have t := e.snd
  have u := t.fst.pair ((f.fst.snd.snd.pair t.snd.fst.snd).pair t.snd.snd)
  have v (x : ι → Switch) (r : ∀ i, (x i).1 = (a i).1.1.1) :=
    paid_bits F x b (fun i => by rw [r i]; exact (g i).pairs)
      (fun i => by rw [r i]; exact (g i).rows)
      (fun i => by rw [r i]; exact (g i).size)
  have h := (f.fst.pair (f.snd.fst.pair
    (f.snd.snd.fst.pair (f.snd.snd.snd.fst.pair f.snd.snd.fst.snd)))).seq
    (v (fun i => realSwitch (a i).1.1) (fun _ => rfl))
  have m := e.fst.snd.fst.pair (f.seq (v _ (fun _ => rfl)))
  have n (i) := (g i).span
  have l := m.seq (Flip.paid_build _ b n)
  exact u.pair (e.fst.snd.snd.pair (h.pair (l.seq
    (paid_gather _ b (fun i => (g i).flips) n (fun i => (g i).area)))))


end NR15.Press
