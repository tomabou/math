import NR15.Press.Grant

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
variable {H N K D : ι → ℕ}
  {U : List (Fin (operand u).2.width)}

open Phys.Reader.Collect.Balance
set_option maxHeartbeats 1200000 in
theorem exchange (q : 0 < δ) (g : ∀ i, Grant δ (a i) (H i) (N i) (K i) (D i) (T i)) :
    Paid F (fun i => limited (a i)) (fun i => (press (a i),clips (a i),exceptions (a i))) T := by
  have e := Paid.input (F:=F) (a:=fun i => limited (a i)) (T:=T)
  have p := (Restart.control_input a (fun i => (g i).old.runs)).mono (fun i => (g i).openTime)
  have l := p.fst.seq (NR15.Press.replace q g)
  have y := p.seq (NR15.Press.pay_compile (fun i => sparseInput (a i)) (fun i => (g i).compile))
  choose Z f using fun i => (g i).plan
  have v := Canvas.paid (fun i => operand (a i)) Z (fun i => (f i).1)
    (fun i => (limited (a i)).1.2) D (M:=fun i => ceiling (a i)) (N:=N) (H:=H) (fun i => by
      have us := (control_backed (g i).old.ready).2.1
      rw [control_normal] at us
      exact us) (fun i j hj => (g i).old.ready.2.2 j hj) (fun i => (f i).2.1)
  have out := ((e.snd.snd.fst.snd.fst.pair y).pair e.fst.snd).seq
    (v.mono (fun i => (f i).2.2))
  exact (l.pair out.fst).pair out.snd

set_option maxHeartbeats 1100000 in
theorem pack (q : 0 < δ) (g : ∀ i, Grant δ (a i) (H i) (N i) (K i) (D i) (T i)) :
    Paid F (fun i => limited (a i)) (fun i => component (a i)) T := by
  have b : Budget T := fun i => (g i).compile.one
  have e := Paid.input (F:=F) (a:=fun i => limited (a i)) (T:=T)
  have y := exchange q g
  have s := (e.pair y.fst).thenFixed fixed_dispatch b
  exact (s.seq ((pay_copy _).mono (fun i => (g i).crop))).pair y.snd


end NR15.Press
