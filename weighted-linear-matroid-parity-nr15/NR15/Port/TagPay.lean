import NR15.Port.Issue
import NR53.RestartTags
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

abbrev Routing := Restart.Labels × Restart.Tags × Mem Bool

def headAt (z : Routing) (i : ℕ) :=
  if z.2.1.1 i then z.1.loc.2.1 i else if z.2.1.2.2.1 i then z.1.head i else i

theorem labels_paid (a : I → Restart.Labels) (b : Room a U) :
    Paid F a (fun i => (index (a i),spots (a i),localIndex (a i),(a i).tags.2.2.2)) U := by
  have z := pay_tags (F:=F) a b
  let p := fun i => (a i,(a i).tags)
  have bit : Fixed F (fun w : (Restart.Labels × Restart.Tags) × ℕ =>
      w.1.2.1 w.2 || w.1.2.2.1 w.2) := by circuit
  have h := Paid.input.pair z
  have s : Paid F a (fun i => spots (a i)) U := h.seq
    (Fixed.payTab Fixed.var.fst.fst.fst (.bit false) bit p b.budget b.n)
  let q : I → Routing := fun i => (a i,(a i).tags,spots (a i))
  have e := Paid.input.pair (z.pair s)
  have name : Fixed F (fun w : Routing × ℕ => headAt w.1 w.2) := by circuit
  have owner : Fixed F (fun w : Routing × ℕ =>
      if w.1.2.2 w.2 then headAt w.1 w.2 else w.2) := by circuit
  have g := e.seq (Fixed.payTab Fixed.var.fst.fst.fst (.num 0) name q b.budget b.n)
  have r := e.seq (Fixed.payTab Fixed.var.fst.fst.fst (.num 0) owner q b.budget b.n)
  have d := Paid.input (F:=F) (a:=a) (T:=U)
  exact (d.snd.fst.fst.pair (g.pair d.snd.fst.snd.snd)).pair (s.pair (r.pair z.snd.snd.snd))

abbrev Paint (F : Type) := (ℕ × ℕ) × Mem Bool × Tableau F

theorem paid_quiet (a : I → Paint F) (u : Budget U)
    (b : ∀ i, ((a i).1.2:ℝ) ≤ U i ∧ ((a i).1.1:ℝ) ≤ U i ∧
      ((a i).1.2:ℝ)*(a i).1.1 ≤ U i) :
    Paid F a (fun i => quiet (a i).1.1 (a i).1.2 (a i).2.1 (a i).2.2) U := by
  have f := Fixed.var (F:=F) (X:=Paint F)
  have v := Paid.input (F:=F) (a:=a) (T:=U)
  have lit : Fixed F (fun w : Paint F × ℕ =>
      if w.1.2.1 w.2 then false else w.1.2.2.1.2.1 w.2) := by circuit
  have grid : Fixed F (fun w : (Paint F × ℕ) × ℕ =>
      if w.1.1.2.1 w.2 then 0 else w.1.1.2.2.1.2.2 w.1.2 w.2) := by circuit
  have fee : Fixed F (fun w : Paint F × ℕ =>
      if w.1.2.1 w.2 then 0 else w.1.2.2.2 w.2) := by circuit
  have c := f.fst.fst.payTab (.bit false) lit a u (fun i => (b i).2.1)
  have r := f.fst.snd.payRect f.fst.fst grid a u b
  have t₀ := f.fst.fst.payTab (.int 0) fee a u (fun i => (b i).2.1)
  exact (v.fst.fst.pair (c.pair r)).pair t₀


end NR15.Port
