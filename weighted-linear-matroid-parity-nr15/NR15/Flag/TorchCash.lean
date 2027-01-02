import NR15.Flag.TorchPage
/-! Payment for the backward dual transfer and forward charge array. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux.Torch
open NR53 NR53.Front NR53.Phys NR53.Phys.Bands Finset Module
open NR15.Run NR15.Tier NR15.Flag.Numerical
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {N : ℕ} {c : Bool}
    {i j k l n m o p t r h : ℕ} {δ : ℝ}
    {ι : Type} {T : ι → ℝ}

open NR15.Flag.Ordered Ordered.Pale
open Fold.Wave

variable {X : Type} {P : X → Page F} {b : X → ℕ}
theorem fixed_each (u : Fixed F P) (h : Fixed F b) :
    Fixed F (fun i => each (P i) (b i)) :=
  Slip.fixed_wage u.fst.fst (show Fixed F (fun i => gate (P i) (b i)) by circuit) h

theorem fixed_low (u : Fixed F P) (h : Fixed F b) :
    Fixed F (fun i => low (P i) (b i)) :=
  Slip.fixed_wage u.fst.fst (show Fixed F (fun i => gate (P i) (b i)) by circuit)
    (show Fixed F (fun i => pivot (P i)) by circuit)

theorem fixed_billAt : Fixed F (fun x : Input F × ℕ => billAt x.1 x.2) := by
  have u : Fixed F (fun x : Input F × ℕ => x.1.1.1) := Fixed.var.fst.fst.fst
  have h : Fixed F (fun x : Input F × ℕ => x.2) := Fixed.var.snd
  have a := fixed_each u h
  have b := fixed_low u h
  have c := fixed_rise u
  have d := fixed_charge u h
  have q : Fixed F (fun x : Input F × ℕ => pivot x.1.1.1) := by circuit
  have l : Fixed F (fun x : Input F × ℕ => fresh x.1.1.1 x.2) := by circuit
  have f : Fixed F (fun x : Input F × ℕ => x.1.2 (x.1.1.2 x.2)) := by circuit
  have p := Fixed.by_test (t:=fun x : Input F × ℕ => x.2 = pivot x.1.1.1)
      (h.eq q) (Fixed.lit 0)
      (Fixed.by_test (a.le ((c.plus c).minus b)) (l.branch d f) (Fixed.lit 0))
  exact p.congr (fun i => by simp only [billAt,Function.comp_apply,two_mul])

theorem fixed_downAt : Fixed F (fun x : InRow F × ℕ => downAt x.1 x.2) := by
  have u : Fixed F (fun x : InRow F × ℕ => x.1.1) := Fixed.var.fst.fst
  have h : Fixed F (fun x : InRow F × ℕ => x.2) := Fixed.var.snd
  have d := fixed_charge u h
  have f : Fixed F (fun x : InRow F × ℕ => x.1.2 x.2) := by circuit
  have q : Fixed F (fun x : InRow F × ℕ => x.1.2 (pivot x.1.1)) := by circuit
  exact f.add (d.mul q)

variable (h₀ : Budget T)
include h₀

theorem paid_page {x : ι → Slip.Ticket F × Bool}
    (u : ∀ i, ((Fold.fringe (Slip.shelf (x i).1)).1:ℝ) ≤ T i) :
    Paid F x (page ∘ x) T :=
  ((Fixed.var (F:=F)).paid x h₀).pair
    (((show Fixed F (fun v : Slip.Ticket F × Bool => Fold.fringe (Slip.shelf v.1)) by
      circuit).paid x h₀).seq (paid_bit h₀ u))

theorem paid_down {x : ι → InRow F}
    (u : ∀ i, ((seats (x i).1).1:ℝ) ≤ T i) :
    Paid F x (down ∘ x) T :=
  pay_emit (a₀:=fun _ => id) (w:=fun x => downAt x)
    (show Fixed F (fun v : InRow F => seats v.1) by circuit)
    Fixed.var.snd fixed_downAt
    (show Fixed F (fun _ : InRow F => fun _ : ℕ => (0:F)) by circuit) h₀ u

theorem paid_bill {x : ι → Input F}
    (u : ∀ i, ((seats (x i).1.1).1:ℝ) ≤ T i) :
    Paid F x (bill ∘ x) T :=
  pay_emit (a₀:=fun x : Input F => x.1.2) (w:=fun x => billAt x)
    (show Fixed F (fun v : Input F => seats v.1.1) by circuit)
    (Fixed.var.fst.fst.snd.get Fixed.var.snd) fixed_billAt
    (show Fixed F (fun _ : Input F => fun _ : ℕ => (0:F)) by circuit) h₀ u

end NR15.Flag.Aux.Torch
