import NR15.Flag.RibbonClean
import NR15.Flag.PaleBatchCost
/-! Sparse masking of inter-part contacts by the two exact
price tests, indexed by the same address as the old arm. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Ordered.Pale.Slip
open NR53 NR15.Run NR15.Tier NR53.Phys.Bands
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {ι : Type*} {T : ι → ℝ}
    {X : Type} {t : X → Ticket F} {y : X → ArrayIn F}
    {i j : X → ℕ}



open NR15.Flag.Numerical NR15.Root.DNS Bundle Finset

abbrev Segment (F : Type) := ArrayIn F × Counter.Window
abbrev Scan (F : Type) := Segment F × ℕ

def align (X : ArrayIn F) : Segment F := (X,Counter.ready X.2.1)

def refAt (a : Scan F) (k : ℕ) := a.1.2.1.1.2 k
def dest (a : Scan F) (k : ℕ) := Counter.addr a.1.2.2 (refAt a k)
def pos (a : Scan F) (k : ℕ) := Bundle.count a.1.2.2.1 - refAt a k
def low (t : Ticket F) := wage t (lastDepth t) (head t)
def side (t : Ticket F) (j : ℕ) := if j%3 = 1 then left t (j/3) else right t (j/3)
def pairPrice (t : Ticket F) (j : ℕ) := wage t (step t (j/3)) (side t j)
def value (a : Scan F) (k : ℕ) :=
  let X := a.1.1
  let t := X.1
  let j := a.2
  let w := Bundle.price X.2.1.1 (pos a k)
  let c := wage t (step t (j/3)) (head t)
  if j%3 = 0 then 0 else
    if w + low t - c + pairPrice t j = 0 then
      X.2.2.1 (side t j) (dest a k)
    else 0

def filtered (a : Scan F) :=
  scatter a.1.2.1.1.1 (dest a) (value a) (fun _ => 0)

def contacts (a : Segment F) :=
  tab (fun _ => 0) (total a.1.1) (fun j => filtered (a,j))

def project (X : ArrayIn F) : ArrayIn F :=
  (X.1,X.2.1,contacts (align X),X.2.2.2)

def draft (X : ArrayIn F) := plan (project X)
def weight (X : ArrayIn F) := Batch.tally (draft X)
def issue (X : ArrayIn F) := Batch.run (draft X)

theorem value_fixed :
    Fixed F (fun a : Scan F × ℕ => value a.1 a.2) := by
  let h := Fixed.var (F:=F) (X:=Scan F × ℕ)
  let t := fun a : Scan F × ℕ => a.1.1.1.1
  let j := fun a : Scan F × ℕ => a.1.2
  have q : Fixed F t := h.fst.fst.fst.fst
  have u : Fixed F j := h.fst.snd
  have v : Fixed F (fun a => step (t a) (j a/3)) := by circuit
  have e : Fixed F (fun a => head (t a)) := by circuit
  have l : Fixed F (fun a => side (t a) (j a)) := by circuit
  have y : Fixed F (fun a => lastDepth (t a)) := by circuit
  have m : Fixed F (fun a => low (t a)) := fixed_wage q y e
  have b := fixed_wage q v e
  have w : Fixed F (fun a => pairPrice (t a) (j a)) := fixed_wage q v l
  have r : Fixed F (fun a : Scan F × ℕ =>
      Bundle.price a.1.1.1.2.1.1 (pos a.1 a.2)) := by circuit
  have z : Fixed F (fun a : Scan F × ℕ =>
      a.1.1.1.2.2.1 (side (t a) (j a)) (dest a.1 a.2)) := by circuit
  exact Fixed.by_test (t:=fun a => j a % 3 = 0) (by circuit) (Fixed.lit 0)
    (Fixed.by_test ((((r.plus m).minus b).plus w).sameInt (Fixed.int 0)) z (Fixed.lit 0))

theorem paid_filtered {a : ι → Scan F} (u : Budget T)
    (w : ∀ i, ((a i).1.2.1.1.1:ℝ) ≤ T i) :
    Paid F a (filtered ∘ a) T :=
  pay_scatter (show Fixed F (fun x : Scan F => x.1.2.1.1.1) by circuit)
    (show Fixed F (fun x : Scan F × ℕ => dest x.1 x.2) by circuit)
    value_fixed (Fixed.lit 0).empty u w

end NR15.Flag.Ordered.Pale.Slip

