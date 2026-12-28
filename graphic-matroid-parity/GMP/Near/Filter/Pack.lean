import GMP.Near.Filter.Parity

/-!
# Numerical data supplied for one epoch

The additional channels describe the numerical test of an actual
representative. Its raw parity and the local color exclusion are
handled separately. Row coordinates remain fixed during an epoch.
A query supplies one threshold per channel, with strict comparison.
-/

namespace GMP.Near.Filter

open GMP.Cost GMP.Queries.Digit GMP.Reduction.ArrayCode
open GMP.Near.Short (Menu Columns)
open GMP.Near.Aggregate (Choice)

abbrev Axis (E : Type) := E × ℕ × Bins.Row
abbrev Cut (E : Type) := E × ℕ × ℕ × Choice × Columns
abbrev Probe (E : Type) := E × Bins.Row × Choice × Columns

structure Pack (E : Type) where
  k : ℕ
  axis : Axis E → Run ℕ
  axis_checked : Checked Bit (fun v => keep v (axis v))
  cut : Cut E → Run ℕ
  cut_checked : Checked Bit (fun v => keep v (cut v))
  test : Probe E → Run Bool
  test_checked : Checked Bit (fun v => keep v (test v))

variable {E : Type}

abbrev Descriptor := Bins.Row → ℕ → ℕ

def Encoded (p : Pack E) (S : Bins.Snapshot E) (s : Bins.File) (f : Descriptor) (C : ℕ) :=
  ∀ e, S.valid e → ∀ j < Bins.entries s, ∀ i < p.k,
    let z := p.axis (e,i,Bins.record s j)
    z.1 = f (Bins.record s j) i ∧ z.2 ≤ C

def accepted (U : Menu) (q : Choice) (rev : Bool) (c : Columns) (r : Bins.Row) :=
  U.choose q rev c r.2.1 r.2.2

structure Offered (p : Pack E) (s : Bins.File) (f : Descriptor)
    (U : Menu) (q : Choice) (rev : Bool) (c : Columns) (e : E) (C : ℕ) : Prop where
  cuts : ∀ j < Bins.entries s, ∀ i < p.k, (p.cut (e,i,Bins.owner s j,q,c)).2 ≤ C
  test : ∀ j < Bins.entries s, let z := p.test (e,Bins.record s j,q,c)
    (z.1 = true ↔ accepted U q rev c (Bins.record s j)) ∧ z.2 ≤ C
  same : ∀ j < Bins.entries s, ∀ l < Bins.entries s, Bins.owner s j = Bins.owner s l →
    let r := Bins.record s j
    let u := Bins.record s l
    Short.rawBit rev r.2.2 c = Short.rawBit rev u.2.2 c →
    (∀ i < p.k, let t := (p.cut (e,i,r.1,q,c)).1
      f r i < t ↔ f u i < t) →
    (accepted U q rev c r ↔ accepted U q rev c u)

end GMP.Near.Filter
