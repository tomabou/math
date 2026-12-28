import GMP.Near.Partition.Second

/-!
# Constructing both partitions

The header and the two layers are the only results of this phase.
The physical hierarchy has a single owner even while constructing
the second set of catalogs.
-/

namespace GMP.Near.Partition

open GMP.Cluster GMP.Cost GMP.Near.Fixed GMP.Near.Visit GMP.Near.Codec GMP.Near.Route
open GMP.Near.Archive GMP.Reduction.ArrayCode

abbrev Layers (k : ℕ) := Header × Layer k × Layer k
abbrev Built (k : ℕ) := Near.Source k × Layers k

def expand {k : ℕ} (z : Built k) : Both k := (((z.1,z.2.1),z.2.2.1),z.2.2.2)

def secondInput {k : ℕ} (v : (First k × Sheet k) × ℕ) : Archive.Input k :=
  (v.1.1.1.config,v.2,v.1.2)

def secondStage {k : ℕ} (p : First k → Run (Sheet k)) (a : First k × Sheet k → Run ℕ)
    (q : Archive.Input k → Run Output) :=
  stage p (Fixed.pass a (fun z => q (secondInput z)))

def phases {k : ℕ} (a : Near.Source k → Run Header) (p : Base k → Run (Layer k))
    (q : First k → Run (Layer k)) :=
  stage a (stage p q)

section Syntax
variable {F : Type} [Field F] [DecidableEq F]

def columnFormula (k : ℕ) : Formula F (fun v : First k × Sheet k => v.1.columns) := by
  change Formula F (fun v : First k × Sheet k => v.1.2.2.1.2.1.1.size*160)
  fixed_formula

variable (F) in
def second (f : Bool) (k : ℕ) :=
  secondStage (secondSheet F f k) (columnFormula (F := F) k).run (prepare F f k)

variable (F) in
def layers (f : Bool) (k : ℕ) := phases (measure F k) (first F f k) (second F f k)

theorem checkedSecondInput {k : ℕ} {q : Archive.Input k → Run Output}
    (b : Checked F (fun z => keep z (q z))) :
    Checked F (fun z => keep z (q (secondInput z))) := by
  have move : Move F (fun z : (First k × Sheet k) × ℕ =>
      ((z.1.1.1.1.1,z.1.1.1.1.2.2,z.1.1.2),secondInput z)) := by
    simp only [secondInput,Base.config]
    certify_cost
  have back : Move F (fun z : ((ℕ × ℕ × ℕ × ℕ) × Array (Row k) × Layer k) × Archive.Input k =>
      (((((z.1.1,z.2.1.2,z.1.2.1),z.2.1.1),z.1.2.2),z.2.2.2),z.2.2.1)) := by
    certify_cost
  exact checkedFocus (p := q) move back (fun _ => rfl) b

theorem checkedSecondStage {k : ℕ} {p : First k → Run (Sheet k)}
    (a : Formula F (fun v : First k × Sheet k => v.1.columns))
    {q : Archive.Input k → Run Output}
    (start : Checked F (fun z => keep z (p z))) (b : Checked F (fun z => keep z (q z))) :
    Checked F (fun z => keep z (secondStage p a.run q z)) :=
  checkedStage start (checkedCompute a (checkedSecondInput b))

theorem checkedSecond (f : Bool) (k : ℕ) : Checked F (fun z => keep z (second F f k z)) :=
  checkedSecondStage (p := secondSheet F f k) (q := prepare F f k)
    (columnFormula k) (checkedSecondSheet f k) (checkedPrepare f k)

theorem checkedLayers (f : Bool) (k : ℕ) : Checked F (fun z => keep z (layers F f k z)) :=
  checkedStage (checkedMeasure k) (checkedStage (checkedFirst f k) (checkedSecond f k))

end Syntax

end GMP.Near.Partition
