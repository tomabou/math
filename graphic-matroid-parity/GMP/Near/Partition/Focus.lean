import GMP.Near.Partition.Preparation

/-!
# Exposing the catalog context

The forward and inverse moves account for every array exactly once.
In particular both frames refer to the same physical store. The
inverse move also restores the tables needed to publish raw rows.
-/

namespace GMP.Near.Partition

open GMP.Cluster GMP.Cost GMP.Near.Fixed GMP.Near.Visit GMP.Near.Codec GMP.Near.Route
open GMP.Near.Archive GMP.Near.Sample GMP.Reduction.ArrayCode

abbrev Core := Tape × Virtual.Journal × Tape × Array ℕ
abbrev Keys := Core × Cascade.Atlas
abbrev Rest (k : ℕ) := Sheet k × (Tape × Tape) × Array ℕ × Array ℕ
abbrev Sections (k : ℕ) := Rest k × Keys

abbrev ExtraData (k : ℕ) := (ℕ × ℕ × ℕ × ℕ) × Array (Row k) × Header × Rest k × Rest k

def splitLayer {k : ℕ} (l : Layer k) : Sections k :=
  let d := l.2.1
  ((l.1,d.1,d.2.1.2.1,d.2.2.2),
    (d.2.1.1,d.2.1.2.2.1,d.2.1.2.2.2,d.2.2.1),l.2.2)

def joinLayer {k : ℕ} (v : Sections k) : Layer k :=
  let d := v.2.1
  (v.1.1,(v.1.2.1,(d.1,v.1.2.2.1,d.2.1,d.2.2.1),d.2.2.2,v.1.2.2.2),v.2.2)

abbrev Separated (k : ℕ) := Near.Source k × Header × Sections k × Sections k

def sections {k : ℕ} (v : Built k) : Separated k :=
  (v.1,v.2.1,splitLayer v.2.2.1,splitLayer v.2.2.2)

def combined {k : ℕ} (v : Separated k) : Built k :=
  (v.1,v.2.1,joinLayer v.2.2.1,joinLayer v.2.2.2)

def separate {k : ℕ} (v : Separated k) : ExtraData k × Cascade.Directory.Context :=
  let h := (v.2.1.1,v.2.1.2.2.2.1,v.2.1.2.2.1)
  ((v.1.1,v.1.2.2,v.2.1,v.2.2.1.1,v.2.2.2.1),
    ((h,v.2.2.1.2.1),v.2.2.1.2.2),(h,v.1.2.1,v.2.2.2.2.1),v.2.2.2.2.2)

def restore {k : ℕ} (v : ExtraData k × Cascade.Directory.Context) : Separated k :=
  ((v.1.1,v.2.2.1.2.1,v.1.2.1),v.1.2.2.1,
    (v.1.2.2.2.1,v.2.1.1.2,v.2.1.2),v.1.2.2.2.2,v.2.2.1.2.2,v.2.2.2)

def context {k : ℕ} (z : Both k) : Cascade.Directory.Context :=
  (((z.x.1,z.x.2.2),z.1.2.2.2),z.y,z.2.2.2)

section Syntax
variable {F : Type}

theorem moveSplit (k : ℕ) : Move F (splitLayer (k := k)) := by
  unfold splitLayer
  certify_cost

theorem moveJoin (k : ℕ) : Move F (joinLayer (k := k)) := by
  unfold joinLayer
  certify_cost

theorem moveSeparate (k : ℕ) : Move F (separate (k := k)) := by
  unfold separate
  certify_cost

theorem moveRestore (k : ℕ) : Move F (restore (k := k)) := by
  unfold restore
  certify_cost

theorem moveContext (k : ℕ) : Move F (fun v : Built k => separate (sections v)) :=
  .comp (.split .arg (.split .arg (.split (moveSplit k) (moveSplit k)))) (moveSeparate k)

theorem moveBack (k : ℕ) :
    Move F (fun v : ExtraData k × Cascade.Directory.Context => combined (restore v)) :=
  .comp (moveRestore k) (.split .arg (.split .arg (.split (moveJoin k) (moveJoin k))))

variable [Field F] [DecidableEq F]

theorem checkedContext {Y : Type} {p : Cascade.Directory.Context → Run Y}
    (k : ℕ) (a : Checked F (fun z => keep z (p z))) :
    Checked F (fun v : Built k => keep v (p (context (expand v)))) :=
  checkedFocus (p := p) (moveContext k) (moveBack k) (fun _ => rfl) a

end Syntax

variable {k : ℕ} {z : Both k} {f : Bool}

theorem StoredBoth.ready (h : StoredBoth f z) :
    Cascade.Directory.Ready (context z) z.1.1.R z.1.1.config.K :=
  ⟨h.first.built.sound.toReady,h.first.built.atlas,h.built.atlas⟩

end GMP.Near.Partition
