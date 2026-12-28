import GMP.Near.Partition.Physical

/-!
# Materializing the graph and its query index

Every one of the outputs is computed from the same two stored
layers. Its construction reuses the single physical store.
-/

namespace GMP.Near.Partition

open GMP.Cluster GMP.Cost GMP.Near.Fixed GMP.Near.Archive GMP.Reduction.ArrayCode

abbrev State (k : ℕ) := Layers k × Cascade.Directory.State
abbrev Tables := Cascade.Directory.State × Typed.Arrays × Sample.Tape
abbrev Raw (k : ℕ) := Layers k × Tables

def pack {k : ℕ} (v : Raw k) : Graph × State k :=
  (Typed.assemble v.2.2.1 v.2.2.2,v.1,v.2.1)

def layoutTables {k : ℕ} (p : Cascade.Directory.Context → Run Cascade.Directory.State)
    (q : Typed.Mode → Run Typed.Arrays) (r : Both k → Run Sample.Tape) (f : Bool) :=
  Fixed.both (fun v : Built k => p (context (expand v)))
    (Fixed.both (fun v => q (f,(expand v).y)) (fun v => r (expand v)))

def assemble {k : ℕ} (p : Near.Source k → Run (Layers k)) (q : Built k → Run Tables)
    (s : Near.Source k) :=
  let y := stage p q s
  (pack y.1,y.2)

section Syntax
variable {F : Type} [Field F] [DecidableEq F]

variable (F) in
def tables (f : Bool) (k : ℕ) :=
  layoutTables (Cascade.Directory.setup F) (Typed.build F) (publish F f k) f

variable (F) in
def build (f : Bool) (k : ℕ) :=
  assemble (layers F f k) (tables F f k)

theorem checkedMode {p : Typed.Mode → Run Typed.Arrays} (f : Bool)
    (h : Checked F (fun v => keep v (p v))) :
    Checked F (fun v : Cascade.Directory.Context => keep v (p (f,v.y))) := by
  have a : Move F (fun v : Cascade.Directory.Context => ((v.1,v.2.2),f,v.2.1)) := by
    certify_cost
  have b : Move F (fun v : ((Cascade.Directory.Slice × Cascade.Atlas) × Cascade.Atlas) × Typed.Mode =>
    (v.1.1,v.2.2,v.1.2)) := by certify_cost
  exact checkedFocus (p := p) a b (fun _ => rfl) h

theorem checkedLayoutTables {k : ℕ}
    {p : Cascade.Directory.Context → Run Cascade.Directory.State}
    {q : Typed.Mode → Run Typed.Arrays} {r : Both k → Run Sample.Tape} (f : Bool)
    (a : Checked F (fun v => keep v (p v))) (b : Checked F (fun v => keep v (q v)))
    (c : Checked F (fun v => keep v (r v))) :
    Checked F (fun v => keep v (layoutTables p q r f v)) :=
  checkedBoth (checkedContext k a) (checkedBoth
    (checkedContext (p := fun v => q (f,v.y)) k (checkedMode f b)) (checkedExpand c))

theorem checkedTables (f : Bool) (k : ℕ) : Checked F (fun z => keep z (tables F f k z)) :=
  checkedLayoutTables (p := Cascade.Directory.setup F) (q := Typed.build F) (r := publish F f k)
    f Cascade.Directory.checkedSetup Typed.checkedBuild (checkedPublish f k)

theorem checkedAssemble {k : ℕ} {p : Near.Source k → Run (Layers k)} {q : Built k → Run Tables}
    (a : Checked F (fun v => keep v (p v))) (b : Checked F (fun v => keep v (q v))) :
    Checked F (fun v => keep v (assemble p q v)) := by
  have move : Move F (pack (k := k)) := by unfold pack Typed.assemble; certify_cost
  exact checkedTrim (checkedStage a b) move

theorem checkedBuild (f : Bool) (k : ℕ) : Checked F (fun z => keep z (build F f k z)) :=
  checkedAssemble (p := layers F f k) (q := tables F f k)
    (checkedLayers f k) (checkedTables f k)

end Syntax

end GMP.Near.Partition
