import GMP.Near.Tiny.Resolve
import GMP.Near.Tiny.Price

/-!
# Persistent small-list data

The local color words survive numerical epochs. The immutable
predecessor and finite transition tables are also shared across
all epochs.
-/

namespace GMP.Near.Tiny

open GMP.Cost GMP.Near.Fixed GMP.Reduction.ArrayCode GMP.Queries.Digit

abbrev Kit := Table × Short.Search
abbrev Tape := Kit × Words
abbrev SeedData := Shape × Short.Job

def base (k : ℕ) : SeedData → Run Kit :=
  Fixed.both (fun z => generate z.1) (fun z => Short.buildIndex k z.2)

def first (z : SeedData × Kit) := start (z.1.1,z.2.2.1.2)

def setup (k : ℕ) := Fixed.stage (base k) first

theorem checkedBase (k : ℕ) : Checked Bit (fun x => keep x (base k x)) :=
  checkedBoth (checkedLeft checkedGenerate) (checkedRight (Short.checkedIndex k))

theorem checkedFirst : Checked Bit (fun z => keep z (first z)) := by
  have a : Move Bit (fun z : SeedData × Kit =>
      ((z.1.2,z.2.1,z.2.2.1.1,z.2.2.2),z.1.1,z.2.2.1.2)) := by certify_cost
  have b : Move Bit (fun z : (Short.Job × Table × Micro.Pred.Catalog × Array Short.Codes) ×
      Shape × Short.Library => ((z.2.1,z.1.1),z.1.2.1,(z.1.2.2.1,z.2.2),z.1.2.2.2)) := by
    certify_cost
  exact checkedFocus a b (fun _ => rfl) checkedStart

theorem checkedSetup (k : ℕ) : Checked Bit (fun x => keep x (setup k x)) :=
  checkedStage (checkedBase k) checkedFirst

structure Stored (k : ℕ) (y : Bins.Feed) (z : Bins.Depot) (d : Shape) (x : Kit) : Prop where
  table : Built d x.1
  index : ∃ s, Short.Indexed s k d.1 y z x.2

def Stable {E : Type} (d : Shape) (x : Kit) (S : Bins.Snapshot E) (v : Tape) :=
  v.1 = x ∧ Valid d x.2.1.2 S v.2

def charge (d : Shape) (x : Kit) (C : ℕ) (v : Tape) := bank d x.2.1.2 C v.2

def budget (d : Shape) (s p q : ℕ) (z : Bins.Depot) :=
  work d p + Short.costSize s d.1 q z+1

end GMP.Near.Tiny
