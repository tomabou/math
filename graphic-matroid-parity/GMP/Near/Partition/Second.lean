import GMP.Near.Partition.Scan

/-!
# Second-coordinate sheets

There is a scalar clip per station. Disabled stations have a harmless
owner zero and are never published. All positions retain their row
number by quotient, avoiding a separate compacting pass.
-/

namespace GMP.Near.Partition

open GMP.Cluster GMP.Cost GMP.Near.Fixed GMP.Near.Visit GMP.Near.Codec GMP.Near.Route
open GMP.Near.Archive GMP.Reduction.ArrayCode

abbrev Both (k : ℕ) := First k × Layer k

def Both.x {k : ℕ} (z : Both k) := z.1.x
def Both.y {k : ℕ} (z : Both k) := z.2.frame z.1.1.config

def channel (t : Stop) := if t.2.1 then Codec.list t else 0

def secondOwner (f : Bool) (k : ℕ) (v : First k × ℕ) := channel (stop f k v)
def secondRow (k : ℕ) (v : First k × ℕ) := row v.1.1.1 (v.2/v.1.L)

def secondClip {k : ℕ} (f : Bool) (z : First k) (i : ℕ) : Clip k :=
  (secondOwner f k (z,i),right (secondRow k (z,i)))

def secondSize (k : ℕ) (z : First k) := z.1.M*z.L

structure StoredBoth {k : ℕ} (f : Bool) (z : Both k) : Prop where
  first : Primary f z.1
  built : Prepared z.1.1.config z.1.columns f z.2
  sheet : Exact (secondSize k z.1) (secondClip f z.1) z.2.1

section Syntax
variable {F : Type} [Field F] [DecidableEq F]

def ownerFormula (f : Bool) (k : ℕ) : Formula F (secondOwner f k) := by
  change Formula F (fun v : First k × ℕ =>
    let t := stop f k v
    if t.2.1 then Codec.list t else 0)
  fixed_formula [stopFormula (F := F) f k]

def secondRowFormula (k : ℕ) : Formula F (secondRow k) := by
  change Formula F (fun v : First k × ℕ =>
    let n := stations k v.1.1.2.2.2.1
    let r := v.2/n
    rowValue k (v.1.1.1,r))
  fixed_formula [rowFormula (F := F) k]

def secondFormula (f : Bool) (k : ℕ) :
    Formula F (fun v : First k × ℕ => secondClip f v.1 v.2) :=
  Formula.pair (ownerFormula f k)
    (Formula.comp (h := fun r : Row k => right r) (secondRowFormula k)
      (Formula.pure (payloadScalar k) (.snd (.snd .arg))))

def sizeFormula (k : ℕ) : Formula F (secondSize k) := by
  change Formula F (fun v : First k => v.1.1.2.2.size*stations k v.1.2.2.2.1)
  fixed_formula

variable (F) in
def secondSheet (f : Bool) (k : ℕ) :=
  table (sizeFormula (F := F) k) (secondFormula f k) (dummy k)

theorem checkedSecondSheet (f : Bool) (k : ℕ) :
    Checked F (fun z => keep z (secondSheet F f k z)) :=
  checkedTable (sizeFormula k) (secondFormula f k) _

end Syntax

variable {k i : ℕ} {z : First k} {u : Both k} {f : Bool}

theorem Primary.column_eq (_h : Primary f z) : z.columns = listCount z.x := by
  unfold First.columns listCount
  rw [Nat.mul_assoc]

theorem Primary.second_lt (h : Primary f z) (hi : i < secondSize k z) :
    secondOwner f k (z,i) < z.columns := by
  unfold secondOwner channel
  split
  next yes =>
    rw [h.column_eq]
    exact (h.scan hi).valid yes
  exact h.columns

theorem Primary.validSecond {a : Sheet k} (h : Primary f z)
    (e : Exact (secondSize k z) (secondClip f z) a) :
    ValidInput (z.1.config,z.columns,a) := by
  refine ⟨h.built.setup,?_⟩
  intro i hi
  have lt : i < secondSize k z := hi.trans_eq e.size
  have rowOK := h.setup.rows (i/z.L) (Archive.idiv lt (stations_pos ..))
  simp only [Archive.clip,get_at e lt]
  refine ⟨h.second_lt lt,?_⟩
  rw [h.config]
  exact legal_right rowOK

theorem StoredBoth.owner (h : StoredBoth f u) (hi : i < secondSize k u.1) :
    (u.2.entry i).1.1 = channel (stop f k (u.1,i)) :=
  congrArg Prod.fst (get_at h.sheet hi)

theorem StoredBoth.payload (h : StoredBoth f u) (hi : i < secondSize k u.1) :
    (u.2.entry i).2 = right (row u.1.1.1 (i/u.1.L)) :=
  congrArg Prod.snd (get_at h.sheet hi)

theorem StoredBoth.loaded (h : StoredBoth f u) (hi : i < secondSize k u.1) :
    Loaded u.y u.1.columns f (u.2.entry i) := h.built.loaded (hi.trans_eq h.sheet.size.symm)

theorem StoredBoth.wider (h : StoredBoth f u) : u.x.a.size < u.y.a.size := by
  have a : u.x.a.size*160 < u.y.a.size := h.built.occupied
  omega

end GMP.Near.Partition
