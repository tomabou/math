import GMP.Near.Partition.First

/-!
# Reading a station or an offer from one stored layer

Only the scalar clip and the two scalar offsets are fetched. Both
large tables are passed as read-only views.
-/

namespace GMP.Near.Partition

open GMP.Cluster GMP.Cost GMP.Near.Fixed GMP.Near.Visit GMP.Near.Codec GMP.Near.Route
open GMP.Near.Archive GMP.Reduction.ArrayCode

abbrev Place (k : ℕ) := Config × Layer k × ℕ × ℕ
abbrev ReadPlace (k : ℕ) := Place k × Clip k

def placeClip (k : ℕ) (v : Place k) := Archive.get k (v.2.1.1,v.2.2.1)

def scanRow (f : Bool) (k : ℕ) (v : Place k) :=
  Codec.scan f k (v.2.1.frame v.1,v.2.1.entry v.2.2.1,v.2.2.2)

def offerRow (f : Bool) (k : ℕ) (v : Place k) :=
  Codec.emit f true k (v.2.1.frame v.1,v.2.1.entry v.2.2.1,v.2.2.2)

def usingClip {k : ℕ} (v : ReadPlace k) : StopArgs k :=
  let j := v.1.2.2.1*arity k
  let l := v.1.2.2.1*Archive.width k
  let a := v.1.2.1.2.1
  let t := (v.2.1,(j,a.1.1),l,a.2.2.2)
  (v.1.2.1.frame v.1.1,(t,v.2.2),v.1.2.2.2)

section Syntax
variable {F : Type} [Field F] [DecidableEq F]

def placeClipFormula (k : ℕ) : Formula F (placeClip k) :=
  Formula.focus (f := Archive.get k) (.pair (.fst (.fst (.snd .arg))) (.fst (.snd (.snd .arg))))
    (getFormula k)

def useFormula {Z : Type} {k : ℕ} {p : StopArgs k → Z} (a : Formula F p) :
    Formula F (fun x : ReadPlace k => p (usingClip x)) := by
  change Formula F (fun v : ReadPlace k =>
    let j := v.1.2.2.1*arity k
    let l := v.1.2.2.1*Archive.width k
    p (v.1.2.1.frame v.1.1,
      ((v.2.1,(j,v.1.2.1.2.1.1.1),l,v.1.2.1.2.1.2.2.2),v.2.2),v.1.2.2.2))
  fixed_formula [a]

def scanRowFormula (f : Bool) (k : ℕ) : Formula F (scanRow f k) :=
  Formula.save (placeClipFormula k) (useFormula (scanFormula f k))

def offerRowFormula (f : Bool) (k : ℕ) : Formula F (offerRow f k) :=
  Formula.save (placeClipFormula k) (useFormula (emitFormula f true k))

end Syntax

def stop (f : Bool) (k : ℕ) (v : First k × ℕ) :=
  let n := v.1.L
  let r := v.2/n
  let j := v.2%n
  scanRow f k (v.1.1.config,v.1.2,r,j)

def stopFormula {F : Type} [Field F] [DecidableEq F] (f : Bool) (k : ℕ) :
    Formula F (stop f k) := by
  change Formula F (fun v : First k × ℕ =>
    let n := stations k v.1.1.2.2.2.1
    let r := v.2/n
    let j := v.2%n
    scanRow f k ((v.1.1.2,v.1.1.1.2.1),v.1.2,r,j))
  fixed_formula [scanRowFormula (F := F) f k]

variable {k i r j : ℕ} {z : First k} {f : Bool}

theorem stations_pos (k H : ℕ) : 0 < stations k H :=
  Nat.mul_pos (Nat.mul_pos (arity_pos _) (Nat.succ_pos _)) (by decide)

theorem Primary.scan (h : Primary f z) (hi : i < z.1.M*z.L) :
    Described z.x (z.2.entry (i/z.L)) f (stop f k (z,i)) :=
  (h.loaded (Archive.idiv hi (stations_pos ..))).scan h.built.sound h.built.fit
    (Archive.imod _ (stations_pos ..))

theorem stop_at (z : First k) (f : Bool) (r : ℕ) (hj : j < z.L) :
    stop f k (z,r*z.L+j) = Codec.scan f k (z.x,z.2.entry r,j) := by
  simp only [stop,pair_div _ hj,pair_mod _ hj]
  rfl

end GMP.Near.Partition
