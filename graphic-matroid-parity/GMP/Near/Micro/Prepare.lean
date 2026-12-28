import GMP.Near.Micro.Lookup

/-!
# Scalar operations on compact predecessor indices

The two lookups share the universal tables. The only full keys
needed after the initial lookup are its immediate neighbors.
-/

namespace GMP.Near.Micro.Pred

open GMP.Cost GMP.Queries.Digit GMP.Near.Fixed

abbrev Catalog := Tile × Guide.Lookup
/-- Marking mask, compact string, length, threshold. -/
abbrev Args := ℕ × ℕ × ℕ × ℕ
abbrev Probe := Catalog × Args

def initial (k : ℕ) (v : Probe) :=
  let c := extract k (v.1.1,v.2.1,v.2.2.2.2)
  Guide.rank v.1.2 v.2.2.2.1 v.2.2.1 c.1

def initialFormula (k : ℕ) : Formula Bit (initial k) :=
  (Formula.focus (h := fun v : Probe => (v.1.1,v.2.1,v.2.2.2.2))
    (by certify_cost) (extractFormula k)).save
    (e := fun z : Probe × Word => Guide.rank z.1.1.2 z.1.2.2.2.1 z.1.2.2.1 z.2.1) (by fixed_formula)

/-- Mode, the key, and two inputs for the first differing position. -/
abbrev Hint := ℕ × ℕ × ℕ × ℕ

def hint (a x i l r : ℕ) : Hint :=
  if 0 < i ∧ x ≤ l then (1,l,x,l)
  else if i < a ∧ r < x then (2,r,r,x)
  else (0,x,0,0)

abbrev Pairing := Probe × Hint
abbrev Group := Pairing × Word × ℕ

def together (k : ℕ) (v : Pairing) :=
  let q := v.1
  (extract k (q.1.1,q.2.1,v.2.2.1),
   difference k (q.1.1,v.2.2.2))

def togetherFormula (k : ℕ) : Formula Bit (together k) :=
  (Formula.focus (h := fun v : Pairing => (v.1.1.1,v.1.2.1,v.2.2.1))
    (by certify_cost) (extractFormula k)).pair
    (Formula.focus (h := fun v : Pairing => (v.1.1.1,v.2.2.2))
      (by certify_cost) (differenceFormula k))

def clip (v : Group) := v.1.1.2.1%(v.2.2*2)

def finish (v : (Group × ℕ) × Word) :=
  let z := v.1.1
  let s := v.2.2
  let c := z.2.1.1
  let m := z.1.2.1
  let t := if m = 1 then trim c s else if m = 2 then raise c s else c
  let p := z.1.1
  Guide.rank p.1.2 p.2.2.2.1 p.2.2.1 t

def compute (k : ℕ) (v : Pairing) :=
  let u := (v,together k v)
  let d := clip u
  finish ((u,d),extract k (v.1.1.1,d,0))

def computeFormula (k : ℕ) : Formula Bit (compute k) := by
  let first : Formula Bit clip := by fixed_formula
  let last : Formula Bit finish := by fixed_formula
  let trimCode := Formula.focus (h := fun z : Group × ℕ => (z.1.1.1.1.1,z.2,(0 : ℕ)))
    (by certify_cost) (extractFormula k)
  exact (togetherFormula k).save (first.save (trimCode.save last))

end GMP.Near.Micro.Pred
