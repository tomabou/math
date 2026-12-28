import GMP.Near.Tiny.Find

/-!
# Computing both possible retries

The first state drops one stale occurrence. The second merges
the selected color with the current exclusion or starts an
exclusion if one was not yet set.
-/

namespace GMP.Near.Micro

open GMP.Cost GMP.Queries.Digit GMP.Near.Fixed

def Code.word {X : Type} {w p n : X → ℕ} {v : X → ℕ → ℕ}
    (base : Code w p) (num : Code w n) (limit : Poly w n)
    (value : Code (extended w) (fun z : X × ℕ × ℕ => v z.1 z.2.1)) :
    Code w (fun x => encode (p x) (v x) (n x)) := by
  let r : X × ℕ × ℕ → ℕ := extended w
  let i : Code r (fun z => z.2.1) := Code.fixed _ (by fixed_formula)
  let acc : Code r (fun z => z.2.2) := Code.fixed _ (by fixed_formula)
  let b : Code r (fun z => p z.1) :=
    (base.left (ℕ × ℕ)).weaken fun _ => Nat.le_add_right _ _
  let next := acc.add ((b.pow i (Poly.index w)).mul value)
  exact num.indexed limit (Code.number _ 0) next

end GMP.Near.Micro

namespace GMP.Near.Tiny

open GMP.Near.Micro GMP.Cost GMP.Queries.Digit GMP.Near.Fixed

abbrev Edit := Probe × Hit
def editSize (x : Edit) := size x.1

def nextColor (c y : ℕ) := if c = 0 then y else c
def renew (c y v : ℕ) := if v = y then nextColor c y else v
def erase (j i v : ℕ) := if i+1 = j then 0 else v

def digit (b : Bool) (x : Edit) (i : ℕ) :=
  let v := field (radix x.1.1) x.1.2.1 i
  if i%5 = 4 then
    if b then renew (excluded x.1.2) x.2.2 v else erase x.2.1 (i/5) v
  else v

def rewriteState (b : Bool) (x : Edit) := Micro.encode (radix x.1.1) (digit b x) (x.1.1.1*5)

def digitCode (b : Bool) :
    Code (extended editSize) (fun z : Edit × ℕ × ℕ => digit b z.1 z.2.1) := by
  let w : Edit × ℕ × ℕ → ℕ := extended editSize
  let i : Code w (fun z => z.2.1) := Code.fixed _ (by fixed_formula)
  let s : Code w (fun z => z.1.1.2.1) := Code.fixed _ (by fixed_formula)
  let p : Code w (fun z => radix z.1.1.1) := Code.fixed _ (by fixed_formula)
  let v := s.digit p i (Poly.index editSize)
  let pair := (Code.fixed w (f := fun _ => b) (by fixed_formula)).both v
  unfold digit
  exact pair.after (g := fun z =>
    if z.1.2.1%5 = 4 then
      if z.2.1 then renew (excluded z.1.1.1.2) z.1.1.2.2 z.2.2
      else erase z.1.1.2.1 (z.1.2.1/5) z.2.2
    else z.2.2) (by fixed_formula)

def editCode (b : Bool) : Code editSize (rewriteState b) := by
  let p : Code editSize (fun x => radix x.1.1) := Code.fixed _ (by fixed_formula)
  let n : Code editSize (fun x => x.1.1.1*5) := Code.fixed _ (by fixed_formula)
  exact p.word (v := digit b) n
    ((rowPoly.times 5).change (fun x : Edit => x.1.1) (fun _ => le_rfl)) (digitCode b)

end GMP.Near.Tiny
