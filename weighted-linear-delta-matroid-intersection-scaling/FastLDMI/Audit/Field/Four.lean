import FastLDMI.Audit.Field.Link

/-!
Elimination using only a one-input zero oracle. The output of a
preceding expression can be consumed without copying it first.

* A nonzero flag performs the test and compares the returned bit.
* A reciprocal loads one, tests, branches and either returns zero or
  divides by the nonzero argument.
* Midpoint operations read the stored half width.

Each of these four cases uses the unit for the intervening transfer
to pay for the extra elementary action. The syntax fixes this choice.
-/
namespace FastLDMI.Audit.FieldCheck
open MM MM.Schur

variable {F : Type} [Field F] [DecidableEq F]

def execute (z : F → Bool) (s : Seed) {A B : Type} {f : A → B}
    (p : Op F f) (x : A) : Result B :=
  match p with
  | .basic c => c.run x
  | .invert => ⟨if z x then 0 else 1/x, 1+1+1+1⟩
  | .nonzero => ⟨decide (z x = false), 1+1⟩
  | .bit => ⟨if x then 1 else 0,1+1⟩
  | .both => ⟨x.1 && x.2,1⟩
  | .tag p => ⟨decide (p = x),1⟩
  | .same => ⟨decide (x.1.val = x.2.val),1⟩
  | .equal => ⟨decide (x.1 = x.2),1⟩
  | .length => ⟨x.length,1⟩
  | .pick => ⟨if x.1 then x.2.1 else x.2.2,1+1⟩
  | .embed p => ⟨atHalf p x,1+1+1⟩
  | .separate => ⟨splitHalf x,1+1+1+1+1+2⟩
  | .pair u v =>
    let a := execute z s u x
    let b := execute z s v x
    ⟨(a.value,b.value),a.cost+b.cost+2⟩
  | .seq u v =>
    let a := execute z s u x
    let b := execute z s v a.value
    ⟨b.value,a.cost+b.cost+(if wired v then 0 else 1)⟩
  | @Op.tab _ _ _ _ _ n _ u =>
    let r := tabulate (Bound.given n) fun i => execute z s u (x,i)
    ⟨r.value,1+r.cost⟩
  | @Op.sum _ _ _ _ n _ u =>
    let r := addUp (Bound.given n) fun i => execute z s u (x,i)
    ⟨r.value,1+r.cost⟩
  | @Op.product _ _ _ L _ _ _ _ _ _ _ =>
    let r := s.run L x.1 x.2
    ⟨Matrix.of r.value,1+1+r.cost⟩

end FastLDMI.Audit.FieldCheck
