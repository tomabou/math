import FastLDMI.AxisInventory.Widths
import FastLDMI.Audit.Field.Primitive

/-! Coverage is a property of all constructor sites, including unchosen arms. -/

namespace FastLDMI.AxisInventory
open LDMI Audit.FieldCheck

variable {K W A B I J : Type} {o : Ops K W} {f : A → B} {D : Dimensions}

def preparedAtom (D : Dimensions) (p : Atom o f) : Prop :=
  match p with
  | @Atom.right _ _ _ X _ => Stored D X
  | _ => True

/-- Only a right injection or a sum elimination needs a left width.
The program inspector below constructs proofs of this judgment. -/
inductive Ready (D : Dimensions) {K W : Type} {o : Ops K W} :
    {A B : Type} → {f : A → B} → Code o f → Prop where
  | atom {A B} {f : A → B} (a : Atom o f) :
      preparedAtom D a → Ready D (.atom a)
  | reciprocal : Ready D (Code.reciprocal (o := o))
  | pair {A B C} {f : A → B} {g : A → C} (p : Code o f) (q : Code o g) :
      Ready D p → Ready D q → Ready D (.pair p q)
  | seq {A B C} {f : A → B} {g : B → C} (p : Code o f) (q : Code o g) :
      Ready D p → Ready D q → Ready D (.seq p q)
  | cond {A B} {t : A → Bool} {f g : A → B} (p : Code o t) (q : Code o f) (r : Code o g) :
      Ready D p → Ready D q → Ready D r → Ready D (.cond p q r)
  | casesOpt {A B C} {t : A → Option C} {f : A → B} {g : A × C → B}
      (p : Code o t) (q : Code o f) (r : Code o g) :
      Ready D p → Ready D q → Ready D r → Ready D (.casesOpt p q r)
  | casesSum {A B C E} {t : A → C ⊕ E} {f : A × C → B} {g : A × E → B}
      (p : Code o t) (q : Code o f) (r : Code o g) :
      Stored D C → Ready D p → Ready D q → Ready D r → Ready D (.casesSum p q r)
  | tab {A B I} (d : Axis I) (k : LoopBound d) {f : A × I → B} (p : Code o f) :
      Ready D p → Ready D (.tab d k p)
  | scan {A B I} (d : Axis I) (k : LoopBound d) (s : Layout K W B)
      {f : A → B} {g : A × B × I → B} (p : Code o f) (q : Code o g) :
      Ready D p → Ready D q → Ready D (.scan d k s p q)

theorem transported (D : Dimensions) {K W} (m : Scale K W)
    [Field K] [DecidableEq K] [Field W] [LinearOrder W]
    {A B} (d c : ℕ) (f : A → B) (p : Prog m d c f) (g : A → B) (e : f = g)
    (r : Ready D p.code) : Ready D (e ▸ p : Prog m d c g).code := by
  cases e
  exact r

theorem changeOps {o' : Ops K W} (e : o = o') (p : Code o f) (h : Ready D p) :
    Ready D (e ▸ p : Code o' f) := by
  cases e
  exact h

theorem withTest [Field K] [DecidableEq K] [Field W] [LinearOrder W]
    {z : K → Bool} (h : ZeroOracle z) (p : Code (arithmetic K W) f)
    (r : Ready D p) : Ready D (fromTest h p) :=
  changeOps (compatible W h) p r

end FastLDMI.AxisInventory
