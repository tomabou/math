import GMP.Near.Aggregate.Cost

/-!
# Dispatch to the two prescribed ordinary copies

The first two numbers in a request are its false and true copies.
The third number is a reference to an excluded color, or zero.
-/

namespace GMP.Near.Aggregate

open GMP.Cost GMP.Reduction.ArrayCode GMP.Queries.Digit GMP.Near.Fixed GMP.Near.Bins

abbrev Choice := (ℕ × ℕ) × ℕ

def copy (c : Choice) (b : Bool) := if b then c.1.2 else c.1.1

def target (z : Choice × Entry) : Union.Call := (copy z.1 z.2.2,z.2.1,z.1.2)

def targetFormula : Formula Bit target := by fixed_formula

variable {E : Type} {x : Epoch}

def single (a : Access E) (z : (Choice × Entry) × Active E) :=
  Cost.bind (targetFormula.run z.1) fun c => query a (z.2,c)

theorem checkedSingle (a : Access E) :
    Checked Bit (fun z => keep z.1.1 (single a z)) := by
  have mv : Move Bit (fun v : ((Choice × Entry) × Active E) × Union.Call =>
      (v.1.1.1,v.1.2,v.2)) := by certify_cost
  exact .bind (.input (.fst .arg) targetFormula.check) (.input mv (.frame (checkedQuery a)))

def ordinary (a : Access E) : Handler Choice (Active E) := ⟨single a,checkedSingle a⟩

def picked (N : Network) (R : Rule x) (S : Snapshot E) (A B K D : ℕ)
    (e : E) (a : Reply) (c : Choice) : Job Choice (Active E) where
  a := a
  q := c
  valid v := Online N R S A B v ∧ payload v = e
  bank := balance S A B K
  select r := Wanted N R S (target (c,r))
  fee := 17+K+D
  peak := 3*K*(N.height+1)

def Acceptable (N : Network) (R : Rule x) (S : Snapshot E) (a : Reply) (c : Choice) :=
  ∀ u b, issued a u b → Permitted N R S (target (c,u,b))

variable {N : Network} {R : Rule x} {S : Snapshot E} {A B K D : ℕ}
    {t : Access E} {a : Reply} {c : Choice}

theorem picked_law (price : Priced t A B K) (names : Honors x S t)
    (labels : Labels (file x.1) N.g) (ok : Acceptable N R S a c)
    (bound : ∀ z, (targetFormula.run z).2 ≤ D) (e : E) :
    (picked N R S A B K D e a c).Law (ordinary t) := by
  intro ⟨u,b⟩ seen v valid
  obtain ⟨next,eq,result,time⟩ := price N x R S v _ names labels valid.1 (ok _ _ seen)
  simp only [ordinary,single,Cost.bind,targetFormula.value,picked]
  refine ⟨⟨next,eq.trans valid.2⟩,result,?_⟩
  have := bound (c,u,b)
  simp only [Job.cost]
  simp only [charge] at time
  omega

end GMP.Near.Aggregate
