import FastLDMI.AxisInventory.Dispatch
import FastLDMI.AxisInventory.Instances

/-! Scalar support at every site, for the supplied zero test. -/

namespace FastLDMI.AxisInventory
open LDMI Audit.FieldCheck

variable {K W A B I J : Type} {o : Ops K W} {f : A → B} {D : Dimensions}

def atomAt (D : Dimensions) (p : Atom o f) : Prop :=
  match p with
  | @Atom.right _ _ _ I J =>
    ∃ slot, ∀ (a : Axis I) (b : Axis J) (j : J),
      (a.sum b).address (.inr j) = (prepare D).value slot + b.address j
  | _ => True

private theorem atom_ok {a : Atom o f} (h : preparedAtom D a) : atomAt D a := by
  cases a with
  | right => exact inject (.atom _ h)
  | _ => trivial

def branchAt (D : Dimensions) {g : A → I ⊕ J} {u : A × I → B} {v : A × J → B}
    (p : Code o g) (l : Code o u) (r : Code o v) : Prop :=
  ∃ slot, ∀ a : Axis I, ∃ e : a.size = (prepare D).value slot, ∀ (b : Axis J) (x : A),
    let s := (Code.casesSum p l r).run x
    runBranch a b ((prepare D).value slot) e p l r x = ⟨s.value,s.time⟩

/-- Every right injection has a slot for its scalar addition. At every
case split a fixed slot realizes the comparison and right subtraction
with the exact time and output of the original dispatch. -/
def All (D : Dimensions) {A B : Type} {f : A → B} (p : Code o f) : Prop :=
  match p with
  | .atom a => atomAt D a
  | .reciprocal => True
  | .seq x y | .pair x y | .scan _ _ _ x y => All D x ∧ All D y
  | .cond x y z | .casesOpt x y z => All D x ∧ All D y ∧ All D z
  | .casesSum x y z => branchAt D x y z ∧ All D x ∧ All D y ∧ All D z
  | .tab _ _ x => All D x

theorem all {p : Code o f} (h : Ready D p) (q : attached p.control = true) : All D p := by
  induction h with
  | atom a z => exact atom_ok z
  | reciprocal => trivial
  | tab _ _ _ _ ih => exact ih q
  | seq _ _ _ _ ih jh | pair _ _ _ _ ih jh | scan _ _ _ _ _ _ _ ih jh =>
    simp only [Code.control,attached,Bool.and_eq_true] at q
    exact ⟨ih q.1,jh q.2⟩
  | cond _ _ _ _ _ _ ih jh kh | casesOpt _ _ _ _ _ _ ih jh kh =>
    simp only [Code.control,attached,Bool.and_eq_true] at q
    exact ⟨ih q.1.1,jh q.1.2,kh q.2⟩
  | casesSum x y z a b c d ih jh kh =>
    have t := attached_at q
    exact ⟨runBranch_ok ⟨.casesSum x y z a b c d,q⟩,
      ih t.2.1,jh t.2.2.1,kh t.2.2.2⟩

open FastLDMI.Reduction
set_option synthInstance.maxSize 1800

/-- Optional flat-address implementation. The fixed setup charge is
separate from the clocks for the original tagged implementation. -/
theorem complete [Field K] [DecidableEq K] {z : K → Bool}
    (h : ZeroOracle z) (n x y : ℕ) :
    let d : Dimensions := ⟨n,x,y⟩
    let w := Physical.shape K n x y
    (prepare d).cost = 259 ∧
    All d (fromTest h (front K n x y)) ∧
    All d (fromTest h w.prepare.code) ∧
    All d (fromTest h w.finish.code) ∧
    All d (fromTest h (back K n x y)) := by
  obtain ⟨a,b,c,d⟩ := matched h n x y
  exact ⟨preparation_cost _,all (withTest h _ (frontReady K n x y)) a,
    all (withTest h _ (prepareReady K n x y)) b,
    all (withTest h _ (finishReady K n x y)) c,all (withTest h _ (backReady K n x y)) d⟩

end FastLDMI.AxisInventory
