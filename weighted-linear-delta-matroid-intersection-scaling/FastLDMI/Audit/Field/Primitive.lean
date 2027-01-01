import FastLDMI.ReductionD25

/-!
The field record of the four outer programs can be changed to the
record containing precisely the supplied one-argument zero test.
The change preserves even the order and kind of the elementary events.
-/
namespace FastLDMI.Audit.FieldCheck
open LDMI

variable {K W A B C D E : Type} [Field K] [Field W] [LinearOrder W] [DecidableEq K]
  {z : K → Bool} {f : A → B}

def fromTest (h : ZeroOracle z) (p : Code (arithmetic K W) f) :
    Code (primitives W z) f := (compatible W h) ▸ p

omit [Field K] [Field W] [LinearOrder W] [DecidableEq K] in
private theorem cast_trace {o o' : Ops K W} (e : o = o') (p : Code o f)
    (x : A) (r : Execution B) :
    (e ▸ p : Code o' f).Exec x r ↔ p.Exec x r := by
  cases e
  rfl

theorem fromTest_exec (h : ZeroOracle z) (p : Code (arithmetic K W) f)
    (x : A) (r : Execution B) :
    (fromTest h p).Exec x r ↔ p.Exec x r :=
  cast_trace (compatible W h) p x r

theorem fromTest_run (h : ZeroOracle z) (p : Code (arithmetic K W) f) (x : A) :
    (fromTest h p).run x = p.run x := by
  obtain ⟨r,hr,_⟩ := p.total x
  rw [Code.run_eq hr,Code.run_eq ((fromTest_exec h p x r).mpr hr)]

theorem equal_by_zero (h : ZeroOracle z) (x y : K) :
    z (x-y) = decide (x = y) := by
  exact Bool.eq_iff_iff.mpr (((h _).trans sub_eq_zero).trans decide_eq_true_iff.symm)

theorem fromTest_splice (h : ZeroOracle z) {u : A → E × B} {v : E × C → D}
    (p : Code (arithmetic K W) u) (q : Code (arithmetic K W) v)
    (r : Splice.Relation B C) :
    Splice.exec (fromTest h p) (fromTest h q) r = Splice.exec p q r := by
  funext x y t
  simp only [Splice.exec,fromTest_run]

end FastLDMI.Audit.FieldCheck
