import GMP.Time.Search.Action

/-!
# Chronological semantics of the physical dictionary

These are all the possible transformations of the codes, including
the identity steps. Each patch uses the previous physical operands
and the old chart. Both the old and the new reference states are
valid. The data of an immediate insertion and an ordinary arm are
kept separately for induction on the actual code history.
-/

namespace GMP.Search.Change

open GMP.Graphic UMP.HI Names Ordered.Input

variable {n m : ℕ}

abbrev PhysicalMap (n m : ℕ) := Node n m → Physical.Code (Node n m)

inductive Lineage (A : UMP.PairMatrix Bit n m) (s : UMP.Selection m) :
    State (Node n m) Bit → PhysicalMap n m → Prop
  | start : Lineage A s (initial A s) Physical.unit
  | plain {t : State (Node n m) Bit} {u : PhysicalMap n m} {k : ℕ} {x y : Node n m}
      (prev : Lineage A s t u) (ok : valid A s t)
      (old : Physical.Chart (config A s) (Reverse.chartAt A s (2*m+n)) t u)
      (disc : Physical.Discovery (config A s) t k x y)
      (post : valid A s ((config A s).discover t k x y false)) :
      Lineage A s ((config A s).discover t k x y false) u
  | both {t : State (Node n m) Bit} {u : PhysicalMap n m} {k : ℕ} {x y : Node n m}
      (prev : Lineage A s t u) (ok : valid A s t)
      (old : Physical.Chart (config A s) (Reverse.chartAt A s (2*m+n)) t u)
      (disc : Physical.Discovery (config A s) t k x y)
      (post : valid A s ((config A s).discover t k x y true)) :
      Lineage A s ((config A s).discover t k x y true)
        (Physical.patch ((config A s).make t x y ((config A s).pair y))
          (Reverse.chartAt A s (2*m+n)) u ((config A s).mate y))
  | reuse {t : State (Node n m) Bit} {u : PhysicalMap n m} {k : ℕ} {x y : Node n m}
      {f : Fork (Node n m)}
      (prev : Lineage A s t u) (ok : valid A s t)
      (old : Physical.Chart (config A s) (Reverse.chartAt A s (2*m+n)) t u)
      (scan : (config A s).MergeScan t k x y) (found : t.fork x y = some f)
      (diff : f.left ≠ f.right) (post : valid A s ((config A s).reuse t k x y f)) :
      Lineage A s ((config A s).reuse t k x y f) u
  | insert {t : State (Node n m) Bit} {u : PhysicalMap n m} {k : ℕ} {x y : Node n m}
      {f : Fork (Node n m)} {g : Node n m}
      (prev : Lineage A s t u) (ok : valid A s t)
      (old : Physical.Chart (config A s) (Reverse.chartAt A s (2*m+n)) t u)
      (scan : (config A s).MergeScan t k x y) (found : t.fork x y = some f)
      (arm : (config A s).NewArm t f g)
      (post : valid A s ((config A s).insertArm t k x y f ((config A s).step t f g))) :
      Lineage A s ((config A s).insertArm t k x y f ((config A s).step t f g))
        (Physical.patch ((config A s).step t f g)
          (Reverse.chartAt A s (2*m+n)) u (f.low.head?.getD g))

end GMP.Search.Change
