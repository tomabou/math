import Rank2.Forest.Splice
import Rank2.Auto.Emit
import Rank2.Online.Descend
import Rank2.OnlineLocal.Guard

/-! The executable sparse expression compiler. List recursion is
forced along the expression being evaluated. The source operand
function occurs only as a type index. -/
set_option autoImplicit false
namespace Rank2.UniformForest

open Online Forest Circuit

structure Reader {A : Wire} {α : Type} (q : Circuit.Reader A α) (c b : ℕ) where
  slot : ∀ i, EC (q i) c b
  room : b+1 ≤ c

namespace Reader
variable {A : Wire} {α : Type} {q : Circuit.Reader A α} {c b : ℕ}

@[macro_inline] def signs (c : ℕ) (hc : 0 < c) (t : Bool) :
    EC (Circuit.signs (A:=A) t) c 0 := by
  cases t <;> simp only [Circuit.signs,Bool.false_eq_true,↓reduceIte] <;> emit_ec

@[macro_inline] def factors (r : Reader q c b) (l : List α) :
    EC (Circuit.factors q l) c 0 :=
  descendList (P:=fun l => EC (Circuit.factors q l) c 0)
    (fun _ => by
      rw [Circuit.factors]
      exact EC.lit true (by have := r.room;omega))
    (fun i l ih => by
      rw [Circuit.factors]
      exact (r.slot i).mul (ih ()) r.room) l

@[macro_inline] def term (r : Reader q c b) (t : Term α) :
    EC (t.eval q) c 0 :=
  (signs c (by have := r.room;omega) t.neg).mul (r.factors t.factors)
    (by have := r.room;omega)

@[macro_inline] def sumImpl (r : Reader q c b) (s : Circuit.Sum α) :
    EC (s.eval q) c 0 :=
  descendList (P:=fun l => EC (Code.sumList (Term.eval q) l) c 0)
    (fun _ => by
      rw [Code.sumList]
      exact EC.lit false (by have := r.room;omega))
    (fun i l ih => by
      rw [Code.sumList]
      exact (r.term i).add (ih ()) (by have := r.room;omega)) s.terms


@[noinline] def compileSum {K : Type} [Field K] [DecidableEq K]
    (g : Guard (Circuit.Reader A α)) (r : Reader g.spec c b) (s : Circuit.Sum α)
    (h : K → ℕ) (x : Storage A K) :=
  (r.sumImpl s).run h x

@[noinline] def bySum (s : Circuit.Sum α) (g : Guard (Circuit.Reader A α))
    (r : Reader g.spec c b) : EC (s.eval g.spec) c 0 where
  run := compileSum g r s
  ok := (r.sumImpl s).ok
  same := (r.sumImpl s).same

@[macro_inline] def sum (r : Reader q c b) (s : Circuit.Sum α) :
    EC (s.eval q) c 0 :=
  Guard.call (P:=fun q : Circuit.Reader A α => Reader q c b → EC (s.eval q) c 0)
    (bySum s) q r

@[macro_inline] def product (r : Reader q c b) (l : List (Circuit.Sum α)) :
    EC (values q l) c 0 :=
  descendList (P:=fun l => EC (values q l) c 0)
    (fun _ => by rw [values];exact EC.lit true (by have := r.room;omega))
    (fun i l ih => by
      rw [values]
      exact (r.sum i).mul (ih ()) (by have := r.room;omega)) l

@[macro_inline] def test (r : Reader q c b) (t : Test α) :
    EC (t.eval q) c 0 := by
  have hc := r.room
  exact (r.product t.first).add
    ((signs c (by omega) t.negate).mul (r.product t.second) (by omega)) (by omega)

@[macro_inline] def nonzero {p : Code A Scalar} (r : EC p c 0) (hc : 0 < c) :
    EC (Forest.Branch.nz p) c 0 :=
  EC.cond (r.isZero hc) (fun _ => EC.flag false hc) (fun _ => EC.flag true hc) hc

end Reader
end Rank2.UniformForest
