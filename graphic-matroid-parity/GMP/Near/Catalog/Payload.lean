import GMP.Near.Catalog.Interface

/-!
# Exchanging the external payload

The zero occupying an absent payload is a scalar placeholder.
-/

namespace GMP.Near.Catalog

open GMP.Cost GMP.Queries.Digit GMP.Near.Bins GMP.Near.Aggregate

variable {k : ℕ} {E E' T H : Type} {p : Method k}

def frozen (v : Resident p E T) (e : E') : Resident p E' T :=
  (v.1,v.2.1,((v.2.2.1.1.1,e),v.2.2.1.2),v.2.2.2)

def live (v : Working p E H) (e : E') : Working p E' H :=
  (v.1,change v.2.1 e,v.2.2)

def out (v : Resident p E T) := (frozen v (0 : ℕ),v.2.2.1.1.2)
def get (v : Working p E H) := (live v (0 : ℕ),payload v.2.1)
def put (v : Resident p ℕ T × E) := frozen v.1 v.2
def set (v : Working p ℕ H × E) := live v.1 v.2

theorem outMove : Move Bit (out (p := p) (E := E) (T := T)) := by
  unfold out frozen
  certify_cost

theorem getMove : Move Bit (get (p := p) (E := E) (H := H)) := by
  unfold get live change payload
  certify_cost

theorem putMove : Move Bit (put (p := p) (E := E) (T := T)) := by
  unfold put frozen
  certify_cost

theorem setMove : Move Bit (set (p := p) (E := E) (H := H)) := by
  unfold set live change
  certify_cost

theorem put_out (v : Resident p E T) : put (out v) = v := rfl

theorem set_get (v : Working p E H) : set (get v) = v := rfl

end GMP.Near.Catalog
