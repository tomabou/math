import GMP.Queries.Epoch.Quote

/-!
# Polynomial growth under the ledger recursion
-/

namespace GMP.Queries.Epoch

open GMP.Structures

structure Moderate (q : Quote) : Prop where
  rate : Poly q.rate
  work : Poly q.pay

variable {q : Quote} {y : ℕ → ℕ}

theorem Moderate.bottom (r : Moderate q) : Poly q.bottom := by
  have a := r.work.add r.rate |>.add (.const 1)
  have e : Poly (fun h => 4+(q.pay h+q.rate h+1)+3) :=
    ((Poly.const 4).add a).add (.const 3)
  have m : Poly (fun h => q.pay h+2*q.rate h+1) :=
    (r.work.add ((Poly.const 2).mul r.rate)).add (.const 1)
  exact (((m.add ((Poly.const 2).mul e)).add (a.add (.const 22))).add
    (r.rate.add (.const 8))).add (((Poly.const (1+1)).add r.work).add (.const 2))

theorem Moderate.ceiling (r : Moderate q) (h : Poly y) :
    Poly (fun w => q.ceiling w (y w)) := by
  have unit : Poly (fun w => q.unit w (y w)) := (Anchor.debit_poly r.rate h h q.a).add (.const 9)
  have wake : Poly (fun w => q.wake w (y w)) :=
    (Anchor.opening_poly r.rate q.a q.d).add
      ((Poly.const (2^(q.d+1))).mul ((Poly.const (q.k*2)).mul unit))
  have storage : Poly (fun w => q.storage w (y w)) :=
    (((r.work.add (.const 7)).add h).add
      ((((((Poly.const 2).mul (r.rate.add (.const 3))).add (.const (q.a*(22+17+11)))).add
         (.const 26)).add (.const 14)).add (.const 14) |>.add (.const 10))).add (.const 3)
  have cash : Poly (fun w => q.cash w (y w)) :=
    ((((Poly.const 4).add r.work).add (.const 8)).add wake).add (Anchor.close_poly r.rate q.a)
  have query : Poly (fun w => q.query w (y w)) :=
    (((r.rate.add (.const 3)).add ((Poly.const (2^q.a)).mul (r.work.add (.const 2)))).add h).add
      (.const 2)
  have daily : Poly q.daily :=
    (((r.work.add (.const 2)).add ((Anchor.inspect_poly.add (.const 11)).add (.const 4))).add
      r.work).add (.const 3)
  have periodic : Poly (fun w => q.periodic w (y w)) :=
    ((((((r.work.add (.const 2)).add (Anchor.sort_poly 6)).add (.const 4)).add wake).add
      (.const 1)).add r.work).add (.const 5)
  have span := ((daily.add periodic).add h).add ((Poly.const (2^q.a)).mul h)
  exact (((storage.add cash).add (unit.add (.const 13))).add query).add span

end GMP.Queries.Epoch
