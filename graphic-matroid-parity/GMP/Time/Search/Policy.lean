import GMP.Time.Search.Dock

/-!
# Local specification of the ordered calendar

The calendar pays to expose a sorted suffix with a live first
element, or the empty suffix. Coverage is separate from these
storage properties. In particular these conditions alone do not
say that the first required mathematical contact was retained.
-/

namespace GMP.Search.Schedule

open GMP.Cost GMP.Graphic UMP.HI Names Ordered Ordered.Input Change

variable {K Z X : Type} {n m : ℕ}

namespace Station

abbrev core (q : Station Z) := q.1.2
abbrev round (q : Station Z) := q.1.1

def view (G : Instance (Fin n) (Fin m)) (s : UMP.Selection m) (q : Station Z) :=
  q.core.view G s

def price (G : Instance (Fin n) (Fin m)) (s : UMP.Selection m)
    (reserve : Station Z → ℕ) (q : Station Z) := q.core.credit G s + reserve q

def Sound (q : Station Z) (G : Instance (Fin n) (Fin m)) (s : UMP.Selection m) :=
  ∃ f : Chart n m, q.core.Ready G s (q.view G s) f

end Station

variable [LinearOrder K]

def OrderedFrom (a : Array K) (i : ℕ) :=
  ∀ ⦃u v x y⦄, i ≤ u → u ≤ v → a[u]? = some x → a[v]? = some y → x ≤ y

structure Exposed (A : Layout K n m) (t : Body n m) (p : Strip K X) : Prop where
  size : p.2 ≤ p.1.2.size
  order : OrderedFrom p.1.2 p.2
  live : ∀ ⦃x⦄, p.1.2[p.2]? = some x → A.live t x

namespace Dock

variable (P : Dock K Z X)

def opened (q : Station Z) := P.offer.run q
def closed (q : Station Z) := P.close.run (P.opened q).1

def extra (q : Station Z) (budget : ℕ) :=
  if (P.opened q).1.2 = (P.opened q).1.1.2.size then budget else 0

def pending (q : Station Z) := Ordered.pending (P.opened q).1

end Dock

structure Policy (P : Dock K Z X) (G : Instance (Fin n) (Fin m)) (s : UMP.Selection m)
    (k : ℕ) (A : Layout K n m) (I : Station Z → Prop) (R : Station Z → ℕ)
    (budget : ℕ) : Prop where
  valid : ∀ ⦃q⦄, I q → q.round = k ∧ q.Sound G s
  front : ∀ ⦃q⦄, I q → A.inv (q.view G s) →
    (P.opened q).1.1.1.1 = q.1 ∧ Exposed A (q.view G s) (P.opened q).1 ∧
    (P.closed q).1.1 = q.1 ∧ I (P.closed q).1 ∧
    (P.opened q).2 + (P.closed q).2 + R (P.closed q).1 ≤ R q + P.extra q budget
  commit : ∀ ⦃q key w b p fee f⦄, I q → A.inv (q.view G s) →
    (P.opened q).1.1.2[(P.opened q).1.2]? = some key →
    A.First (q.view G s) key → A.act key (q.view G s) = .done w →
    q.core.Ready G s (q.view G s) f →
    Core.Effect G s (q.view G s) k f q.core (.done w) (((b,p),Core.go),fee) →
    let z := P.enter.run (((k,p),(P.closed q).1.2),b)
    z.1.1 = (k,p) ∧ I z.1 ∧ z.2 + 400 + R z.1 ≤ R (P.closed q).1

end GMP.Search.Schedule
