import Rank2.Prime.Type

/-! A rigidity lemma for labels on a single side of a prime bipartite graph. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Prime
open Rank2.Internal Transfer Pencil
open scoped PowerSeries

namespace Fan

variable {V L : Type} {E : V → V → Prop} {B : V → Prop} {f : V → V → L}
    {x y z a b u v w : V}

structure Good (E : V → V → Prop) (B : V → Prop) (f : V → V → L) : Prop where
  prime : Naji.Prime E
  side : ∀ ⦃i j⦄, E i j → (B i ↔ ¬B j)
  flat : ∀ ⦃x y z a⦄, B x → ¬E x a → E y a → E z a → f x y = f x z
  tri : ∀ ⦃x y z a⦄, B x → E x a → E y a → E z a →
    x ≠ y → x ≠ z → y ≠ z → f y x = f y z → f z x = f z y → f x y = f x z

def Part (B : V → Prop) (f : V → V → L) (x y z v : V) :=
  B v ∧ v ≠ x ∧ v ≠ y ∧ f x v = f x z ∧ f y v = f y z

structure Pair (E : V → V → Prop) (B : V → Prop) (f : V → V → L) (x y z : V) : Prop where
  good : Good E B f
  bx : B x
  by' : B y
  bz : B z
  xy : x ≠ y
  xz : x ≠ z
  yz : y ≠ z
  mx : f x y ≠ f x z
  my : f y x ≠ f y z

theorem Good.across (h : Good E B f) (ha : B x) (hx : E x a) (hy : E y a) : B y :=
  (h.side hy).mpr ((h.side hx).mp ha)

namespace Pair
variable (h : Pair E B f x y z)
include h

theorem start : Part B f x y z z :=
  ⟨h.bz,h.xz.symm,h.yz.symm,rfl,rfl⟩

theorem swap : Pair E B f y x z :=
  ⟨h.good,h.by',h.bx,h.bz,h.xy.symm,h.yz,h.xz,h.my,h.mx⟩

theorem member (hv : Part B f x y z v) : Pair E B f x y v :=
  ⟨h.good,h.bx,h.by',hv.1,h.xy,hv.2.1.symm,hv.2.2.1.symm,
    ne_of_ne_of_eq h.mx hv.2.2.2.1.symm,ne_of_ne_of_eq h.my hv.2.2.2.2.symm⟩

theorem channel (hv : Part B f x y z v) (e : E v a) (f' : E w a) :
    (E x a ∧ E y a) ∨ Part B f x y z w := by
  by_cases hx : E x a
  · left
    exact ⟨hx,by
      by_contra hy
      exact (h.member hv).my (h.good.flat h.by' hy hx e)⟩
  have hy : ¬ E y a := fun hy => (h.member hv).mx (h.good.flat h.bx hx hy e)
  exact .inr ⟨h.good.across hv.1 e f',fun r => hx (r ▸ f'),fun r => hy (r ▸ f'),
    (h.good.flat h.bx hx f' e).trans hv.2.2.2.1,
    (h.good.flat h.by' hy f' e).trans hv.2.2.2.2⟩

end Pair

end Fan

end Rank2.Prime
