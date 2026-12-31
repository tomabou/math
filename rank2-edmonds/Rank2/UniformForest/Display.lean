import Rank2.UniformForest.Road
import Rank2.UniformForest.Connect
import Rank2.OnlineLocal.Guard

/-! A strip service consumes a physical, ordered occurrence list.
Casting from its runtime length to the count in the specification
costs nothing and never invokes the logical counting routine. -/
set_option autoImplicit false
namespace Rank2.UniformForest
open UniformDense (Post Same tick pass fill fillW fill_ok)
variable {α β : Type} {n m p q k t w b u : ℕ}


open Forest Online Circuit
variable {B : Support m} {A W : Wire} {r : Road m} {c : ℕ}
    {q : Circuit.Reader A (Key m (Channel p) Unit)}
    {D : Depot A m (Channel p) Unit}
namespace Road

theorem Fits.change {x : Fin n → Fin m} {y : Fin k → Fin m}
    (h : n=k) (hx : ∀ j, x j = y (Fin.cast h j))
    (P : ∀ i : ℕ, (Fin i → Fin m) → Type 1) : P n x = P k y := by
  subst k
  exact congrArg (P n) (funext hx)

theorem Fits.transport (hr : r.Fits B) (P : ∀ i : ℕ, (Fin i → Fin m) → Type 1) :
    P r.size r.point = P (count B) (Component.points B) :=
  Fits.change hr.card hr.atIndex P

end Road

structure Display (D : Depot A m (Channel p) Unit) (c b : ℕ) where
  atMask : ∀ r : Road m, ∀ s : Guard (Support m),
    r.Fits s.spec → EC (D.showAt s.spec) c b

namespace Display

@[macro_inline] def access (d : Display D c b) (hr : r.Fits B) :
    EC (D.showAt B) c b :=
  Guard.call (P:=fun s => r.Fits s → EC (D.showAt s) c b) (d.atMask r) B hr

@[macro_inline] def panel (t : Reader q c b) (hc : b+16 ≤ c) (σ : Fin n → Fin m) :
    EC (Rebuild.display q σ) c 16 := by
  unfold Rebuild.display
  apply EC.up
  apply EC.pair (a:=4)
  · emit_ec [t.slot]
  · apply EC.tab
    · intro i
      apply EC.tab
      · intro j
        cases j with
        | inl x => exact t.slot _
        | inr x => exact t.slot _
      · change b+7+1 ≤ c
        omega
    · change 7+1+3+1 ≤ c
      omega
  · change 4+(3+1)+1 ≤ 16
    decide

@[macro_inline] def dense {X : Code A (Point m)}
    (t : Reader q c b) (hc : b+16 ≤ c) : Display (Rebuild.direct X q) c 16 where
  atMask r _ hr :=
    Eq.mp (hr.transport fun _ σ => EC (Rebuild.display q σ) c 16) (panel t hc r.point)

@[macro_inline] def pull {f : Code W A} (s : Display D c b) (e : EC f c k) :
    Display (D.pull f) c (k+b+1) where
  atMask _ _ h := e.seq (s.access h)

end Display
end Rank2.UniformForest
