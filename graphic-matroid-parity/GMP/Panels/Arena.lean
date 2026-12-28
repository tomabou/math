import GMP.Panels.Backend

/-!
# The changing numerical rectangles behind a sweep

The mathematical index X may include the physical pivot history and
the remaining closure permissions. These proof data do not occur in
the runtime argument of a backend. The local transition rule is about
one call of the checked commitment routine on a recorded route.
-/

namespace GMP.Panels.Stack

open GMP.Cost Colors Dispatch

abbrev Traces (n : ℕ) := List (Fin n × Fin n)

variable {S X : Type} {n : ℕ} {D : Backend S}

structure Arena (D : Backend S) (X : Type) (n : ℕ) where
  board : X → Board (Fin n)
  catalog : X → Catalog D.service.directory n
  good : X → Prop
  central : Fin n → Fin n → Prop
  height : ℕ
  labels : Labels
  change : X → Traces n → X → Prop
  /-- Remaining successful trials. The caller stops as soon as its cap is reached. -/
  fuel : X → ℕ
  later : ∀ x p y, change x p y → fuel x ≤ fuel y + 1
  tariff : ℕ
  fee : ℕ

namespace Arena

variable (G : Arena D X n)

def account (x : X) (u : Front (Fin n)) (w : Work S) := fund (G.catalog x) u w.1

structure Present (x : X) (u : Front (Fin n)) (w : Work S) : Prop where
  good : G.good x
  fit : Fits (G.catalog x) u w.1
  accurate : (G.board x).Accurate u
  space : G.height < w.2.size

/-- Each realized output position is a global code. The reported
trajectory is the prefix actually found in the returned buffer. -/
def Advanced (x : X) (u : Front (Fin n)) (w : Work S) (i j : Fin n) : Prop :=
  let t := D.commit.run (w,G.height)
  ∃ y v p, G.Present y v t.1 ∧ G.change x p y ∧
    p.length = G.height+1 ∧ Stored t.1.2 p ∧ ¬ (G.board y).Possible i j ∧
    t.2 + G.account y v t.1 ≤ G.account x u w + G.fee

structure Law : Prop where
  access : ∀ x, G.good x → Supports D.service (G.board x) (G.catalog x)
  rate_le : ∀ x, G.good x → rate (G.catalog x) ≤ G.tariff
  root : ∀ x, G.good x → ∀ i j, G.central i j →
    (G.board x).level i = G.height ∧ (G.board x).Reach i j
  persists : ∀ x p y, G.change x p y → ∀ i j, (G.board y).Possible i j →
    (G.board x).Possible i j
  commit : ∀ x u w, G.Present x u w → 0 < G.fuel x → ∀ i j, G.central i j →
    ∀ xs, (G.board x).Route i j xs → Stored w.2 ((i,j)::xs) → G.Advanced x u w i j

/-- The transition in an individual trial, including the mask and the
observable success bit. -/
inductive Effect (i j : Fin n) (x : X) (m : Mask) : X → Mask → Bool → Prop where
  | no (miss : ¬ (G.board x).Possible i j) : Effect i j x m x m false
  | yes {y : X} {p : Traces n} (step : G.change x p y)
      (miss : ¬ (G.board y).Possible i j) :
      Effect i j x m y (applyPath G.labels m p) true

def success := G.tariff * G.height + G.fee + 4 + 23*(G.height+1)

def Tested (x : X) (u : Front (Fin n)) (w : Work S) (m : Mask) (i j : Fin n)
    (z : Run (Payload S × Bool)) : Prop :=
  ∃ y v, G.Present y v z.1.1.1 ∧ z.1.1.2.1 = G.labels ∧
    G.Effect i j x m y z.1.1.2.2 z.1.2 ∧
    z.2 + G.account y v z.1.1.1 ≤ G.account x u w + (G.tariff+24) +
      if z.1.2 then G.success else 0

end Arena
end GMP.Panels.Stack
