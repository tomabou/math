import Rank2.Forest.Memory
import Rank2.Forest.Pass
import Rank2.Forest.Branch

/-!
# Interface for a stationary restriction in §5
An old record need describe only some active vertices. In particular
an enlargement may introduce new nonzero rows. The matrices on input
already use the old center. The output is translated by the difference
of the two centers.
-/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Station
open Internal Transfer Pencil Polynomial Run

variable {m p d : ℕ} {K : Type} [Field K]

abbrev Center (m p : ℕ) : Wire := Both (Point m) (Mat (Fin p) Unit)
abbrev Chart (m p : ℕ) : Wire :=
  Both (Mat (Line m) (Line m)) (Both (Mat (Line m) (Fin p)) (Center m p))
abbrev Input (d m p : ℕ) := Both (Point d) (Chart m p)
abbrev Next (m p : ℕ) (A B : Wire) := Memory m p → Code (Both A (Chart m p)) B

structure Fixed (Y : Memory m p) (C : Mid m K) (R : EntryTable m p K)
    (v : Probe p K) : Prop where
  kept : Y.Compatible C R v
  valid : Y.forest.Valid C (R*v) R
  blocked : ∀ i, Y.forest.blocked i = false
  second : mask Y.forest.passive K * C * Y.forest.Q C (R*v) = 0
  third : ∀ i : Y.forest.Chosen, Y.forest.exteriorTable C (R*v) i = 0
  inner : ∀ i : Y.forest.Chosen,
    Vanishes ((Y.forest.tree i).predicted C (R*v)) C (R*v) (Y.forest.set i) 0

structure Ready (Y : Memory m p) (g : Gauge K) (b h : ℕ) (z : Fin d → K)
    (C : Mid m K) (R : EntryTable m p K) (x : Fin m → K) (v : Probe p K) : Prop where
  alphabet : Stage.Alphabet g b z
  old : Y.Compatible C R v
  core : Small g h C
  right : Small g h R
  point : Stage.Bounded g h x
  probe : Small g (Y.allowance b) v

structure Result (Y Y' : Memory m p) (g : Gauge K) (b h : ℕ)
    (C : Mid m K) (R : EntryTable m p K) (x : Fin m → K)
    (C' : Mid m K) (R' : EntryTable m p K) (y : Fin m → K) (v' : Probe p K) : Prop where
  shift : ∃ S, Resolves C (scales (y-x)) S ∧ C' = advance C S ∧ R' = moveR C S R
  fixed : Fixed Y' C' R' v'
  point : Stage.Bounded g (max h b) y
  fresh : ∀ i, height g (y i) ≤ max b (height g (x i))
  probe : Small g (Y'.allowance b) v'
  decreases : Y'.potential ≤ Y.potential
  active : Inside Y.forest.active Y'.forest.active

def charge (D ε : ℝ) (Y Y' : Memory m p) :=
  D * ((width m:ℝ)^(9/4+ε) +
    (width m:ℝ)^(3/2+ε) * ((Y.potential - Y'.potential : ℕ) : ℝ))

def Serves {A B : Wire} (Y : Memory m p) (D ε : ℝ) (P : ℕ[X])
    (k : Next m p A B) (q : Code (Both A (Input d m p)) B) :=
  ∀ (K : Type) [Field K] [DecidableEq K] (g : Gauge K) (b h : ℕ) (z : Fin d → K)
    (C : Mid m K) (R : EntryTable m p K) (x : Fin m → K) (v : Probe p K)
    (a : A K) (Q : B K → Prop) (w H : ℕ), Ready Y g b h z C R x v →
    (∀ (Y' : Memory m p) (C' : Mid m K) (R' : EntryTable m p K)
      (y : Fin m → K) (v' : Probe p K), Result Y Y' g b h C R x C' R' y v' →
      ∃ u : ℕ, (u:ℝ) + charge D ε Y Y' ≤ (w:ℝ) ∧ Runs g (k Y') (a,C',R',y,v') Q u H) →
    Runs g q (a,z,C,R,x,v) Q w (max (P.eval (b+h+m+d)) H)

def Speed (ε : ℝ) :=
  ∃ (c : ℕ) (D : ℝ) (P : ℕ[X]), 0 < D ∧
    ∀ (d m p : ℕ), c*width m^2 ≤ d → p ≤ 4*width m →
    ∀ (A B : Wire) (Y : Memory m p) (k : Next m p A B),
      ∃ q : Code (Both A (Input d m p)) B, Serves Y D ε P k q

end Rank2.Forest.Station
