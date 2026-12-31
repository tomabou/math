import Rank2.Reduce.Record
import Rank2.Internal.Product

/-! Padded restriction is implemented by a double loop with at most
one scalar read per cell. -/

set_option autoImplicit false
noncomputable section
namespace Rank2.Local
open Matrix Transfer Pencil Reach Run Polynomial
open Internal (Supported Mid)
variable {m d w : ℕ} {K I J : Type} [Field K]
variable {F : Type} [Field F] {A : Matrix I (Line m) K} {B : Mid m K} {D : Matrix (Line m) J K}
    {x y : Fin m → K} {P Q S U : Finset (Fin m)} {i j : Fin m}
    {v u a b : Line m → K} {e r : Line m} {c : K} {n k p q : ℕ}
local notation "T" => Line m

namespace Layout
variable {s t : Layout m q} {l o : Fin q} {z : Fin q → K} {α β : Fin 2}
variable {H : Flat q K} {r' : Line q} {σ : Type} {g : Gauge K} {h : ℕ}
open Code Internal
variable [DecidableEq K] {A₀ : Wire} {x₀ : A₀ K}

def readCore (s : Layout m q) (p : Code A₀ (Mat T T)) :
    Code A₀ (Mat (Line q) (Line q)) :=
  .matrix fun i j =>
    match s.slot i.1, s.slot j.1 with
    | some u,some v => .get p (u,i.2) (v,j.2)
    | _,_ => .lit false

def readRight [Fintype J] (s : Layout m q) (p : Code A₀ (Mat T J)) :
    Code A₀ (Mat (Line q) J) :=
  .matrix fun i j =>
    match s.slot i.1 with
    | some u => .get p (u,i.2) j
    | none => .lit false

def readRow (s : Layout m q) (p : Code A₀ (Table (Line m) Scalar)) :
    Code A₀ (Table (Line q) Scalar) :=
  .tab fun i =>
    match s.slot i.1 with
    | some u => .atIdx p (u,i.2)
    | none => .lit false

omit [DecidableEq K] in
theorem core_left (hl : s.slot l = none) (B : Mid m K) (r : Line q) :
    s.core B (l,α) r = 0 := by
  rw [core,Matrix.mul_assoc]; exact right_void hl _ _

theorem core_ok (s : Layout m q) {p : Code A₀ (Mat T T)}
    (hp : Cost g p x₀ B w h) (hh : 2 ≤ h) :
    Cost g (s.readCore p) x₀ (s.core B) (matCost (q*2) (q*2) (w+4)) h := by
  rw [← line_size]
  apply Cost.matrix
  rintro ⟨l,α⟩ ⟨o,β⟩
  dsimp only
  cases hl : s.slot l with
  | none =>
    rw [core_left hl]
    exact (Cost.lit g x₀ false).weaken (by omega) hh
  | some i =>
    cases ho : s.slot o with
    | none =>
      rw [core,left_void ho]
      exact (Cost.lit g x₀ false).weaken (by omega) hh
    | some j =>
      rw [core_eq hl ho]
      exact hp.cell _ _

theorem right_ok [Fintype J] (s : Layout m q) {p : Code A₀ (Mat T J)}
    (hp : Cost g p x₀ D w h) (hh : 2 ≤ h) :
    Cost g (s.readRight p) x₀ (s.right D) (matCost (q*2) (Fintype.card J) (w+4)) h := by
  rw [← line_size]
  apply Cost.matrix
  rintro ⟨l,α⟩ j
  dsimp only
  cases hl : s.slot l with
  | none =>
    rw [right_void hl]
    exact (Cost.lit g x₀ false).weaken (by omega) hh
  | some i =>
    rw [right_eq hl]
    exact hp.cell _ _

theorem row_ok (s : Layout m q) {p : Code A₀ (Table (Line m) Scalar)}
    (hp : Cost g p x₀ v w h) (hh : 2 ≤ h) :
    Cost g (s.readRow p) x₀ (s.slice v) (q*2*(w+2+2)) h := by
  rw [← line_size]
  apply Cost.table
  rintro ⟨l,α⟩
  simp only [slice]
  cases hl : s.slot l with
  | none => exact (Cost.lit g x₀ false).weaken (by omega) hh
  | some i => exact hp.get _

end Layout
end Rank2.Local
