import Rank2.Probe.Run

/-! Supply an actual row and column to the scalar transfer solver. -/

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

namespace Lens
variable {s : Layout m q} {H : Flat q K} {u₀ v₀ : Line q → K} {g : Gauge K} {h h' : ℕ}
  {z : Fin d → K} {α β : Fin 2}

open Code Internal Forest
variable [DecidableEq K] {θ : Line m → Bool} {A₀ : Wire} {e₀ : A₀ K}
  {f₀ : Square.Routine d q 1} {P₀ : ℕ[X]} {D₀ ε : ℝ}

variable {W : Wire} {b₀ : W K} {p₀ : Line m → Code W Scalar} {kit : Reach.Tools d q}
  {G C : ℕ} {P₁ P₂ : ℕ[X]} {z₀ : Fin q → K}

def row (s : Layout m q) (θ : T → Bool) (r : Code A₀ (Flat.Weights m)) :
    Code A₀ (Mat Unit (Line q)) :=
  .matrix fun _ i =>
    match s.slot i.1 with
    | none => .lit false
    | some e => if θ (e,i.2) then .atIdx r (e,i.2) else .lit false

theorem row_ok {r₀ : Code A₀ (Flat.Weights m)} (s : Layout m q) (θ : T → Bool)
    (hh : 2 ≤ h) (hr : Cost g r₀ e₀ u 0 h) :
    Cost g (row s θ r₀) e₀ (replicateRow Unit (s.slice (chooseRow θ u))) (8*q+2) h := by
  suffices Cost g (row s θ r₀) e₀ (replicateRow Unit (s.slice (chooseRow θ u)))
      (matCost (Fintype.card Unit) (Fintype.card (Line q)) 2) h by
    exact this.weaken (by simp [matCost,Line];omega) le_rfl
  apply Cost.matrix
  rintro j ⟨l,α⟩
  simp only [replicateRow_apply,Layout.slice]
  cases he : s.slot l with
  | none => exact (Cost.lit g e₀ false).weaken (by decide) hh
  | some i =>
    cases ht : θ (i,α)
    · simpa only [ht,chooseRow,Bool.false_eq_true,ite_false] using
        (Cost.lit g e₀ false).weaken (by decide : 1 ≤ 2) hh
    · simpa only [ht,chooseRow,ite_true] using hr.get (i,α)

def lastCol (s : Layout m q) (p : T → Code A₀ Scalar) : Code A₀ (Mat (Line q) Unit) :=
  .matrix fun i _ =>
    match s.slot i.1 with
    | none => .lit false
    | some e => p (e,i.2)

theorem col_ok (s : Layout m q) (hh : 2 ≤ h)
    (hp : ∀ e, Cost g (p₀ e) b₀ (v e) 4 h) :
    Cost g (lastCol s p₀) b₀ (replicateCol Unit (s.slice v)) (16*q) h := by
  suffices Cost g (lastCol s p₀) b₀ (replicateCol Unit (s.slice v))
      (matCost (Fintype.card (Line q)) (Fintype.card Unit) 4) h by
    exact this.weaken (by simp [matCost,Line];omega) le_rfl
  apply Cost.matrix
  rintro ⟨l,α⟩ _
  simp only [replicateCol_apply,Layout.slice]
  cases he : s.slot l with
  | none => exact (Cost.lit g b₀ false).weaken (by decide) hh
  | some i => exact hp _

def load (d : ℕ) (s : Layout m q) (θ : T → Bool) (p : T → Code W Scalar) :
    Code (Input d m W) (Reach.Ask d q) :=
  .pair (.seq .fst .fst) (.pair (row s θ (.seq .fst (.seq .snd .snd)))
    (.pair (s.readCore (.seq .fst (.seq .snd .fst))) (.seq .snd (lastCol s p))))

def loadW (q : ℕ) := 8*q+2+(matCost (q*2) (q*2) 4+16*q)
end Lens
end Rank2.Local

