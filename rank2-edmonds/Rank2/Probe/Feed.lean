import Rank2.Probe.Math

/-! Gather only the selected positions, never the whole long row. -/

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

abbrev Seed (d m : ℕ) := Both (Point d) (Both (Mat (Line m) (Line m)) (Flat.Weights m))

def chooseRow (θ : T → Bool) (u : T → K) (i : T) := if θ i then u i else 0

def rule (C : Route m) (j : T) := fun i => decide (C.root i = j)
omit [DecidableEq K] in
theorem rule_eq (H : Flat m K) (j : T) :
    chooseRow (rule H.toRoute j) H.wt = H.axis j := by
  funext i; simp [chooseRow,rule,Flat.axis]

omit [DecidableEq K] in
theorem choose_all (u : T → K) : chooseRow (fun _ => true) u = u := by
  funext i;simp [chooseRow]

def singleCol (s : Layout m q) (θ : T → Bool) (r : Code A₀ (Flat.Weights m)) :
    Code A₀ (Mat (Line q) (Fin 1)) :=
  .matrix fun i _ =>
    match s.slot i.1 with
    | none => .lit false
    | some e => if θ (e,i.2) then .atIdx r (e,i.2) else .lit false

theorem single_ok {r₀ : Code A₀ (Flat.Weights m)} (s : Layout m q) (θ : T → Bool)
    (hh : 2 ≤ h) (hr : Cost g r₀ e₀ u 0 h) :
    Cost g (singleCol s θ r₀) e₀ (replicateCol (Fin 1) (s.slice (chooseRow θ u))) (12*q) h := by
  suffices Cost g (singleCol s θ r₀) e₀ (replicateCol (Fin 1) (s.slice (chooseRow θ u)))
      (matCost (Fintype.card (Line q)) (Fintype.card (Fin 1)) 2) h by
    exact this.weaken (by simp [matCost,Line];omega) le_rfl
  apply Cost.matrix
  rintro ⟨l,α⟩ j
  simp only [replicateCol_apply,Layout.slice]
  cases he : s.slot l with
  | none => exact (Cost.lit g e₀ false).weaken (by decide) hh
  | some i =>
    cases ht : θ (i,α)
    · simpa only [ht,chooseRow,Bool.false_eq_true,ite_false] using
        (Cost.lit g e₀ false).weaken (by decide : 1 ≤ 2) hh
    · simpa only [ht,chooseRow,ite_true] using hr.get (i,α)

def flip (q : ℕ) : Code (Mat (Line q) (Line q)) (Mat (Line q) (Line q)) :=
  .matrix fun i j => .get .arg j i

theorem flip_ok (hb : Small g h B) :
    Cost g (flip m) B Bᵀ (matCost (m*2) (m*2) 4) h := by
  rw [← line_size]
  exact Cost.matrix (fun i j => (Cost.arg (A:=Mat T T) (g:=g) (h:=h) (x:=B) hb).cell j i)

def gather (s : Layout m q) (θ : T → Bool) (d : ℕ) : Code (Seed d m) (Station.Input d q 1) :=
  .pair .fst (.pair (.seq (s.readCore (.seq .snd .fst)) (flip q))
    (.pair (singleCol s θ (.seq .snd .snd))
      (.pair (.tab fun _ => .lit false) (.matrix fun _ _ => .lit false))))

end Lens
end Rank2.Local

