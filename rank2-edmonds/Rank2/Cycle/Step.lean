import Rank2.Cycle.Apply
/-! Each individual pass, including the newly issued equations,
produces evidence for continuing or for a final witness. -/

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

open History
variable {α β γ : Fin 2} {g : Gauge K} {h h' : ℕ} {l l' : Log m K} {H : Flat m K}
  {C : Route m} {t : Eqn m K} {o : Policy m} {U₀ : Cover m}

open Finset
open scoped Classical
variable {N t : ℕ} {δ : Fin 2} {i₀ j₀ : Fin m}

open Code Forest Internal
variable {z : Fin d → K} {D₂ : EntryTable m 2 K} {f : Jobs m} {r₀ : ℝ}
  {s s' : Shelf m k} {w₁ : Wish m}

namespace Cycle
variable {A₀ : Matrix (Fin n) (Line m) K} {D₀ : Matrix (Line m) (Fin p) K}
  {R : Fin (2*m) → Fin (2*m) → Fin (2*m)} {Y Y' : Lens.Banks m K}
  {V V' : Shelf.Cache k (7*m) K} {j₁ j₂ : ℕ} {w₀ w₁ w₂ : ℝ}

variable {a₀ : Gear d m k} {ρ : Rates}

variable [DecidableEq K]


def step (a : Gear d m k) (n : ℕ) (t : History.Tag m k) :
    Actions (Board d m k n) (Control m k n) :=
  (Round.firstSide (Round.pass a.pass t.2) (Extra m k n)).bind (applyBatch a n t)

theorem step_ok (hc : Licensed a₀ ρ) (hs : Active g ρ j₁ z A₀ B D₀ D₂ s l V)
    (ha : ∀ i, l.flat.In (A₀.row i)) (hj : j₁ ≤ k^2)
    (hy : Lens.pairOK g ρ.pass.t B l ∅ Y)
    (R : Fin (2*m) → Fin (2*m) → Fin (2*m)) :
    Pays g (step a₀ n (s,l.page)) (board z A₀ B D₂ l R Y V)
      (Settled g ρ j₁ z A₀ B D₀ D₂ s l R) ρ.peak := by
  have hp := Round.pass_ok hc.pass (hs.setup hc) hc.pos hy R
  unfold step
  apply (Round.firstSide_ok (hp.weaken hc.query) (Q:=Extra m k n) (A₀,V)).bind_same
  rintro f ⟨x,u⟩ w ⟨hu,hf,ht,⟨Y',hx,hy'⟩,hw⟩
  dsimp only at hu hx
  subst x u
  exact applyBatch_ok hc hs ha hj hf ht hy' hw R

end Cycle
end Rank2.Local

