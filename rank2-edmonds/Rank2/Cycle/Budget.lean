import Rank2.Cycle.Purse
/-! Telescope in one inequality without taking a worst-case cost of a
successful pass and multiplying it by the number of passes. -/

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


theorem budget (hc : Licensed a₀ ρ) (n : ℕ) (hl : Clean g ρ.raw B D₂ l)
    (hf : f.Valid k B D₂ l)
    (ht : History.Change g ρ.raw B D₂ s l j₁ f.requests s' l' ρ.scale ρ.slack w₁)
    (hw : w₀ ≤ ((38*m:ℕ):ℝ) + Round.roundBill m k ρ.pass f)
    (hw₂ : w₂ ≤ ((186*m+Lens.cleanCount l l' f.skip*Lens.fixW m ρ.pass.sort:ℕ):ℝ) +
      ((Verify.scanW n l.page l'.page:ℕ):ℝ)) :
    w₀+w₁+w₂+capital n ρ s' l' ≤ overhead m k ρ + capital n ρ s l := by
  have hl' : Clean g ρ.raw B D₂ l' := ⟨ht.ledger.sound,ht.ledger.cited⟩
  have h₁ : (f.requests.length:ℝ) + reserve l' ≤ reserve l := by
    exact_mod_cast hf.balance hl hl' ht.lost ht.promise
  have h₂ : (alterations l l' f:ℝ) + 2*Local.credit l' ≤ 2*Local.credit l := by
    exact_mod_cast hf.changes hl hl' ht.lost ht.promise
  have hp := mul_le_mul_of_nonneg_right h₁ (perRequest_nn hc)
  have hq := mul_le_mul_of_nonneg_right h₂ (perEdit_nn n m ρ)
  have he := hw₂.trans (edits_le n l l' f ρ)
  unfold capital
  linarith only [hw,ht.cost,hp,hq,he,pass_le m k ρ f]

end Cycle
end Rank2.Local
