import Rank2.Cycle.Plan

/-! One recurring charge per pass. Everything else is paid for by
the total number of requests, changed columns and eliminated roots. -/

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


def overhead (m k : ℕ) (r : Rates) :=
  6*(m:ℝ)*Round.budget m k r.pass + 246*m

def perRequest (m k : ℕ) (r : Rates) :=
  Round.requestCost m k r.pass + 32*m + toll r.scale r.slack k

def perEdit (n m : ℕ) (r : Rates) : ℝ :=
  Lens.fixW m r.pass.sort + (n:ℝ)*65

def capital (n : ℕ) (r : Rates) (s : Shelf m k) (l : Log m K) :=
  purse r.scale r.slack s l + reserve l*perRequest m k r +
    (2*(Local.credit l:ℝ))*perEdit n m r

theorem overhead_nn (hc : Licensed a₀ ρ) : 0 ≤ overhead m k ρ := by
  have h := Round.budget_nn hc.pass
  unfold overhead; positivity

theorem perRequest_nn (hc : Licensed a₀ ρ) : 0 ≤ perRequest m k ρ := by
  have h₁ := Round.request_nn hc.pass
  have h₂ := hc.positive
  unfold perRequest toll History.base costUnit
  positivity

theorem perEdit_nn (n m : ℕ) (ρ : Rates) : 0 ≤ perEdit n m ρ := by
  unfold perEdit; positivity

theorem capital_nn (hc : Licensed a₀ ρ) (s : Shelf m k) (l : Log m K) (n : ℕ) :
    0 ≤ capital n ρ s l :=
  add_nonneg (add_nonneg (purse_nn hc.positive _ _ _)
    (mul_nonneg (Nat.cast_nonneg _) (perRequest_nn hc)))
    (mul_nonneg (by positivity) (perEdit_nn ..))

omit [Field K] in
theorem edits_le (n : ℕ) (l l' : Log m K) (f : Jobs m) (r : Rates) :
    ((186*m+Lens.cleanCount l l' f.skip * Lens.fixW m r.pass.sort:ℕ):ℝ) +
      ((Verify.scanW n l.page l'.page:ℕ):ℝ) ≤ 200*m + alterations l l' f * perEdit n m r := by
  have h := Lens.cleanCount_le l l' f
  have h₁ : Lens.cleanCount l l' f.skip ≤ alterations l l' f := by omega
  have h₂ : Verify.size l.page l'.page ≤ alterations l l' f := by unfold Verify.size;omega
  unfold perEdit Verify.scanW
  have hu : (Lens.cleanCount l l' f.skip:ℝ)*Lens.fixW m r.pass.sort ≤
      alterations l l' f*(Lens.fixW m r.pass.sort:ℝ) := by gcongr
  have hv : (n:ℝ)*Verify.size l.page l'.page*65 ≤ (n:ℝ)*alterations l l' f*65 := by gcongr
  push_cast
  linarith only [hu,hv]

theorem pass_le (m k : ℕ) (ρ : Rates) (f : Jobs m) :
    ((38*m:ℕ):ℝ) + Round.roundBill m k ρ.pass f +
      f.requests.length*toll ρ.scale ρ.slack k + 200*m =
      overhead m k ρ + f.requests.length*perRequest m k ρ := by
  unfold Round.roundBill Round.passCost overhead perRequest
  push_cast;ring

end Cycle
end Rank2.Local
