import Rank2.Cycle.Step
/-! All k² passes. The number of passes when the failure occurs is
irrelevant to the budget. -/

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


def repeatPass (a : Gear d m k) (n : ℕ) :
    ℕ → History.Tag m k → Round.Watch (Board d m k n) (Verify.Exit n m)
  | 0,_ => Flow.label none
  | j+1,u => (step a n u).bind fun t =>
    match t.2 with
    | none => repeatPass a n j t.1
    | some (i,e) => Flow.label (some (i,Verify.region t.1.2 e))

def price (n j : ℕ) (r : Rates) (s : Shelf m k) (l : Log m K) :=
  j * overhead m k r + capital n r s l

theorem price_le (hs : w₀ + capital n ρ s' l' ≤ overhead m k ρ + capital n ρ s l)
    (hw : w₁ ≤ price n j₁ ρ s' l') :
    w₀ + w₁ ≤ price n (j₁+1) ρ s l := by
  unfold price at *
  rw [Nat.cast_add,Nat.cast_one]
  linarith

theorem price_nn (hc : Licensed a₀ ρ) (n j : ℕ) (s : Shelf m k) (l : Log m K) :
    0 ≤ price n j ρ s l :=
  add_nonneg (mul_nonneg (Nat.cast_nonneg _) (overhead_nn hc)) (capital_nn hc s l n)

theorem repeatPass_ok (hc : Licensed a₀ ρ) (hs : Active g ρ j₁ z A₀ B D₀ D₂ s l V)
    (ha : ∀ i, l.flat.In (A₀.row i)) (hj : j₁+j₂ = k^2)
    (hy : Lens.pairOK g ρ.pass.t B l ∅ Y)
    (R : Fin (2*m) → Fin (2*m) → Fin (2*m)) :
    Pays g (repeatPass a₀ n j₂ (s,l.page)) (board z A₀ B D₂ l R Y V)
      (fun i _ w => Verify.HasExit k A₀ B D₀ i ∧ w ≤ price n j₂ ρ s l) ρ.peak := by
  induction j₂ generalizing j₁ s l Y V with
  | zero =>
    rw [repeatPass]
    rw [add_zero] at hj
    subst j₁
    exact Pays.label ⟨hs.progress.finish,price_nn hc ..⟩
  | succ j ih =>
    rw [repeatPass]
    apply (step_ok hc hs ha (by omega) hy R).bind_same
    rintro ⟨u,c⟩ y w ⟨s',l',V',Y',hu,rfl,hs',hy',he,hw⟩
    dsimp only at hu he
    subst u
    rcases c with _|⟨i,e⟩
    · apply (ih hs' he (by omega) hy').change
      exact fun _ _ _ h => ⟨h.1,price_le hw h.2⟩
    exact Pays.label ⟨he,price_le hw (price_nn hc n j s' l')⟩

end Cycle
end Rank2.Local

