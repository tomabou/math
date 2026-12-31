import Rank2.Begin.Compute

/-! The reduction of the global bound to the numerical choices of
budgets. The code is selected before the field, gauge and input. -/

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

namespace Improve
variable {A₀ : Matrix (Fin n) (Line m) K} {D₀ : Matrix (Line m) (Fin p) K}
  {R : Fin (2*m) → Fin (2*m) → Fin (2*m)} {Y Y' : Lens.Banks m K}
  {V V' : Shelf.Cache k (7*m) K} {j₁ j₂ : ℕ} {w₀ w₁ w₂ : ℝ}

variable {a₀ : Gear d m k} {ρ : Rates}


def Fits (a : Gear d m k) (n p w : ℕ) (H : ℕ[X]) :=
  ∀ h, 2 ≤ h → ∃ ρ, Licensed a h ρ ∧
    work m n p k ρ ≤ w ∧ ρ.peak ≤ H.eval (h+d+m+k)

theorem wins {H : ℕ[X]} (hf : Fits a₀ n p w H) :
    Wins (program a₀ n p) k w H := by
  intro K _ _ g h z A B D hh hz ha hb hd
  obtain ⟨r,hr,hw,hp⟩ := hf h hh
  have hv := ((program_ok hr hz ha hb hd).weaken hw hp).runs
  obtain ⟨⟨b,x⟩,he,hs,ht,hf⟩ := hv
  exact ⟨b,x,he,hs.1,hs.2,ht,hf⟩

end Improve
end Rank2.Local

