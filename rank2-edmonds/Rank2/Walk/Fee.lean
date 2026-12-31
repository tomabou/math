import Rank2.Walk.Bill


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

namespace Round
open Code Internal
variable {z : Fin d → K} {D₂ : Forest.EntryTable m 2 K}
  {R : Fin (2*m) → Fin (2*m) → Fin (2*m)} {Y : Lens.Banks m K}
  {E E' : Finset (Line m)} {f f' : Jobs m}

variable {a₀ : Gear d m k} {ρ : Rates} {C₀ : Cover m} 

variable {t t' : Trail m} {G G' : Area m}

variable {u₁ u₂ : Roster m}


theorem keep_bill (hc : Sound k B D₂ l G u₁) (hi : i ∉ G) (ρ : Rates) (t : Trail m) :
    bill k ρ l.page G u₁ + allowance m k ρ t + findW t.area none + due k ρ l.page i +
      ((3*t.area.card:ℕ):ℝ) ≤ bill k ρ l.page (insert i G) (u₁.keep i t) := by
  have hu : i ∉ u₁.held := fun hx => hi (hc.sub hx)
  have he : (extra u₁:ℝ) + ((5*t.area.card:ℕ):ℝ) + ((3*t.area.card:ℕ):ℝ) =
      (extra (u₁.keep i t):ℝ) := by exact_mod_cast extra_keep hu t
  unfold bill
  rw [findW, ← keep_fee l.page hi hu k ρ t, ← he]
  exact le_of_eq (by ring)

theorem solo_bill (hc : Licensed a₀ ρ) (hs : Sound k B D₂ l G u₁) (hi : i ∉ G)
    (hf : Solo k B D₂ l i u₁.tasks.skip f) (t : Trail m) :
    bill k ρ l.page G u₁ + allowance m k ρ t + findW t.area none +
      (due k ρ l.page i + Lens.fixW m ρ.sort) + 84*m ≤ bill k ρ l.page (insert i G) (u₁.pay f) := by
  have hu : i ∉ u₁.held := fun hx => hi (hs.sub hx)
  have he : (extra u₁:ℝ) + ((5*t.area.card:ℕ):ℝ) ≤ (extra (u₁.pay f):ℝ) := by
    exact_mod_cast extra_solo hs hf.count t
  unfold bill
  rw [findW]
  linarith only [he,solo_fee hc l.page hi hu hf t]

theorem pair_bill (hc : Licensed a₀ ρ) (hs : Sound k B D₂ l G u₁) (hi : i ∉ G)
    (hj : j ∈ u₁.held) (hf : Linked k B D₂ l i j f)
    (t : Trail m) (r : Fin m) :
    bill k ρ l.page G u₁ + allowance m k ρ t + findW t.area (some (j,r)) +
      joinW m k ρ + 84*m + ((3*(u₁.area j).card:ℕ):ℝ) ≤ bill k ρ l.page (insert i G) (u₁.pay f) := by
  have hu : i ∉ u₁.held := fun hx => hi (hs.sub hx)
  have he : (extra u₁:ℝ) + ((5*t.area.card+11*m:ℕ):ℝ) + ((3*(u₁.area j).card:ℕ):ℝ) ≤
      (extra (u₁.pay f):ℝ) := by exact_mod_cast extra_pair hs hf.2.2.2 t j
  unfold bill
  rw [findW]
  linarith only [he,pair_fee hc l.page hi hu hj hf t]

end Round
end Rank2.Local
