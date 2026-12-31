import Rank2.Front.Weight

/-! One request can pay for growing two areas to the cutoff, one
collision search and one changed leaf. A retained site is paid for
only while retained. -/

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


def requestCost (m k : ℕ) (ρ : Rates) :=
  (2:ℝ)*((k^2:ℕ):ℝ)*budget m k ρ + joinW m k ρ + Lens.fixW m ρ.sort + 84*m

def baseCost (k : ℕ) (ρ : Rates) (u : Cover m) (G : Area m) :=
  (3*(G.card:ℝ) + ownership u G)*budget m k ρ

def charge (k : ℕ) (ρ : Rates) (u : Cover m) (G : Area m) (v : Roster m) :=
  baseCost k ρ u G + (v.weight k:ℝ)*budget m k ρ +
    v.tasks.requests.length*requestCost m k ρ

def passCost (m k : ℕ) (ρ : Rates) (f : Jobs m) :=
  6*(m:ℝ)*budget m k ρ + f.requests.length*requestCost m k ρ

theorem request_nn (hc : Licensed a₀ ρ) : 0 ≤ requestCost m k ρ := by
  have := budget_nn hc
  unfold requestCost;positivity

theorem due_nn (hc : Licensed a₀ ρ) (u : Cover m) (i : Fin m) : 0 ≤ due k ρ u i :=
  add_nonneg (budget_nn hc) (consult_nn hc u i)

theorem begin (k : ℕ) (ρ : Rates) (u : Cover m) : charge k ρ u ∅ (Roster.empty m) = 0 := by
  simp [charge,baseCost,ownership,Roster.empty,Roster.weight,Jobs.nil]

theorem finish (hc : Licensed a₀ ρ) (hl : Clean g h B D l) (hs : Sound k B D₂ l G u₁) :
    charge k ρ l.page G u₁ ≤ passCost m k ρ u₁.tasks := by
  have h₁ : (G.card:ℝ) ≤ m := by exact_mod_cast (by simpa using G.card_le_univ : G.card ≤ m)
  have h₂ : (ownership l.page G:ℝ) ≤ 2*m := by exact_mod_cast ownership_bound hl G
  have h₃ : (u₁.weight k:ℝ) ≤ m := by exact_mod_cast hs.weight
  unfold charge passCost baseCost
  rw [←add_mul];gcongr
  · exact budget_nn hc
  · linarith

theorem expandBase (u : Cover m) (hi : i ∉ G) (k : ℕ) (ρ : Rates) :
    baseCost k ρ u (insert i G) = baseCost k ρ u G + budget m k ρ + due k ρ u i := by
  unfold baseCost due consult
  rw [card_insert_of_notMem hi,ownership_insert u hi]
  push_cast;ring

theorem keep_fee (u : Cover m) (hi : i ∉ G) (hu : i ∉ u₁.held)
    (k : ℕ) (ρ : Rates) (t : Trail m) :
    charge k ρ u G u₁ + allowance m k ρ t + due k ρ u i =
      charge k ρ u (insert i G) (u₁.keep i t) := by
  unfold charge allowance
  rw [expandBase _ hi,Roster.weight_keep hu]
  simp only [Roster.keep,Nat.cast_add];ring

end Round
end Rank2.Local
