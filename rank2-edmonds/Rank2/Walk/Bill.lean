import Rank2.Walk.Find

/-! Pay for the owner array by a second count of retained sites.
Discarding a group transfers the unused part of this charge to a
request, allowing a linear scan and a linear number of clear writes. -/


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


def occupied (u : Roster m) := ∑ j ∈ u.held, (u.area j).card
def extra (u : Roster m) := 8*occupied u + u.tasks.requests.length*(32*m)

def bill (k : ℕ) (ρ : Rates) (u : Cover m) (G : Area m) (s : Roster m) :=
  charge k ρ u G s + extra s

def roundBill (m k : ℕ) (ρ : Rates) (f : Jobs m) :=
  passCost m k ρ f + (8*m+f.requests.length*(32*m):ℕ)

theorem bill_empty (ρ : Rates) (k : ℕ) (u : Cover m) : bill k ρ u ∅ (Roster.empty m) = 0 := by
  rw [bill,begin];simp [extra,Roster.empty,occupied,Jobs.nil]

theorem final_bill (hc : Licensed a₀ ρ) (hl : Clean g h B D₂ l) (hs : Sound k B D₂ l G u₁) :
    bill k ρ l.page G u₁ ≤ roundBill m k ρ u₁.tasks :=
  add_le_add (finish hc hl hs) (Nat.cast_le.mpr
    (Nat.add_le_add_right (Nat.mul_le_mul_left 8 hs.area_sum) _))

theorem occupied_keep (hi : i ∉ u₁.held) (t : Trail m) :
    occupied (u₁.keep i t) = t.area.card + occupied u₁ := by
  simp only [occupied,Roster.area,Roster.keep,sum_insert hi,Function.update_self]
  apply congrArg (t.area.card + ·)
  exact sum_congr rfl (fun j hj => by rw [Function.update_of_ne
    (show j ≠ i from fun h => hi (h ▸ hj))])

theorem extra_keep (hi : i ∉ u₁.held) (t : Trail m) :
    extra u₁ + 5*t.area.card + 3*t.area.card = extra (u₁.keep i t) := by
  rw [extra,extra,occupied_keep hi]
  change _ = 8*(_+_) + u₁.tasks.requests.length*(32*m)
  ring

theorem extra_solo (hs : Sound k B D₂ l G u₁) (hf : f.requests.length = 1)
    (t : Trail m) : extra u₁ + 5*t.area.card ≤ extra (u₁.pay f) := by
  rw [extra,extra,Roster.sum_pay hf,Nat.add_mul _ 1 (32*m), one_mul]
  have h₁ : occupied u₁ ≤ m := hs.area_sum
  have h₂ : t.area.card ≤ m := by simpa using t.area.card_le_univ
  omega

theorem extra_pair (hs : Sound k B D₂ l G u₁) (hf : f.requests.length = 1)
    (t : Trail m) (j : Fin m) :
    extra u₁ + (5*t.area.card + 11*m) + 3*(u₁.area j).card ≤ extra (u₁.pay f) := by
  rw [extra,extra,Roster.sum_pay hf,Nat.add_mul _ 1 (32*m), one_mul]
  have h₁ : occupied u₁ ≤ m := hs.area_sum
  have h₂ : t.area.card ≤ m := by simpa using t.area.card_le_univ
  have h₃ : (u₁.area j).card ≤ m := by simpa using (u₁.area j).card_le_univ
  omega

end Round
end Rank2.Local

