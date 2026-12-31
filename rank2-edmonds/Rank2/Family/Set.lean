import Rank2.Family.Endpoints
/-! Active and archived equation indices. -/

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

open scoped Classical
namespace Page

def stored (u : Cover m) := Finset.univ.filter fun e => u.recs e ≠ none
def active (u : Cover m) := Finset.univ.filter fun e =>
  ∃ o, u.recs e = some o ∧ o.ends.l.1 ∉ u.route.dead
def own (u : Cover m) (j : Fin m) := Finset.univ.filter fun e =>
  ∃ o, u.recs e = some o ∧ o.ends.l.1 ∈ u.route.zone j

variable {u : Cover m}
@[simp] theorem mem_stored : e ∈ u.stored ↔ u.recs e ≠ none := by simp [stored]
@[simp] theorem mem_active : e ∈ u.active ↔ ∃ o, u.recs e = some o ∧ o.ends.l.1 ∉ u.route.dead := by
  simp [active]
@[simp] theorem mem_own :
    e ∈ u.own j ↔ ∃ o, u.recs e = some o ∧ o.ends.l.1 ∈ u.route.zone j := by simp [own]

theorem at_active (he : u.recs e = some o) : e ∈ u.active ↔ o.ends.l.1 ∉ u.route.dead := by
  simp [he]

theorem at_own (he : u.recs e = some o) : e ∈ u.own j ↔ o.ends.l.1 ∈ u.route.zone j := by
  simp [he]

theorem own_active (u : Cover m) (j : Fin m) : u.own j ⊆ u.active := by
  intro e he
  obtain ⟨o,h₁,h₂⟩ := mem_own.mp he
  exact (at_active h₁).mpr (Route.dead_outside h₂)

theorem active_stored (u : Cover m) : u.active ⊆ u.stored := by
  intro e he
  obtain ⟨o,h₁,_⟩ := mem_active.mp he
  rw [mem_stored,h₁];simp

theorem stored_bound (u : Cover m) : u.stored.card ≤ 2*m := by
  simpa [Line,mul_comm] using u.stored.card_le_univ

theorem active_bound (u : Cover m) : u.active.card ≤ 2*m :=
  (Finset.card_le_card u.active_stored).trans u.stored_bound

theorem own_disjoint (hu : u.route.Split) {s : Area m} :
    (s : Set (Fin m)).PairwiseDisjoint u.own := by
  intro i _ j _ hij
  apply Finset.disjoint_left.mpr
  intro e he he'
  obtain ⟨o,hr,hi⟩ := mem_own.mp he
  exact hij (hu hi ((at_own hr).mp he'))

end Page
end Rank2.Local

