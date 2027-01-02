import NR15.Flag.ClockFace
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux.Ridge
open NR53 NR53.Packing NR53.Phys NR53.Phys.Bands Finset NR15.Run
open NR53.Front (Cabinet)
open NR15.Tier.Fold
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n d f k l m b N R H h : ℕ}
  {x : Cabinet F} {i j : Fin n}
  {q r s : Slot x} {p : Level.Sound n x}

variable {y : Cabinet F} {p' : Level.Sound m y} {z : Slot y}
    {σ : Fin n → Fin m} {u : Log} {Z : Set (Fin n)}
    {e g : ℕ}
    (p₀ : Level.Sound n x) (p₁ : Level.Sound m y)
    (g₀ : Ordered.Growing n x 0)
    (a : Retained x y u σ Z)

variable {z' : Slot y} (v : Lift p₀ p₁ u σ q z)

variable {t : Slot x → ℕ} {t' : Slot y → ℕ} (o : Clock p₀ t b)

def Retold (p₀ : Level.Sound n x) (p₁ : Level.Sound m y) (u : Log)
    (σ : Fin n → Fin m) (z : Slot y) := ∃ q, Lift p₀ p₁ u σ q z

def move (p₀ : Level.Sound n x) (p₁ : Level.Sound m y) (u : Log)
    (σ : Fin n → Fin m) (b : ℕ) (t : Slot x → ℕ) (z : Slot y) :=
  if h : Retold p₀ p₁ u σ z then t h.choose else b + slotNo p₁ z

local notation "roll₀" => (move p₀ p₁ u σ b t)
include a g₀

theorem Lift.same_stamp (v : Lift p₀ p₁ u σ q z) : roll₀ z = t q := by
  have h : Retold p₀ p₁ u σ z := ⟨_,v⟩
  rw [move,dite_eq_left h,← v.other p₀ p₁ g₀ a h.choose_spec]

include o
theorem Clock.lt_iff : roll₀ z < b ↔ Retold p₀ p₁ u σ z := by
  constructor
  · intro e
    by_contra h
    rw [move,dite_eq_right h] at e
    exact e.not_ge (Nat.le_add_right _ _)
  rintro ⟨q,w⟩
  rw [w.same_stamp p₀ p₁ g₀ a]
  exact o.limit _

theorem Clock.unique_move : Function.Injective roll₀ := by
  intro z z' e
  by_cases h : Retold p₀ p₁ u σ z
  · have g := (Clock.lt_iff p₀ p₁ g₀ a o).mpr h
    rw [e] at g
    obtain ⟨q,v⟩ := h
    obtain ⟨r,w⟩ := (Clock.lt_iff p₀ p₁ g₀ a o).mp g
    rw [v.same_stamp p₀ p₁ g₀ a,w.same_stamp p₀ p₁ g₀ a] at e
    obtain rfl := o.unique e
    exact v.one p₀ p₁ w
  have m : ¬Retold p₀ p₁ u σ z' := fun u =>
    h ((Clock.lt_iff p₀ p₁ g₀ a o).mp (e.trans_lt ((Clock.lt_iff p₀ p₁ g₀ a o).mpr u)))
  rw [move,dite_eq_right h,move,dite_eq_right m] at e
  exact unique_slot (Nat.add_left_cancel e)

theorem Clock.next (k : m ≤ N) : Clock p₁ roll₀ (b + duration (extentCount y) N) := by
  refine ⟨unique_move p₀ p₁ g₀ a o,?_,?_⟩
  · intro z
    rw [move]
    split
    · exact (o.limit _).trans_le (Nat.le_add_right _ _)
    exact Nat.add_lt_add_left (duration_gt k _ _) _
  intro q r w
  by_cases h : Retold p₀ p₁ u σ q
  · obtain ⟨l,e⟩ := h
    obtain ⟨d,c,g⟩ := e.child_back p₀ p₁ g₀ a w
    rw [g.same_stamp p₀ p₁ g₀ a,e.same_stamp p₀ p₁ g₀ a]
    exact o.earlier c
  conv_rhs => rw [move,dite_eq_right h]
  rw [move]
  split
  · exact (o.limit _).trans_le (Nat.le_add_right _ _)
  exact Nat.add_lt_add_left (enter w) _

end NR15.Flag.Aux.Ridge
