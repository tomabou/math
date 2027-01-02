import NR15.Flag.BayStream
/-! Preservation of every local window and hence of the full
prefix potential under a physical relocation. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux.Ridge
open NR53 NR53.Packing NR53.Phys NR53.Phys.Bands Finset NR15.Run
open NR53.Front (Cabinet)
open NR15.Flag.Aux.Pulse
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

variable {V : Logbook x} {W : Logbook y}

def Mirrors (p : Level.Sound n x) (p' : Level.Sound m y) (V : Logbook x) (W : Logbook y)
    (u : Log) (σ : Fin n → Fin m) :=
  ∀ q z, Lift p p' u σ q z → ∀ i < width q, Pulse.Echo (W z i) (V q i)

variable (q₀ : root p₀ q) (z₀ : root p₁ z)
    (j₀ : paired p₀ p₁ u σ q z)
include p₀ p₁ a g₀ q₀ z₀ j₀

theorem retention (t : k < cut p₀ u q) : Lift p₀ p₁ u σ (cell p₀ q k) (cell p₁ z k) := by
  have l : k ≤ pos p₀ q := Nat.le_of_lt_succ (t.trans_le (bound_cut p₀ u q))
  have h := (current l).1
  have w := (along_kept p₀ p₁ g₀ a h).mpr ((current l).2.trans_lt t)
  obtain ⟨r,v⟩ := relocate p₀ p₁ g₀ a w
  have b := (transferred p₀ p₁ g₀ a q₀ z₀ v j₀).mp h
  have e := cell_here b
  rw [← v.time p₀ p₁ g₀ a,(current l).2] at e
  exact e.symm ▸ v

theorem runs_equal (t : k ≤ cut p₀ u q) : time p₀ q k = time p₁ z k :=
  sum_congr rfl fun _ h =>
    (retention p₀ p₁ g₀ a q₀ z₀ j₀ ((mem_range.mp h).trans_le t)).same_width p₀ p₁

variable (e₀ : Mirrors p₀ p₁ V W u σ)
include e₀
theorem replayed (h : d < time p₀ q (cut p₀ u q)) :
    Pulse.Echo (stream p₁ W z d) (stream p₀ V q d) := by
  obtain ⟨i,t,k,l⟩ := time_locate h
  have r := retention p₀ p₁ g₀ a q₀ z₀ j₀ t
  have b : i ≤ pos p₀ q := Nat.le_of_lt_succ (t.trans_le (bound_cut p₀ u q))
  have w : i ≤ pos p₁ z := by
    rw [equal_length p₀ p₁ g₀ a q₀ z₀ j₀] at t
    exact Nat.le_of_lt_succ (t.trans_le (Meter.base_cap p₀ p₁ u σ z))
  have y := runs_equal p₀ p₁ g₀ a q₀ z₀ j₀ t.le
  have y₁ := runs_equal p₀ p₁ g₀ a q₀ z₀ j₀ (show i+1 ≤ _ from t)
  rw [entry_at V b k l,entry_at W w (y.symm.trans_le k) (l.trans_eq y₁),← y]
  exact e₀ _ _ r _ (by rw [time_next] at l;omega)

omit q₀ z₀ j₀ in
theorem matched : Meter.Matches p₀ p₁ (meter p₀ V) (meter p₁ W) u σ := by
  constructor
  · intro r z r₀ z₀ j₀
    rw [← equal_length p₀ p₁ g₀ a r₀ z₀ j₀]
    exact runs_equal p₀ p₁ g₀ a r₀ z₀ j₀ le_rfl
  intro r z r₀ z₀ j₀
  apply Pulse.transport
  intro i h
  rw [Nat.zero_add]
  exact replayed p₀ p₁ g₀ a r₀ z₀ j₀ e₀ h

end NR15.Flag.Aux.Ridge

