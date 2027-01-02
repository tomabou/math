import NR15.Flag.WarmParallel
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


def opens (p : Level.Sound n x) (b : ℕ) (q : Slot x) :=
  b + reservation (extentCount x) (rank p q) q.val 0
def closes (p : Level.Sound n x) (b : ℕ) (q : Slot x) :=
  opens p b q + extentCount x

def cutoff (N : ℕ) (p : Level.Sound n x) (b : ℕ) (q : Slot x) :=
  Zone.base N (opens p b q) 0
def terminal (N : ℕ) (p : Level.Sound n x) (b : ℕ) (q : Slot x) :=
  Zone.base N (closes p b q) 0

theorem ordered_times (r₀ : rank p q < rank p r ∨ rank p q = rank p r ∧ q.val < r.val) :
    closes p b q ≤ opens p b r := by
  have y : roomAt (extentCount x) (rank p q) q.val <
      roomAt (extentCount x) (rank p r) r.val := by
    rcases r₀ with a|⟨e,h⟩
    · exact ahead a q.isLt
    unfold roomAt;rw [e];exact Nat.add_lt_add_left h _
  have h := Nat.mul_le_mul_right (extentCount x) y
  rw [Nat.succ_mul] at h
  unfold closes opens reservation roomAt at *
  omega

theorem within_end (dim : n ≤ N) : closes p b q ≤ b + duration (extentCount x) N := by
  have y : roomAt (extentCount x) (rank p q) q.val <
      roomAt (extentCount x) (Zone.step N) 0 := ahead (rank_small dim p q) q.isLt
  have h := Nat.mul_le_mul_right (extentCount x) y
  rw [Nat.succ_mul] at h
  unfold closes opens duration reservation roomAt at *
  omega

theorem mono_mark (h : d ≤ f) : Zone.base N d 0 ≤ Zone.base N f k := by
  apply Nat.mul_le_mul_left
  unfold Zone.ticket
  have := Nat.mul_le_mul_left (Zone.step N) h
  omega

theorem ordered_marks (r₀ : rank p q < rank p r ∨ rank p q = rank p r ∧ q.val < r.val) :
    terminal N p b q ≤ cutoff N p b r := mono_mark (ordered_times r₀)

theorem inside_slot (root₀ : root p q) (e : under p q r) :
    b + slotNo p r = opens p b q + pos p r := by
  rw [slotNo,opens,high_eq root₀ e,← e.2.1]
  unfold reservation roomAt;omega

structure Schedule (p : Level.Sound n x) (t : Slot x → ℕ)
    (q : Slot x) (b d : ℕ) : Prop where
  before : ∀ r, under p q r → t r < closes p b q
  after : ∀ i, d ≤ i → ∀ r c, Beat p q r c i → opens p b q ≤ t r

variable {t : Slot x → ℕ}
theorem Schedule.start (v : Schedule p t q b d) :
    Vessel.Ahead p q N t (cutoff N p b q) d :=
  fun i e r c u => mono_mark (v.after i e r c u)

theorem Schedule.endAt (v : Schedule p t q b d) (dim : n ≤ N) (e : under p q r) :
    Zone.endAt N (address N p t r) ≤ terminal N p b q :=
  Zone.before (rank_small dim p r) (v.before r e)

theorem initial_schedule (root₀ : root p q) : Schedule p (slotNo p) q 0 0 := by
  constructor
  · intro r e
    have h := inside_slot (b:=0) root₀ e
    have k := pos_small p r
    unfold closes;omega
  intro _ _ r _ u
  have h := inside_slot (b:=0) root₀ u.sub
  omega

include p₀ p₁ g₀ a
theorem moved_schedule (clock₀ : Clock p₀ t b) (z₀ : root p₁ z) :
    Schedule p₁ (move p₀ p₁ u σ b t) z b (time p₁ z (base p₀ p₁ u σ z)) := by
  constructor
  · intro r e
    rw [move]
    split
    next h =>
      exact (clock₀.limit _).trans_le ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
    rw [inside_slot z₀ e,closes]
    exact Nat.add_lt_add_left (pos_small p₁ r) _
  intro i h r c v
  rw [move]
  split
  next g =>
    obtain ⟨q,l⟩ := g
    exact (h.not_gt (l.before_base p₀ p₁ g₀ a z₀ v)).elim
  rw [inside_slot z₀ v.sub]
  exact Nat.le_add_right _ _

end NR15.Flag.Aux.Ridge
