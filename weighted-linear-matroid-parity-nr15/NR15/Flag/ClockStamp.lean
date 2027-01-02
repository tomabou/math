import NR15.Flag.ClockFace
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux.Ridge
open NR53 NR53.Packing NR53.Phys NR53.Phys.Bands NR53.Front Finset NR15.Run
open NR15.Tier.Fold
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n d f k l m b N R H h : ℕ}
  {x : Cabinet F} {i j : Fin n}
  {q r s : Slot x} {p : Level.Sound n x}


variable {t : Slot x → ℕ} (o : Clock p t b) (a : n ≤ N)
def address (N : ℕ) (p : Level.Sound n x) (t : Slot x → ℕ) (q : Slot x) :=
  Zone.base N (t q) (rank p q)
def keepers (N : ℕ) (p : Level.Sound n x) (t : Slot x → ℕ) (q : Slot x) : Set ℕ :=
  {m | ∃ r, under p q r ∧ Zone.inside N (address N p t r) m}

theorem keeper {i : ℕ} (w : i ∈ keepers N p t q) : i ∈ Zone.arms N (rank p q) := by
  obtain ⟨r,h,u⟩ := w
  rw [h.2.1]
  exact ⟨t r,u⟩

theorem keepers_mono (w : under p q r) : keepers N p t r ⊆ keepers N p t q := by
  rintro i ⟨s,h,a⟩
  exact ⟨s,w.trans h,a⟩

namespace Clock
include o
theorem le (w : under p q r) : t r ≤ t q := by
  induction q using WellFounded.induction (measure t).wf with
  | h q ih =>
    by_cases e : q=r
    · rw [e]
    obtain ⟨s,y,z⟩ := step w e
    exact (ih s (o.earlier y.1) z).trans (o.earlier y.1).le

include a
theorem before (w : t q < t r) :
    Zone.endAt N (address N p t q) ≤ address N p t r :=
  Zone.before (rank_small a p q) w

theorem low (e : Child p q r) {i : ℕ} (w : i ∈ keepers N p t r) :
    i < address N p t q := by
  obtain ⟨u,h,v⟩ := w
  exact v.2.trans_le (Zone.before (rank_small a p u) ((o.le h).trans_lt (o.earlier e)))

theorem split {i : ℕ} (v : Zone.inside N (address N p t q) i)
    (w : Zone.inside N (address N p t r) i) : q = r := by
  have h (k : Slot x) (e : Zone.inside N (address N p t k) i) : address N p t k ≤ i :=
    le_trans (by unfold Zone.start Zone.mark;omega) e.1
  rcases lt_trichotomy (t q) (t r) with e|e|e
  · exact (v.2.not_ge ((o.before a e).trans (h _ w))).elim
  · exact o.unique e
  exact (w.2.not_ge ((o.before a e).trans (h _ v))).elim

theorem branches (l : Child p q r) (m : Child p q s) {i : ℕ}
    (v : i ∈ keepers N p t r) (w : i ∈ keepers N p t s) : r = s := by
  obtain ⟨q₁,y₁,z₁⟩ := v
  obtain ⟨q₂,y₂,z₂⟩ := w
  obtain rfl := o.split a z₁ z₂
  exact l.unique m (y₁.2.2 (home p _)) (y₂.2.2 (home p _))
end Clock
end NR15.Flag.Aux.Ridge
