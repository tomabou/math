import NR53.InitLabPeriodAdjustData
import NR53.InitLabPeriodTurnFinal
import NR53.InitLabPeriodArrivalRead
import NR53.InitLabPeriodStrideCount

/-! A selected common motion keeps its original idle mask throughout a short walk. The residual width is an analysis parameter. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Period
open Front Phys Ordinary UpperFile Wedge Spin Spin.Deferred Recovery.Extract Substitute.Pool
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {Q : I → ℕ} {N u rank H d r m n : ℕ} {δ : ℝ}
namespace Bound
open Restitch
variable {k K N₀ j₀ : ℕ} {e : Stock.Engine F k δ} {X : Type}
namespace Turn
variable {a : Turn F} {x : I → Turn F}
  {M j H₀ N₁ R₀ : I → ℕ}
variable {w z i : ℕ}
variable {f : Mem ℕ} {cut : ℕ} {c : I → ℕ} {fee : I → Mem ℕ}

def atChosen (a : Turn F) (f : Mem ℕ) : ℕ → Turn F
  | 0 => a
  | j+1 => ((a.atChosen f j).adjust f).rested

def runChosen (a : Turn F) (f : Mem ℕ) (w : ℕ) := a.atChosen f (a.steps w)

theorem tick_chosen (a : Turn F) (f : Mem ℕ) (i : ℕ) :
    (a.atChosen f i).kit.tick = a.kit.tick + 2*i := by
  induction i with
  | zero => simp [atChosen]
  | succ i ih =>
    change (a.atChosen f i).kit.tick + 2 = _
    rw [ih]
    omega

theorem kept_chosen (a : Turn F) (f : Mem ℕ) (i : ℕ) :
    (a.atChosen f i).1.2 = a.1.2 ∧ (a.atChosen f i).2 = a.2 := by
  induction i with
  | zero => exact ⟨rfl,rfl⟩
  | succ i ih => exact ih

theorem scale_chosen (a : Turn F) (f : Mem ℕ) (i : ℕ) :
    (a.atChosen f i).scale = a.scale := congrArg (fun t => t.2.1.2.2.2.1) (a.kept_chosen f i).2

theorem running_chosen :
    i < a.steps w ↔ i < w ∧ (a.atChosen f i).within = true := by
  rw [within,decide_eq_true_eq,tick_chosen,scale_chosen,steps]
  omega

theorem spent_time (a : Turn F) (f : Mem ℕ) (w : ℕ) :
    (a.runChosen f w).kit.tick = a.kit.tick + 2*a.steps w :=
  a.tick_chosen f _

theorem chosen_expired (h : a.arrived w = false) :
    (a.runChosen f w).within = false := by
  have u := (still_owed h).2
  rw [within,runTo,tick_at,scale_at] at u
  rwa [within,runChosen,tick_chosen,scale_chosen]

theorem steps_le (a : Turn F) (h : w ≤ cut) : a.steps w ≤ a.steps cut :=
  min_le_min_right _ h

/-! Characterize each true test and each update on the strict prefix ending at the first contact or the period boundary. -/
def stoppedAt (a : Turn F) (f : Mem ℕ) (cut i : ℕ) :=
  decide (i = cut) || arrival (a.atChosen f i).kit.sheet

structure Passage (a : Turn F) (f : Mem ℕ) (cut w N : ℕ) : Prop where
  positive : 1 ≤ a.scale
  ambient : 1 ≤ N
  bound : w ≤ cut
  zero : w = 0 → cut = 0
  rows : a.params.2.1 ≤ a.scale^12
  quota : ∀ i < a.steps w, Kit.Quota ((a.atChosen f i).adjust f).kit a.scale N
  test : ∀ i, 0 < i → i ≤ a.steps w →
    (a.stoppedAt f cut i = true ↔ i = w)

theorem Passage.charged (h : Passage a f cut w N) : 1 ≤ unitWork a.scale N :=
  one_le_mul_of_one_le_of_one_le (one_le_pow₀ (Nat.one_le_cast.mpr h.positive))
    (Nat.one_le_cast.mpr h.ambient)

theorem passage_of (P : ℕ → Prop) (q : P 0) (y : 1 ≤ a.scale) (u : 1 ≤ N)
    (l : w ≤ cut) (z : w = 0 → cut = 0) (d : a.params.2.1 ≤ a.scale^12)
    (g : ∀ i < w, (a.atChosen f i).within = true → P i →
      P (i+1) ∧ Kit.Quota ((a.atChosen f i).adjust f).kit a.scale N)
    (h : ∀ i, 0 < i → i ≤ a.steps w → P i → i < w →
      arrival (a.atChosen f i).kit.sheet = false)
    (last : w = a.steps w → 0 < w → P w →
      arrival (a.atChosen f w).kit.sheet = false → w = cut) :
    P (a.steps w) ∧ Passage a f cut w N := by
  have haveP : ∀ i ≤ a.steps w, P i := by
    intro i k
    induction i with
    | zero => exact q
    | succ i ih =>
      obtain ⟨v,t⟩ := (running_chosen (f:=f)).mp (show i < a.steps w from k)
      exact (g i v t (ih (Nat.le_of_lt k))).1
  refine ⟨haveP _ le_rfl,y,u,l,z,d,?_,?_⟩
  · intro i k
    obtain ⟨v,t⟩ := (running_chosen (f:=f)).mp k
    exact (g i v t (haveP _ k.le)).2
  intro i p b
  have le : i ≤ w := b.trans (min_le_left w _)
  rw [stoppedAt,Bool.or_eq_true,decide_eq_true_eq]
  rcases le.eq_or_lt with rfl | r
  · exact iff_of_true (or_iff_not_imp_right.mpr (fun k =>
      last (by unfold steps at b ⊢; omega) p (haveP _ b) (Bool.eq_false_iff.mpr k))) rfl
  rw [h i p b (haveP i b) r]
  simp [r.ne,(r.trans_le l).ne]

end Turn
end Bound

end NR53.Branched.Rescan.Period
