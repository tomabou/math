import NR15.Flag.ClockStamp
import NR15.Flag.BayTime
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

def finalPin (N : ℕ) (p : Level.Sound n x) (t : Slot x → ℕ) (q : Slot x) :=
  Zone.mark N (address N p t q)+(width q-1)
def previous (N : ℕ) (p : Level.Sound n x) (t : Slot x → ℕ) (q : Slot x) :=
  if pos p q = 0 then 0 else finalPin N p t (cell p q (pos p q-1))

theorem line.previous (w : line p q r) :
    Ridge.previous N p t q = finalPin N p t r := by
  rw [Ridge.previous,w.next,ite_eq_right (by omega),Nat.add_sub_cancel,cell_here w.under]

theorem has_prior (e : previous N p t q ≠ 0) : 0 < pos p q := by
  by_contra! h
  exact e (by rw [previous,ite_eq_left (Nat.eq_zero_of_le_zero h)])

theorem final_small (q : Slot x) (N : ℕ) (p : Level.Sound n x) (t : Slot x → ℕ) :
    finalPin N p t q < Zone.start N (address N p t q) := by
  unfold Zone.start finalPin width
  split <;> omega

theorem final_positive (q : Slot x) (N : ℕ) (p : Level.Sound n x) (t : Slot x → ℕ) :
    0 < finalPin N p t q := by
  have h : Zone.span N ≤ address N p t q := Zone.lower _ _ _
  unfold Zone.span at h
  unfold finalPin Zone.mark
  omega

theorem pin_clear (q : Slot x) (N : ℕ) (p : Level.Sound n x) (t : Slot x → ℕ) :
    ¬Zone.Quiet N (finalPin N p t q) :=
  Zone.noise (t:=t q) (l:=rank p q) rfl
    (by unfold finalPin Zone.mark address;omega) (final_small q N p t)

theorem prior_clear (h : previous N p t q ≠ 0) : ¬Zone.Quiet N (previous N p t q) := by
  obtain ⟨r,w⟩ := line.exists_iff.mpr (has_prior h)
  rw [w.previous];exact pin_clear _ _ _ _

include o a in
theorem Clock.previous_low : previous N p t q < address N p t q := by
  by_cases h : previous N p t q = 0
  · have y : Zone.span N ≤ address N p t q := Zone.lower _ _ _
    unfold Zone.span at y;omega
  obtain ⟨r,w⟩ := line.exists_iff.mpr (has_prior h)
  rw [w.previous]
  refine (final_small _ _ _ _).trans_le (le_trans ?_ (o.before a (o.earlier w.1)))
  unfold Zone.start Zone.mark Zone.endAt Zone.span
  omega

open Ordered Crossing
theorem stage_retains {A B : Station.Node F n} {D : Station.Stroke F n}
    {s : Fin n → ℤ} {uid : Fin n → ℕ}
    (w : Station.Step s uid A D B)
    (old : support A.list false ⊆ keepers N p t q)
    (low : Zone.start N (address N p t q) ≤ A.base)
    (high : B.base ≤ Zone.endAt N (address N p t q)) :
    support B.list false ⊆ keepers N p t q := by
  intro i h
  rcases lt_or_ge i A.base with y|y
  · have a := (w.law false).pass
    exact old (a.before _ (a.retain _ h y))
  exact ⟨q,.self _ _,low.trans y,(w.output.low _ h).trans_le high⟩

end NR15.Flag.Aux.Ridge
