import WLMI.ThreadBits.SurveyEasy
import WLMI.ThreadBits.FitLaws

/-! # No nonlinear operations in the tournament queue implementation -/
noncomputable section
namespace WLMI.ThreadBits.Scanning.Fitting
open WLMI.Twin (tree)
variable {m q J t a t' a' : ℕ} {K X : Type} [Field K] [DecidableEq K]

structure SafeLine (A : Fast.TreeCost K X m t a) : Prop where
  make : clean (tree A.make.program)
  change : clean (tree A.change.program)
  best : clean (tree A.best.program)

theorem SafeLine.limit {A : Fast.TreeCost K X m t a} (h : SafeLine A)
    {ht : t ≤ t'} {ha : a ≤ a'} : SafeLine (A.limit ht ha) :=
  ⟨h.make,h.change,h.best⟩

theorem SafeLine.node {A : Fast.TreeCost K X m t a} {B : Fast.TreeCost K X q t' a'}
    (h : SafeLine A) (g : SafeLine B) :
    clean (tree (Fast.nodeCode A B).program) := by
  apply clean.pair
  · apply clean.seq
    · apply clean.pair
      · apply clean.seq _ h.best
        rfl
      · apply clean.seq _ g.best
        rfl
    · rfl
  · rfl

theorem SafeLine.combine {A : Fast.TreeCost K X m t a} {B : Fast.TreeCost K X q t' a'}
    (h : SafeLine A) (g : SafeLine B) : SafeLine (Fast.combine A B) := by
  constructor
  · apply clean.seq _ (h.node g)
    apply clean.pair
    · apply clean.seq _ h.make
      rfl
    · apply clean.seq _ g.make
      rfl
  · apply clean.sum
    · rfl
    · apply clean.seq _ (h.node g)
      apply clean.pair
      · apply clean.seq _ h.change
        rfl
      · rfl
    · apply clean.seq _ (h.node g)
      apply clean.pair
      · rfl
      · apply clean.seq _ g.change
        rfl
  · rfl

private theorem line_eq (k : ℕ) (hp : 0 < m) (hm : m ≤ 2^(k+1)) :
    Fast.selector (K:=K) (X:=X) (k+1) hp hm =
      if h : m = 1 then by
        subst m
        exact Fast.singleton.limit (by simp; omega) (by omega)
      else by
        rw [pow_succ] at hm
        let l := m/2
        let r := m-l
        have el : 0 < l := by unfold l; omega
        have er : 0 < r := by unfold r l; omega
        have hl : l ≤ 2^k := by unfold l; omega
        have hr : r ≤ 2^k := by unfold r l; omega
        have he : m = l+r := by unfold r l; omega
        let p := Fast.combine (Fast.selector (K:=K) (X:=X) k el hl)
          (Fast.selector (K:=K) (X:=X) k er hr)
        rw [he]
        apply p.limit
        · ring_nf; omega
        · omega
    := by rfl

private theorem line_cast {k : ℕ} (hm : m = q)
    (A : Fast.TreeCost K X q (200*(k+1)*q) (200*(k+1)))
    (e : Fast.TreeCost K X m (200*(k+1)*m) (200*(k+1)) =
        Fast.TreeCost K X q (200*(k+1)*q) (200*(k+1)))
    (h : SafeLine A) : SafeLine (Eq.mpr e A) := by
  subst m
  exact h

theorem selector (k : ℕ) (hp : 0 < m) (hm : m ≤ 2^k) :
    SafeLine (Fast.selector (K:=K) (X:=X) k hp hm) := by
  induction k generalizing m with
  | zero =>
    have h : m = 1 := by rw [pow_zero] at hm; omega
    subst m
    constructor <;> rfl
  | succ k ih =>
    rw [line_eq]
    by_cases h : m = 1
    · subst m
      rw [dite_eq_left rfl]
      constructor <;> rfl
    · rw [dite_eq_right h]
      apply line_cast (k:=k+1) (q:=m/2+(m-m/2)) (by omega)
      apply SafeLine.limit
      exact (ih _ _).combine (ih _ _)

end WLMI.ThreadBits.Scanning.Fitting
