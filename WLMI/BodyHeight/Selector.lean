import WLMI.BodyHeight.Simple
import WLMI.BodyHeight.Sampling

/-! # Additive certificates for the actual tournament controllers -/
noncomputable section
namespace WLMI.BodyHeight
open History Twin WeightBits
variable {w : Fin n → ℚ} {u d m q J t a t' a' : ℕ} {K X : Type} [Field K] [DecidableEq K]

structure SafeLine (w : Fin n → ℚ) (u d : ℕ) (A : Fast.TreeCost K X m t a) : Prop where
  make : Tame w u d (tree A.make.program)
  change : Tame w u d (tree A.change.program)
  best : Tame w u d (tree A.best.program)

theorem SafeLine.limit {A : Fast.TreeCost K X m t a} (h : SafeLine w u d A)
    {ht : t ≤ t'} {ha : a ≤ a'} : SafeLine w u d (A.limit ht ha) :=
  ⟨h.make,h.change,h.best⟩

theorem SafeLine.node {A : Fast.TreeCost K X m t a} {B : Fast.TreeCost K X q t' a'}
    (h : SafeLine w u d A) (g : SafeLine w u d B) :
    Tame w u d (tree (Fast.nodeCode A B).program) := by
  apply Tame.pair
  · apply Tame.seq
    · apply Tame.pair
      · apply Tame.seq _ h.best
        exact plain_tame rfl
      · apply Tame.seq _ g.best
        exact plain_tame rfl
    · exact plain_tame rfl
  · exact plain_tame rfl

theorem SafeLine.combine {A : Fast.TreeCost K X m t a} {B : Fast.TreeCost K X q t' a'}
    (h : SafeLine w u d A) (g : SafeLine w u d B) : SafeLine w u d (Fast.combine A B) := by
  constructor
  · apply Tame.seq _ (h.node g)
    apply Tame.pair
    · apply Tame.seq _ h.make
      exact plain_tame rfl
    · apply Tame.seq _ g.make
      exact plain_tame rfl
  · apply Tame.sum
    · exact plain_tame rfl
    · apply Tame.seq _ (h.node g)
      apply Tame.pair
      · apply Tame.seq _ h.change
        exact plain_tame rfl
      · exact plain_tame rfl
    · apply Tame.seq _ (h.node g)
      apply Tame.pair
      · exact plain_tame rfl
      · apply Tame.seq _ g.change
        exact plain_tame rfl
  · exact plain_tame rfl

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
    (h : SafeLine w u d A) : SafeLine w u d (Eq.mpr e A) := by
  subst m
  exact h

theorem selector (k : ℕ) (hp : 0 < m) (hm : m ≤ 2^k) :
    SafeLine w u d (Fast.selector (K:=K) (X:=X) k hp hm) := by
  induction k generalizing m with
  | zero =>
    have h : m = 1 := by rw [pow_zero] at hm; omega
    subst m
    constructor <;> exact plain_tame rfl
  | succ k ih =>
    rw [line_eq]
    by_cases h : m = 1
    · subst m
      rw [dite_eq_left rfl]
      constructor <;> exact plain_tame rfl
    · rw [dite_eq_right h]
      apply line_cast (k:=k+1) (q:=m/2+(m-m/2)) (by omega)
      apply SafeLine.limit
      exact (ih _ _).combine (ih _ _)

end WLMI.BodyHeight
