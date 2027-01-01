import WLMI.BodyHeight.Simple
import WLMI.BodyHeight.Sampling

/-! # Additive certificates for the actual persistent buffer and mask updates -/
noncomputable section
namespace WLMI.BodyHeight
open History Twin WeightBits
variable {w : Fin n → ℚ} {u d m q J t a t' a' : ℕ} {K X : Type} [Field K] [DecidableEq K]

structure SafeStore (w : Fin n → ℚ) (u d : ℕ) (A : Buffer.Store K X m t a) : Prop where
  make : Tame w u d (tree A.make.program)
  change : Tame w u d (tree A.change.program)
  peek : Tame w u d (tree A.peek.program)

theorem SafeStore.limit {A : Buffer.Store K X m t a} (h : SafeStore w u d A)
    {ht : t ≤ t'} {ha : a ≤ a'} : SafeStore w u d (A.limit ht ha) :=
  ⟨h.make,h.change,h.peek⟩

theorem SafeStore.unload {A : Buffer.Store K X m t a} (h : SafeStore w u d A) :
    Tame w u d (tree A.unload.program) := h.peek.table

theorem SafeStore.combine {A : Buffer.Store K X m t a} {B : Buffer.Store K X q t' a'}
    (h : SafeStore w u d A) (g : SafeStore w u d B) : SafeStore w u d (Buffer.combine A B) := by
  constructor
  · apply Tame.pair
    · apply Tame.seq _ h.make
      exact plain_tame rfl
    · apply Tame.seq _ g.make
      exact plain_tame rfl
  · apply Tame.sum
    · exact plain_tame rfl
    · apply Tame.pair
      · apply Tame.seq _ h.change
        exact plain_tame rfl
      · exact plain_tame rfl
    · apply Tame.pair
      · exact plain_tame rfl
      · apply Tame.seq _ g.change
        exact plain_tame rfl
  · apply Tame.sum
    · exact plain_tame rfl
    · apply Tame.seq _ h.peek
      exact plain_tame rfl
    · apply Tame.seq _ g.peek
      exact plain_tame rfl

private theorem store_eq (k : ℕ) (hp : 0 < m) (hm : m ≤ 2^(k+1)) :
    Buffer.balanced (K:=K) (X:=X) (k+1) hp hm =
      if h : m = 1 then by
        subst m
        exact Buffer.leaf.limit (by simp; omega) (by omega)
      else by
        rw [pow_succ] at hm
        let l := m/2
        let r := m-l
        have el : 0 < l := by unfold l; omega
        have er : 0 < r := by unfold r l; omega
        have hl : l ≤ 2^k := by unfold l; omega
        have hr : r ≤ 2^k := by unfold r l; omega
        have he : m = l+r := by unfold r l; omega
        let p := Buffer.combine (Buffer.balanced (K:=K) (X:=X) k el hl)
          (Buffer.balanced (K:=K) (X:=X) k er hr)
        rw [he]
        apply p.limit
        · ring_nf; omega
        · omega
    := by rfl

private theorem store_cast {k : ℕ} (hm : m = q)
    (A : Buffer.Store K X q (100*(k+1)*q) (100*(k+1)))
    (e : Buffer.Store K X m (100*(k+1)*m) (100*(k+1)) =
        Buffer.Store K X q (100*(k+1)*q) (100*(k+1)))
    (h : SafeStore w u d A) : SafeStore w u d (Eq.mpr e A) := by
  subst m
  exact h

theorem balanced (k : ℕ) (hp : 0 < m) (hm : m ≤ 2^k) :
    SafeStore w u d (Buffer.balanced (K:=K) (X:=X) k hp hm) := by
  induction k generalizing m with
  | zero =>
    have h : m = 1 := by rw [pow_zero] at hm; omega
    subst m
    constructor <;> exact plain_tame rfl
  | succ k ih =>
    rw [store_eq]
    by_cases h : m = 1
    · subst m
      rw [dite_eq_left rfl]
      constructor <;> exact plain_tame rfl
    · rw [dite_eq_right h]
      apply store_cast (k:=k+1) (q:=m/2+(m-m/2)) (by omega)
      apply SafeStore.limit
      exact (ih _ _).combine (ih _ _)

theorem flags {B : Ball.Flags K q J} (h : SafeStore w u d B) : FlagsSafe w u d B := by
  have blink : Tame w u d (tree (Ball.blinkCode B).program) := by
    apply Tame.option
    · exact plain_tame rfl
    · exact plain_tame rfl
    · apply Tame.seq
      · apply Tame.pair
        · apply Tame.seq _ h.change
          exact plain_tame rfl
        · exact plain_tame rfl
      · exact plain_tame rfl
  intro k
  have mark : Tame w u d (tree (Ball.markCode B k).program) := by
    apply Tame.option
    · apply Tame.repeatUntil
      · exact plain_tame rfl
      · apply Tame.seq _ blink
        exact plain_tame rfl
    · exact plain_tame rfl
    · exact plain_tame rfl
  apply Tame.seq _ h.unload
  apply Tame.seq _ mark
  apply Tame.pair
  · apply Tame.seq _ mark
    apply Tame.pair
    · apply Tame.seq _ h.make
      exact plain_tame rfl
    · exact plain_tame rfl
  · exact plain_tame rfl

end WLMI.BodyHeight
