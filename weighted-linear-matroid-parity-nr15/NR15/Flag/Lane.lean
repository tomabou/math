import NR15.Flag.RosterPress
import NR15.Flag.CacheSchedule

/-! Events of the three types of matrix calls. A number within
one stage identifies the relative distance of the representative
from the closer end. The sparse source addresses are inverted at
constant cost, also for very short lists. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Lane
open NR53 NR15.Run Roster Finset
variable {F : Type} [Field F] [DecidableEq F]
    {m n i j k l t a b L : ℕ}


abbrev Meta (F : Type) := Board F × Mem F × ℤ × ℤ × ℤ

def which (n k : ℕ) := if 2*(k/2) = k then k/2 else n-(k/2+1)

theorem recover (d : j < n) : which n (Ratio.keyed n j) = j := by
  unfold which Ratio.keyed
  split_ifs <;> omega

def width (kind L : ℕ) := if kind = 0 then 6*L else 1

def pack (t w k : ℕ) := w*t+k

theorem unpack (u : k < m) : pack t m k / m = t ∧ pack t m k - m*t = k := by
  unfold pack
  rw [Nat.mul_add_div (by omega : 0 < m),Nat.div_eq_of_lt u]
  simp

theorem unique (u : i < m) (v : j < m)
    (q : pack a m i = pack b m j) : a = b ∧ i = j := by
  have g : a = b := (unpack (t:=a) u).1.symm.trans
    ((congrArg (· / m) q).trans (unpack v).1)
  subst a
  exact ⟨rfl,Nat.add_left_cancel q⟩

theorem bound (p : t < n) (u : k < m) : pack t m k < m*n :=
  (Nat.add_lt_add_left u (m*t)).trans_le ((Nat.mul_succ m t).symm.le.trans
    (Nat.mul_le_mul_left m p))

def count (z : Meta F) := z.1.2.1.1
def first (z : Meta F) (j : ℕ) := z.1.1.2.2 (z.1.2.1.2 j)
def grade (z : Meta F) (j : ℕ) := Roster.rate z.1 (first z j)
def priced (z : Meta F) (j : ℕ) :=
  Ratio.priced (count z) j z.2.2.1 z.2.2.2.1 (grade z j)
def rangeHit (z : Meta F) (i : ℕ) :=
  z.2.2.1 ≤ Roster.rate z.1 i ∧ Roster.rate z.1 i ≤ z.2.2.2.2

def orderHit (z : Meta F) (L i : ℕ) :=
  let j := slot z.1 i
  z.1.2.2.1 i = j+1 ∧ j < count z ∧ Ratio.ready (count z) j L ∧ ¬ priced z j

def priceHit (z : Meta F) (k i : ℕ) :=
  let j := which (count z) k
  j < count z ∧ Ratio.keyed (count z) j = k ∧ priced z j ∧ Roster.rate z.1 i = grade z j

instance (z : Meta F) (i : ℕ) : Decidable (rangeHit z i) := by unfold rangeHit; infer_instance
instance (z : Meta F) (j : ℕ) : Decidable (priced z j) := by unfold priced; infer_instance
instance (z : Meta F) (L i : ℕ) : Decidable (orderHit z L i) := by
  unfold orderHit; dsimp only; infer_instance
instance (z : Meta F) (k i : ℕ) : Decidable (priceHit z k i) := by
  unfold priceHit; dsimp only; infer_instance

def orderEvent (z : Meta F) (L t i : ℕ) : Assembly.Event F :=
  (decide (orderHit z L i),pack t (6*L) (Ratio.keyed (count z) (slot z.1 i)),weight z.1 i)
def pivotEvent (z : Meta F) (t i : ℕ) : Assembly.Event F :=
  (decide (rangeHit z i),t,-z.2.1 i)
def priceEvent (z : Meta F) (k t i : ℕ) : Assembly.Event F :=
  (decide (priceHit z k i),t,
    if z.1.2.2.1 i = which (count z) k + 1 then weight z.1 i else 0)

def event (z : Meta F) (kind L t i : ℕ) :=
  if kind = 0 then orderEvent z L t i
  else if kind = 1 then pivotEvent z t i else priceEvent z (kind-2) t i

def ask (z : Meta F) (kind k : ℕ) (d : Mem F) (v : F) :=
  if kind = 1 then v else d (wire z.1 (which (count z) (if kind = 0 then k else kind-2)))

end NR15.Flag.Lane
