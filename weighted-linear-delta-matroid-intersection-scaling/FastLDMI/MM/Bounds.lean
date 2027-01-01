import FastLDMI.MM.Counts
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
The largest rectangular area bounds the nonrecursive work at each level.
The loop-bound computation is included in the recurrence, even in the
boundary case of a single child.
-/

namespace FastLDMI.MM

/-- The three flattening inequalities for positive block dimensions. -/
structure Areas (a b c r : ℕ) : Prop where
  row : 0 < a
  col : 0 < b
  inner : 0 < c
  output : a*b ≤ r
  lhs : a*c ≤ r
  rhs : c*b ≤ r

variable {a b c r : ℕ}

theorem Areas.rank (g : Areas a b c r) : 0 < r :=
  (Nat.mul_pos g.row g.col).trans_le g.output

private theorem area_pow {p q : ℕ} (h : p*q ≤ r) (j : ℕ) : p^j * q^j ≤ r^j :=
  (Nat.mul_pow p q j).symm.le.trans (Nat.pow_le_pow_left h j)

namespace Counts

/-- A doubly nested tabulation. The first two terms include all row and
table setup, including the final unsuccessful loop guards. -/
private theorem table_scale {p q T : ℕ} (hp : 0 < p) (hq : 0 < q) (hpq : p*q ≤ T)
    (l d t : ℕ) :
    l + loopCost p (d + loopCost q t) ≤
      (l + loopCost 1 (d + loopCost 1 t)) * T := by
  have ht : 0 < T := (Nat.mul_pos hp hq).trans_le hpq
  have hpt : p ≤ T := (Nat.le_mul_of_pos_right _ hq).trans hpq
  unfold loopCost
  calc
    _ = (l+3) + (d+6)*p + (t+3)*(p*q) := by ring
    _ ≤ (l+3)*T + (d+6)*T + (t+3)*T :=
      Nat.add_le_add (Nat.add_le_add (Nat.le_mul_of_pos_right _ ht)
        (Nat.mul_le_mul_left _ hpt)) (Nat.mul_le_mul_left _ hpq)
    _ = _ := by ring

theorem prepare_le (g : Areas a b c r) (h : ℕ) :
    prepare a b c h ≤ prepare a b c 0 * r^h := by
  have lh : linear (a^h) (c^h) a c 93 ≤ linear 1 1 a c 93 * r^h :=
    table_scale (Nat.pow_pos g.row) (Nat.pow_pos g.inner) (area_pow g.lhs h) _ _ _
  have rh : linear (c^h) (b^h) c b 95 ≤ linear 1 1 c b 95 * r^h :=
    table_scale (Nat.pow_pos g.inner) (Nat.pow_pos g.col) (area_pow g.rhs h) _ _ _
  have hh := Nat.le_mul_of_pos_right 18 (Nat.pow_pos (n := h) g.rank)
  simp only [prepare, Nat.pow_zero]
  linarith only [lh, rh, hh]

def collectUnit (r : ℕ) := 7 + loopCost 1 (9 + loopCost 1 (1 + loopCost r 76))

theorem collect_le (g : Areas a b c r) (h : ℕ) :
    collect a b r h ≤ collectUnit r * r^(h+1) :=
  table_scale (Nat.pow_pos g.row) (Nat.pow_pos g.col) (area_pow g.output (h+1)) _ _ _

def budget (a b c r h : ℕ) := kernel a b c r h + 27*h

def overhead (a b c r : ℕ) :=
  21 + 4*r + r*prepare a b c 0 + collectUnit r * r + 27

/-- A recurrence including all additions, memory traffic and indexing. -/
theorem recurrence (g : Areas a b c r) (h : ℕ) :
    budget a b c r (h+1) ≤ r * budget a b c r h + overhead a b c r * r^h := by
  have hi := Nat.le_mul_of_pos_right (21 + 4*r + 27) (Nat.pow_pos (n := h) g.rank)
  have ht := Nat.le_mul_of_pos_left (27*h) g.rank
  have hp := Nat.mul_le_mul_left r (prepare_le g h)
  have hc := collect_le g h
  rw [Nat.pow_succ] at hc
  rw [budget, kernel, next, budget, overhead]
  unfold loopCost
  linarith only [hi,ht,hp,hc]

private theorem pad_le {k p q t : ℕ} (ht : 0 < t) (hk : k ≤ t) (hp : p ≤ t)
    (hpq : p*q ≤ t) : pad k p q ≤ 91*t := by
  unfold pad loopCost
  linarith only [ht,hk,hp,hpq]

private theorem crop_le {m n q t : ℕ} (ht : 0 < t) (hq : q ≤ t) (hm : m ≤ t)
    (hmn : m*n ≤ t) : crop q m n ≤ 81*t := by
  unfold crop loopCost
  linarith only [ht,hq,hm,hmn]

/-- Bound the cost of all pads, the final crop, all fixed tables and the
actual stack traversal, also for zero input row, column or inner counts. -/
theorem full_le (g : Areas a b c r) {m n k h : ℕ} (w : Tables ℤ a b c r)
    (hm : m ≤ a^h) (hn : n ≤ b^h) (hk : k ≤ c^h) :
    2 + 27*h + 1 + 2 + full w m n k h ≤
      budget a b c r h + (startup w + 277) * r^h := by
  have ht : 0 < r^h := Nat.pow_pos g.rank
  have ha : a^h ≤ r^h := Nat.pow_le_pow_left
    ((Nat.le_mul_of_pos_right a g.col).trans g.output) h
  have hb : b^h ≤ r^h := Nat.pow_le_pow_left
    ((Nat.le_mul_of_pos_left b g.row).trans g.output) h
  have hc : c^h ≤ r^h := Nat.pow_le_pow_left
    ((Nat.le_mul_of_pos_left c g.row).trans g.lhs) h
  have pl := pad_le ht (hk.trans hc) ha (area_pow g.lhs h)
  have pr := pad_le ht (hn.trans hb) hc (area_pow g.rhs h)
  have cp := crop_le ht hb (hm.trans ha) ((Nat.mul_le_mul hm hn).trans (area_pow g.output h))
  have init := Nat.le_mul_of_pos_right (startup w + 14) ht
  unfold full budget
  linarith only [pl,pr,cp,init]

end Counts

theorem Seed.cost_le (s : Seed) (g : Areas s.a s.b s.c s.rank) {F : Type}
    [Zero F] [One F] [Add F] [Sub F] [Mul F] {m n k : ℕ} (N : ℕ)
    (X : Mat F m k) (Y : Mat F k n) :
    let h := (Dimensions.build s.a s.b s.c s.base s.base_ge N).value.height
    m ≤ s.a^h → n ≤ s.b^h → k ≤ s.c^h →
      (s.run N X Y).cost ≤ Counts.budget s.a s.b s.c s.rank h +
        (Counts.startup s.tables + 277) * s.rank^h := by
  intro h hm hn hk
  rw [cost_eq]
  exact Counts.full_le g s.tables hm hn hk

end FastLDMI.MM
