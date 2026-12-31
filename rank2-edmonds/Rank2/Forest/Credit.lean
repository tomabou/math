import Rank2.Forest.SettlePost

/-! Amortization across a restart. A newly exhausted interval must
pay for both materialization and dense admission of its successor.
A live interval therefore carries twice its expenditure in credit. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Epoch.Loop
open Internal Space Meso Meso.Delay Code Run Circuit
open scoped Classical

variable {m n p c u h d w b i : ℕ} {K : Type} [Field K] [DecidableEq K]
    {L : Matrix (Fin n) (Line m) K} {C : Mid m K} {R : EntryTable m p K}
    {v : Probe p K} {g : Gauge K} {z : Fin d → K} {x : Fin m → K}
    {f : Rates} {j : Design m n p} {s : Lane m p} {l : Spool s n K}
    {t : Scene m p} {T : Assets f d m p}
    {e : Departure s} {o : Visit s.Y} {y : Fin m → K}
    {Y Z : Memory m p} {r : Option (Memory m p)}


def unit (b : ℕ) (j : Design m n p) := b*j.rate

def static (b : ℕ) (j : Design m n p) := b*(Tariffs.start m+j.block*j.rate)

def win (b : ℕ) (j : Design m n p) := b*(Tariffs.start m+width m*j.rate)

def credit (b : ℕ) (j : Design m n p) : Scene m p → ℕ
  | .reset _ => j.block*unit b j
  | .run s => 2*s.spent*unit b j

def quota (b : ℕ) (j : Design m n p) (Y : Memory m p) : Option (Memory m p) → ℕ
  | none => win b j + 400001*Y.potential*unit b j
  | some Z => static b j + 400001*drop Y Z*unit b j

structure Costs (b : ℕ) (j : Design m n p) (T : Assets f d m p) : Prop where
  openW : Start.work m n p ≤ j.block*unit b j
  first : ∀ {s : Lane m p}, s.Fits j.block → Outcome.first f j s ≤ win b j
  final : ∀ {K : Type} [Field K] {s : Lane m p} {C : Mid m K} {R : EntryTable m p K}
      {v a : Probe p K} {o : Visit s.Y}, s.Fits j.block →
      o.Valid j.single j.limit C R v a → ¬o.Advance j.single j.gap →
      Outcome.ordered f j o + f.fullW j 0 ≤ static b j
  positive : ∀ {K : Type} [Field K] {s : Lane m p} {C : Mid m K} {R : EntryTable m p K}
      {v a : Probe p K} {o : Visit s.Y} {g : Gauge K} {c : ℕ} {x y : Fin m → K}
      {e : Departure s}, s.Fits j.block → Outcome.Positive j g c x C R v a o e y →
      Outcome.continued f j o e ≤ win b j
  step : ∀ {K : Type} [Field K] {s : Lane m p} {C : Mid m K} {R : EntryTable m p K}
      {v a : Probe p K} {o : Visit s.Y} {g : Gauge K} {c : ℕ} {x y : Fin m → K}
      {e : Departure s} {t : Scene m p}, s.Fits j.block →
      Outcome.Positive j g c x C R v a o e y → Scene.Paid j e t →
      Outcome.continued f j o e + Dues.whole T j e t ≤
        drop s.Y t.Y*unit b j + t.atReset (j.block*unit b j)

theorem credit_next (hp : Scene.Paid j e t) (b : ℕ) :
    drop s.Y t.Y*unit b j + t.atReset (j.block*unit b j) + credit b j t ≤
      credit b j (.run s) + 400001*drop s.Y t.Y*unit b j := by
  have hs := hp.budget
  cases t <;> simp only [Scene.load,Scene.atReset,credit,add_zero] at *
  all_goals
    simp only [← Nat.add_mul]
    exact Nat.mul_le_mul_right _ (by omega)

theorem quota_next (h₁ : Z.potential ≤ Y.potential)
    (h₂ : ∀ W, r = some W → W.potential ≤ Z.potential) (b : ℕ) (j : Design m n p) :
    400001*drop Y Z*unit b j + quota b j Z r ≤ quota b j Y r := by
  cases r with
  | none =>
    rw [quota,quota,← Nat.add_left_comm,← Nat.add_mul,← Nat.mul_add]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
      (by unfold drop;omega))) _
  | some W =>
    have ht := h₂ W rfl
    rw [quota,quota,← Nat.add_left_comm,← Nat.add_mul,← Nat.mul_add]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
      (by unfold drop;omega))) _

theorem quota_same (b : ℕ) (j : Design m n p) (h : Z.potential = Y.potential)
    (r : Option (Memory m p)) : quota b j Z r = quota b j Y r := by
  cases r <;> simp [quota,drop,h]

theorem credit_step (hp : Scene.Paid j e t)
    (hw : w ≤ drop s.Y t.Y*unit b j + t.atReset (j.block*unit b j))
    (hi : i ≤ credit b j t + quota b j t.Y r)
    (ht : ∀ W, r = some W → W.potential ≤ t.Y.potential) :
    w+i ≤ credit b j (.run s) + quota b j s.Y r := by
  have hc := credit_next hp b
  have hq := quota_next hp.decreases ht b j
  omega

omit [DecidableEq K] in
theorem descends (hp : Scene.Paid j e t)
    (ho : Outcome.Positive j g c x C R v l.u o e y) :
    t.Y.potential < s.Y.potential := by
  have hd := ho.departure.gap j ho.advance
  have hg := j.terms.pos
  have hs := hp.progress
  unfold drop at hs
  omega

end Rank2.Forest.Epoch.Loop

