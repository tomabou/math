import NR53.CableSignal
import NR53.StreakApply
import NR53.CableRatio

/-! P.15.3. Duration before entry is the only correction to the initial price. The gap presented to the batched algorithm does not use the new pivot. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge.Spin
open Matrix Finset Module Skew Replace Replace.Adaptive Replace.Streak
open scoped Classical

section
variable {F I : Type} [Field F] [DecidableEq F] [DecidableEq I]
variable {σ : Session F I} {o b k r : ℕ} {i j a : I} {z : Mem F}

namespace Session
variable (σ : Session F I) (o b : ℕ)

def elapsed (k : ℕ) := ∑ r ∈ range k, σ.duration (o+r)

def delay (k : ℕ) (i : I) :=
  ∑ r ∈ range k, if σ.group (o+r) i then 0 else σ.duration (o+r)

def gap (i : I) := σ.charge o i + σ.delay o (b+1) i - σ.target o

def timeAt (k : ℕ) := 2 * σ.elapsed o k

def series (a : I) (k : ℕ) := σ.vector (o+k) a

end Session

structure Steady (σ : Session F I) (o b : ℕ) (a : I) : Prop where
  signals : ∀ k ≤ b, Signal σ (o+k) a
  sub : ∀ k < b, ∀ i, σ.group (o+k) i → σ.group (o+(k+1)) i

namespace Steady
variable (g : Steady σ o b a)
include g

theorem pin (w : k ≤ b) : σ.group (o+k) a :=
  (g.signals k w).inside _ (g.signals k w).live

theorem mono (v : k ≤ r) (w : r ≤ b) (p : σ.group (o+k) i) : σ.group (o+r) i := by
  induction r,v using Nat.le_induction with
  | base => exact p
  | succ r _ ih =>
    exact g.sub _ (by omega) _ (ih (by omega))

theorem settled (w : k ≤ b) (p : σ.group (o+k) i) :
    σ.delay o (b+1) i = σ.delay o k i := by
  symm
  apply sum_subset (range_mono (by omega : k ≤ b+1))
  intro r h d
  rw [mem_range] at h d
  exact ite_eq_left (g.mono (by omega : k ≤ r) (by omega : r ≤ b) p)

theorem firstPin : σ.gap o b a = 0 := by
  rw [Session.gap,g.settled (Nat.zero_le b) (g.pin (Nat.zero_le b))]
  have h := (g.signals 0 (Nat.zero_le _)).price
  rw [Nat.add_zero] at h
  simp [Session.delay,h]

theorem time : Clock (σ.timeAt o) b := by
  refine ⟨by simp [Session.timeAt,Session.elapsed],?_⟩
  intro k h
  have := (g.signals k h).pos
  simp only [Session.timeAt,Session.elapsed,sum_range_succ]
  omega

end Steady

end

/-! P.15.4. Evaluating a whole prefix of the inverse on a column is a single shear, even when the same address is used many times. -/
section
variable {F I : Type} [Field F] [DecidableEq F] [DecidableEq I] [Fintype I]
variable {σ : Session F I} {o b k r : ℕ} {i j a : I} {z : Mem F}
namespace Steady
variable (g : Steady σ o b a)

include g

theorem unitAt (w : k ≤ b) : σ.series o a k a = 1 :=
  (g.signals _ w).self_at

theorem pivotAt (w : k ≤ b+1) (z : Mem F) :
    σ.inverseAt (o+k) z (σ.axes a).val = σ.inverseAt o z (σ.axes a).val := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have m := g.signals k (by omega)
    rw [← Nat.add_assoc,m.revise]
    simp only [offset,m.self_at,ih (by omega)]
    simp [axis]

theorem afterAt (w : k ≤ b+1) (z : Mem F) (i : I) :
    σ.inverseAt (o+k) z (σ.axes i).val =
      σ.inverseAt o z (σ.axes i).val - σ.inverseAt o z (σ.axes a).val *
        offset a (Streak.merge a (σ.series o a) k) i := by
  induction k with
  | zero => simp [displacement]
  | succ k ih =>
    have m := g.signals k (by omega)
    rw [← Nat.add_assoc,m.revise,ih (by omega),g.pivotAt (by omega),displacement,
      displacement,sum_range_succ,Session.series]
    ring

theorem upper (i : I) : σ.uncut (o+b) i =
    σ.inverseAt o (data σ.arg (o+b)) (σ.axes i).val -
    σ.inverseAt o (data σ.arg (o+b)) (σ.axes a).val *
      offset a (Streak.merge a (σ.series o a) b) i :=
  g.afterAt (by omega) _ _

end Steady
end

/-! P.15.3. The charge at every point of a run, including axes which arrive strictly after the first step. -/
section
variable {F I : Type} [Field F] [DecidableEq F] [DecidableEq I]
variable {σ : Session F I} {o b k r : ℕ} {i j a : I} {z : Mem F}
namespace Steady
variable (g : Steady σ o b a)

include g

theorem pivotPrice (w : k ≤ b+1) : σ.charge (o+k) a = σ.target o + σ.elapsed o k := by
  induction k with
  | zero =>
    have h := (g.signals 0 (Nat.zero_le _)).price
    simpa [Session.elapsed] using h
  | succ k ih =>
    have h := g.signals k (by omega)
    rw [← Nat.add_assoc,σ.price_at h.valid h.selected,ite_eq_left (g.pin (by omega))]
    simp only [stretch,ite_true,ih (by omega),Session.elapsed,sum_range_succ,add_assoc]

theorem targetPrice (w : k ≤ b) : σ.target (o+k) = σ.target o + σ.elapsed o k :=
  (g.signals _ w).price.symm.trans (g.pivotPrice (by omega))

theorem otherPrice (e : i ≠ a) (w : k ≤ b+1) :
    σ.charge (o+k) i = σ.charge o i + σ.delay o k i - σ.elapsed o k := by
  induction k with
  | zero => simp [Session.delay,Session.elapsed]
  | succ k ih =>
    have h := g.signals k (by omega)
    rw [← Nat.add_assoc,σ.price_at h.valid h.selected]
    simp only [stretch,ite_eq_right (Ne.symm e),ih (by omega),Session.elapsed,Session.delay,
      sum_range_succ]
    split <;> omega

theorem key_gap (e : i ≠ a) (w : k ≤ b) (n : σ.uncut (o+k) i ≠ 0) :
    σ.charge (o+k) i - σ.target (o+k) = σ.gap o b i - σ.timeAt o k := by
  rw [g.otherPrice e (by omega),g.targetPrice w,Session.gap,Session.timeAt,
    g.settled w ((g.signals k w).inside _ n)]
  omega

end Steady
end

/-! P.15.4. A coefficient can be retained at most once. The untruncated top row agrees with the final slice up to the last half-open endpoint. -/
section
variable {F I : Type} [Field F] [DecidableEq F] [DecidableEq I] [Fintype I]
variable {σ : Session F I} {o b k r : ℕ} {i j a : I} {z : Mem F}

namespace Steady
variable (g : Steady σ o b a)

include g

theorem in_window (w : k ≤ b) (e : i ≠ a) (z : σ.series o a k i ≠ 0) :
    Slot (σ.timeAt o) (σ.gap o b i) k := by
  rw [Session.series,(g.signals k w).ratio_at] at z
  split at z
  next u =>
    have h := g.key_gap e w (by intro y; simp [y] at z)
    unfold Slot Session.timeAt
    unfold Session.timeAt at h
    unfold Session.elapsed at h ⊢
    rw [sum_range_succ]
    omega
  · exact (z rfl).elim

theorem last_slot (p : σ.gap o b i < σ.timeAt o (b+1)) :
    σ.series o a b i = σ.uncut (o+b) i / σ.uncut (o+b) a := by
  have f := g.signals b le_rfl
  rw [Session.series,f.ratio_at]
  by_cases n : σ.uncut (o+b) i = 0
  · simp [n]
  apply ite_eq_left
  refine ⟨sub_nonneg.mpr (f.lower _ n),?_⟩
  by_cases e : i = a
  · rw [e,f.price,sub_self]
    exact mul_pos (by decide) f.pos
  rw [g.key_gap e le_rfl n]
  unfold Session.timeAt Session.elapsed at p ⊢
  rw [sum_range_succ] at p
  omega

end Steady

/-! P.15.4 for a valid session. Its single upper input, before the run, recovers all recorded columns up to the half-open cut. -/
section

def Session.upperInput (σ : Session F I) (o b : ℕ) :=
  σ.inverseAt o (data σ.arg (o+b))

namespace Steady
variable (g : Steady σ o b a)
include g

theorem at_pin : σ.uncut (o+b) a = read σ.axes (σ.upperInput o b) a :=
  g.pivotAt (by omega) _

theorem recover : Streak.Seen (σ.timeAt o) b (σ.gap o b) a (σ.series o a)
    (read σ.axes (σ.upperInput o b)) := by
  have n := g.at_pin.symm.trans_ne (g.signals _ le_rfl).live
  refine ⟨g.time,g.firstPin,fun _ h => g.unitAt h,n,fun _ h _ e => g.in_window h e,?_⟩
  intro i p
  have u : σ.uncut (o+b) i = read σ.axes (σ.upperInput o b) i -
      read σ.axes (σ.upperInput o b) a * offset a (Streak.merge a (σ.series o a) b) i :=
    g.upper i
  rw [Streak.merge,sum_range_succ,← add_assoc,← Streak.merge]
  conv_rhs => rhs; rw [offset,g.last_slot p,u,g.at_pin]
  rw [sub_div,mul_div_cancel_left₀ _ n,offset]
  ring

theorem read_step (w : k ≤ b) (i : I) (e : i ≠ a) :
    σ.vector (o+k) a i =
    if σ.timeAt o k ≤ σ.gap o b i ∧ σ.gap o b i < σ.timeAt o (k+1)
    then σ.upperInput o b (σ.axes i).val / σ.upperInput o b (σ.axes a).val else 0 :=
  g.recover.part w e

end Steady

end

/-! Rescaling the supplied homogeneous kernel line does not change any cut coefficient. -/
section

structure Proportional (v w : I → F) : Prop where
  factor : ∃ c : F, c ≠ 0 ∧ ∀ i, v i = c * w i

namespace Proportional
variable {v w y : I → F}

theorem ne (h : Proportional v w) (i : I) : v i ≠ 0 ↔ w i ≠ 0 := by
  obtain ⟨c,n,e⟩ := h.factor
  simp [e,n]

theorem ratios (h : Proportional v w) (i a : I) : v i / v a = w i / w a := by
  obtain ⟨c,n,e⟩ := h.factor
  rw [e,e,mul_div_mul_left _ _ n]

theorem seen (h : Proportional v w) {t : ℕ → ℤ} {d : I → ℤ} {V : ℕ → I → F}
    (p : Streak.Seen t b d a V w) : Streak.Seen t b d a V v :=
  ⟨p.clock,p.base,p.unit,(h.ne _).mpr p.live,p.slot,
    fun i e => (h.ratios i a).trans (p.reads i e)⟩

end Proportional

end

end

end NR53.Wedge.Spin
