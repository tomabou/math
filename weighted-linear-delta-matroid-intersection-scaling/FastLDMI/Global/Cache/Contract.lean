import FastLDMI.Global.Cache.Pivot

/-! # Determinism and reserve inequalities for all four auxiliary calls -/

open Matrix Finset LDMI LDMI.Check Sum
open scoped Matrix symmDiff
namespace FastLDMI.Global.Cache
open Polar Arbor Numeric Scaling
noncomputable section
set_option synthInstance.maxSize 1800

variable {T I K : Type} [Fintype T] [Fintype I] [DecidableEq T] [DecidableEq I]
    [Field K] [DecidableEq K] {V W : Type} [Fintype V] [DecidableEq V]
    {n m i N M R H u a β τ k c b γ δ j : ℕ}
    {F Q : Chart T I K} {X Y : Store (Axes T I) K}
    {L J : Square T I K} {G : Cargo T I K}
    {t : Finset T} {d : Finset I} {α : I → ℤ} {y : Numeric.Face T I K}
    {A : Mat (Axes T I) K} {data : Data T I}


namespace Rig
variable {r : Rig T I K n} {x : Dock T I K n}


open Finder

def side (r : Rig T I K n) (p : Plate.Process T I K) : Marked.Side T I K :=
  ⟨r.install,r.next,r.update,r.locate p,r.resident,r.balance⟩

structure Solvent (r : Rig T I K n) (fee : ℕ) : Prop where
  ok : r.Verified
  prep : r.initialCost ≤ fee*r.N
  read : r.readCost ≤ fee*r.M
  motion : r.movement ≤ fee*r.M
  pivot : ∀ {F Q : Chart T I K} {t d}, F.Step t d Q.mat →
    ∃ j, CorrectShift r.device (plant F) (plant Q) (FastLDMI.axes t d)
      (r.turn (FastLDMI.axes t d)) j ∧
    r.movement + j + r.tax * (t.card+2*d.card) ≤ fee*(r.M+t.card+d.card)

variable {fee : ℕ} {h : Marked.Handler T I K} {p : Plate.Process T I K}

theorem exchange (g : r.Solvent j)
    (loc : Summit.Local h r.M (largeLimit r.N))
    (v : Marked.Prepared r.M (largeLimit r.N) y.chart X L)
    (i : r.resident y.chart X G) (strict : ∀ e, y.chart.tight ∅ e → e = ∅)
    (s : y.chart.Step t d A) (a : y.chart.saturated t d) :
    let Q := (y.markedPivot A t d).chart
    let Y := (h.exchange X (Marked.table y.chart L) y.chart.mat y.chart.live
      (plant y.chart).pay A t d (plant Q).pay).val.1
    let u := r.next Y t d G
    Marked.Prepared r.M (largeLimit r.N) Q Y J →
      r.resident Q Y u.val ∧ u.time + (r.potential Y + r.balance u.val) ≤
        r.potential X + r.balance G + j*(r.M+t.card+d.card) := by
  intro Q Y u w
  have l := loc v strict s a
  have lock : ∀ e, Q.tight ∅ e → e = ∅ :=
    fun _ => s.no_neutral v.nonneg a (show 0 < 4 by decide)
  obtain ⟨k,x,z⟩ := g.pivot (Q:=Q) s
  have b := next_ok g.ok v w strict lock i s.chosen l x
  exact ⟨b.1,b.2.trans (Nat.add_le_add_left z _)⟩

theorem valid (g : r.Solvent j) (loc : Summit.Local h data.M (largeLimit r.N))
    (m : r.M = data.M) (w : Plate.Verified p data r.N r.γ k) (z : j+k ≤ fee) :
    Marked.Side.Valid (r.side p) h data r.N (largeLimit r.N) r.levy fee := by
  have h₀ : j ≤ fee := (Nat.le_add_right ..).trans z
  have t : r.movement ≤ fee*data.M := by
    rw [← m]; exact g.motion.trans (Nat.mul_le_mul_right _ h₀)
  refine ⟨r.deterministic (p:=p) w.deterministic,r.balance_none,?_,?_,?_,?_,?_⟩
  · intro l Y
    apply (r.idle l Y).mono
    exact le_trans (by unfold movement;omega) t
  · intro F X L v strict
    rw [← m] at v
    have y := install_ok g.ok v strict
    exact ⟨y.1,y.2.trans (g.prep.trans (Nat.mul_le_mul_right _ h₀))⟩
  · intro F X L C v i strict q size
    exact one w m (by rw [← m]; exact g.read) z v i strict q size
  · intro y X L t d A C J v i strict s a Q Y u ready
    rw [← m] at loc v ready
    have b := exchange (J:=J) g loc v i strict s a ready
    rw [← m]
    exact ⟨b.1,b.2.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ h₀) _)⟩
  · intro F Q X Y L J C a strict strict' b loss
    rw [← m] at b t ⊢
    have p := update_ok g.ok a strict strict' b loss
    exact ⟨p.1,p.2.trans (Nat.add_le_add_left t _)⟩

end Rig

end
end FastLDMI.Global.Cache
