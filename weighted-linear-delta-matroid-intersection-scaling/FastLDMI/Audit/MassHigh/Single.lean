import FastLDMI.Audit.MassHigh.Signature
import FastLDMI.Audit.History.Marked
import FastLDMI.Global.Marked.High

/-! # One watch or pivot increases the sum by at most a quadratic term

The branch price for each calculation is the profile of the returned
physical store, before or after the cache installation. -/

open Matrix Finset LDMI LDMI.Check Sum
namespace FastLDMI.Audit.Mass
open Global Global.Marked Numeric Numeric.Dynamic Polar Arbor Scaling
noncomputable section
set_option maxHeartbeats 110000
set_option synthInstance.maxSize 2400
set_option maxRecDepth 3000
variable {T I K W : Type} [Fintype T] [Fintype I] [DecidableEq T] [DecidableEq I]
    [Field K] [DecidableEq K] {A : Mat (Axes T I) K} {α : I → ℤ}
    {B : Numeric.Tree T W} {y : Numeric.Face T I K}
    {X : Store (Axes T I) K} {L G : Square T I K}
    {D : Distance.MatrixD (Axes T I) W}
    {N R τ τ₁ fee n : ℕ} {data : Data T I} {q : Cap}
    {t : Finset T} {d : Finset I} {c : Controller T I K} {C : Cargo T I K}


theorem limited (h : Budget c data N R τ τ₁ fee) {k : ℕ} (hk : k ≤ Fintype.card I)
    {p r : Axes T I → ℤ} (e : History.jump p r ≤ 8*k) :
    mass r ≤ mass p + 16*(N:ℤ)^2 := by
  have w := h.width
  have a := h.count
  rw [Axis.length_eq] at w a
  apply (growth e).trans
  apply add_le_add_right
  push_cast
  calc
    _ ≤ 2 * (N:ℤ) * (8 * N) := by gcongr;exact hk.trans a
    _ = _ := by ring

theorem watch_small (h : Budget c data N R τ τ₁ fee) (v : Numeric.Valid A α B y)
    (g : Base B D y X) (m : FullTable y X G) (b : Bounded data.M R X)
    (f : 128*data.M < y.chart.live.card) (a : ∀ i, (y.marks i).seen = none)
    {p j} (z : watchOp c α (packet y X G C) p j) :
    mass p.1.snap.tree.q ≤ mass X.q + 16*(N:ℤ)^2 := by
  obtain ⟨U,k,e⟩ := m
  change G = table y.chart U at e
  subst G
  have o := Ready.intro v g b k
  obtain ⟨l,_,r⟩ := h.changes
  have i := History.watch r o.prepared f a
  have u := execute_val c.axes c.pairs c.positive.watch v (watch_val c.pairs a)
    X (table y.chart U)
  have q := watch_run c α (x:=ship y X U C) u
  rw [(watchDet c α z q).1]
  exact limited h le_rfl i

theorem exchange_small (h : Budget c data N R τ τ₁ fee)
    (r : Ready data.M R A α B D y X L) (seen : Chart.Seen y.marks y.origin)
    (strict : ∀ e, y.chart.tight ∅ e → e = ∅)
    (tight : y.chart.tight t d) (sat : y.chart.saturated t d) (pos : 0 < t.card) :
    let a := Marked.exchange c α (ship y X L C) t d
    mass a.val.1.snap.tree.q ≤ mass X.q + 16*(N:ℤ)^2 := by
  obtain ⟨_,_,o⟩ := h.pivot
  obtain ⟨step,_⟩ := o r.prepared.alt tight
  obtain ⟨_,_,g⟩ := h.changes
  have j := History.exchange g r.prepared seen strict step sat pos
  let Y := (Marked.pivot c.axes c.kernel y.chart.mat t d).val
  have u := execute_val c.axes c.pairs (move c.positive Y t d) r.valid
    (change_val c.terminals c.pairs Y t d y) X (table y.chart L)
  have eq := exchange_run (c:=c) (α:=α) (x:=ship y X L C) (t:=t) (d:=d) u
  dsimp only
  rw [eq.1]
  exact limited h (card_le_univ d) j

end
end FastLDMI.Audit.Mass
