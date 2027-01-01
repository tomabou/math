import FastLDMI.Window.Admit

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open Star Scan Polar Bundle Arbor Motion
noncomputable section
variable {V K U : Type} [Fintype V] [DecidableEq V] [Field K]
  [Fintype U] [DecidableEq U] {h i j k : V} {B : Matrix V V K}
  {L M : Polar.Change V K} {P : Tier.Book V K} {Y : Tier.Bin V K} {θ : ℤ} {x y : Store V K} {d : Decision V K}
  {u : ℤ} {f g : V → K} {t : Finset V} {z : Trace (H V)}
variable {s : State (H V) K} {c : ℤ} {r : H V → ℕ} {m n : ℕ}
  {v : H V → Option (H V)} {a b : Option (H V)}

/-! # Creating the old-coordinate table for the next scan -/

structure Departure (x : Store V K) (t : Finset V) (s : State (H V) K)
    (P : Tier.Book V K) (Y : Tier.Bin V K) (L : Polar.Change V K) (d : Decision V K) (u c θ : ℤ) : Prop where
  motion : Tier.Move P Y x L d u θ
  valid : Plan x.m x.B t x.q c d
  stopped : Stopped x.m (tight x.q x.B) t
  scan : s.Closed valid.input.base.proper.model
  reads : d = plan x.m (tight x.q x.B) t s

def tie [DecidableEq K] (s : State (H V) K) (r : H V → ℕ) (m : ℕ)
    (v : H V → Option (H V)) : Trace (H V) :=
  ⟨fun i => schedule s r m (some i),fun i => v (s.tag i),s.tag⟩

namespace Departure
variable (w : Departure x t s P Y L d u c θ)
include w

theorem active (i : V) : 0 < s.stamp (inl i) ↔ d.down x.m i :=
  w.scan.certified.trans (by
    nth_rw 1 [w.reads]
    exact (w.valid.input.base.active_iff w.stopped w.scan _).symm)

theorem stationary (i : V) : s.stamp (inr i) = 0 := by
  nth_rw 1 [← w.valid.input.base.artificial_tag w.stopped w.scan i]
  exact w.scan.valid.passive _

theorem target (i : V) : s.tag (inl i) = mark t (d.group i) := by
  have p := w.valid.input.base.tag_mark w.stopped w.scan i
  rw [w.reads]
  exact p

theorem group {i j : V} : d.group i = d.group j ↔ s.tag (inl i) = s.tag (inl j) := by
  rw [w.reads]
  exact w.valid.input.base.group_iff w.stopped w.scan

theorem label (i : V) : d.row i = s.label (display x t) (inl i) := by rw [w.reads]; rfl

variable [DecidableEq K] (b₀ : ∀ i, r i < m)
include b₀

theorem keys (v : H V → Option (H V)) (i : H V) :
    (tie s r m v).on i ↔ 0 < s.stamp i := ((schedule_ok w.scan b₀).live (some i)).symm

theorem lowering (v : H V → Option (H V)) : Lowering x d (tie s r m v) :=
  ⟨fun i => (w.keys b₀ v _).trans (w.active i),
    fun i l => (w.stationary i).not_gt ((w.keys b₀ v _).mp l)⟩

end Departure

end
end FastLDMI.Gliding
