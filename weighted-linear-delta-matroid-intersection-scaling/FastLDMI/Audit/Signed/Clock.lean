import FastLDMI.Audit.Signed.Tax
import FastLDMI.Blocking.ProperRun
import FastLDMI.Blocking.RootTable

/-!
# Doublings at the blocking calls

The local construction receives `2*time`, the root receives `2*d`,
and the graded loop receives `2*h`. For each such use of multiplication
on signed data the second operand is a clock and the factor is fixed.
The conversion used for the recursion limit is in range.
-/

open LDMI Finset
namespace FastLDMI.Audit.Signed
open HI HI.Frozen Blocking Blocking.Regions Blocking.Layers

variable {T I R K : Type} [DecidableEq T] [DecidableEq I] [DecidableEq R]
    [Fintype T] [Fintype I] [Fintype R] [Field K]
    {F : Frozen T I R K} {d : ℕ} {M : Mat (Axes T I) K}
    {P : Finset (Finset (V T I R))} {H : Finset (V T I R)}
    {h : ℤ}

theorem bottom (f : Focus M F d P H) (p : Bottom F d H h) :
    0 ≤ h ∧ h ≤ F.atCut d H := by
  rcases p with ⟨_,rfl⟩|⟨⟨e,m,rfl⟩,a,w,rfl⟩
  · exact ⟨le_rfl,(f.node.time_bounds f.valid).1⟩
  obtain ⟨b,t⟩ := f.valid.on_shell m w
  exact ⟨b,t.le⟩

theorem local_clock (f : Focus M F d P H) :
    (F.atCut d H).toNat ≤ d ∧ ((F.atCut d H).toNat : ℤ) = F.atCut d H ∧
    2*F.atCut d H = F.atCut d H + F.atCut d H ∧
    0 ≤ 2*F.atCut d H ∧ 2*F.atCut d H ≤ 2*(d:ℤ) := by
  have := f.node.time_bounds f.valid
  omega

theorem root_clock (d : ℕ) : 2*(d:ℤ) = (d:ℤ) + d := two_mul _

theorem layer_clock {n t : ℕ} {G : Records (Fin n) K} {o : Fin n} (s : Plane G o t) :
    2*(t:ℤ) = (t:ℤ) + t ∧ 0 ≤ (t:ℤ) - G.g o ∧
    (((t:ℤ)-G.g o).toNat : ℤ) = (t:ℤ) - G.g o ∧
    ((t:ℤ)-G.g o).toNat ≤ t ∧ Layers.limit G o t ≤ 2*t := by
  have := s.low
  have := s.nonneg
  unfold Layers.limit
  omega

end FastLDMI.Audit.Signed
