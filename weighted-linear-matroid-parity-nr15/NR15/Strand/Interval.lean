import NR15.Strand.Paths

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Strand

open NR53 NR53.Front NR53.Phys NR53.Phys.Reader NR53.Repair NR53.Repair.Actual
open NR53.Repair.Actual.Middle NR53.Wedge NR15.Ridge Finset
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n t d k H : ℕ} {root a : Fin n → Fin n}
  {h : Fin n → Pile F} {i j l m : Fin n} {L : Set (Fin n)}
  {K : Matrix (Fin n) (Fin n) F} {M : (Fin n → F) →ₗ[F] (Fin n → F)}
  {u : Fin n → Fin n → F} {p : Fin n → ℤ} {χ : Fin n → Bool}
  {c c' : Deck F n} {f : Set (Fin n) → ℕ} {P : Mouth.Scale}

def span (c : Deck F n) (i : Fin n) (k : ℕ) := ∑ d ∈ range k, duration (c.pole i) d

def cluster (c : Deck F n) (i : Fin n) (t : ℕ) := {j | t < Reach.share j c i}

theorem span_succ (c : Deck F n) (i : Fin n) (k : ℕ) :
    span c i (k+1) = span c i k + duration (c.pole i) k :=
  sum_range_succ _ _

theorem covered (a : Nested c root) (e : d < high c i) (v : j ∈ zone c d i) :
    span c i (d+1) ≤ Reach.share j c i := by
  unfold Reach.share Meter.value span
  refine le_trans (b:=∑ k ∈ range (d+1), Meter.bill (fun U => Balance.flag U j) c i k)
    (le_of_eq ?_) (sum_le_sum_of_subset (range_mono e))
  apply sum_congr rfl
  intro k r
  have g := a.down i d e.le k (Nat.le_of_lt_succ (mem_range.mp r)) v
  simp [Meter.bill,Balance.flag,g]

theorem outside (a : Nested c root) (v : j ∉ zone c d i) :
    Reach.share j c i ≤ span c i d := by
  unfold Reach.share Meter.value span
  rw [← sum_filter_of_ne (p:=fun k => k < d) (s:=range (high c i))
    (f:=Meter.bill (fun U => Balance.flag U j) c i) (by
      intro k b e
      by_contra! y
      have t : j ∉ zone c k i := fun w => v (a.down i k (mem_range.mp b).le d y w)
      simp [Meter.bill,Balance.flag,t] at e)]
  apply le_trans _ (sum_le_sum_of_subset (f:=fun k => duration (c.pole i) k)
    (show (range (high c i)).filter (fun k => k < d) ⊆ range d from
      fun k g => mem_range.mpr (mem_filter.mp g).2))
  apply sum_le_sum
  intro k _
  by_cases u : j ∈ zone c k i <;> simp [Meter.bill,Balance.flag,u]

theorem slice (a : Nested c root) (e : d < high c i) (b : span c i d ≤ t)
    (g : t < span c i (d+1)) : cluster c i t = zone c d i := by
  ext j
  exact ⟨fun u => by_contra fun v => Nat.not_lt.mpr ((outside a v).trans b) u,
    fun v => g.trans_le (covered a e v)⟩


end NR15.Strand
