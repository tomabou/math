import Rank2.UniformForest.BudgetTaller
set_option autoImplicit false
namespace Rank2.UniformForest.Interior
open Forest Forest.Circuit Online Internal.Bundle

variable {m n p d k c b t w a f₀ : ℕ} {A : Wire}
    {K : Type} [Field K] [DecidableEq K]
    {Y : Memory m p} {r : Road m} {B : Support m}
    {σ : Fin k ↪ Fin m} {T : Tree B} {e : Covers σ B}
    {U : Inner.FullTree k} {Z : Code A (Point d)}
    {q : Circuit.Reader A (Key m (Channel p) Unit)}
open Epoch
variable {f : Rates} {j : Design m n p} {X : Assets f d m p} {s : Lane m p}
    {r₀ : Registers A s d n} {M : Meso.Delay.Handler m n p s.delay}

open Queue UniformDense
open scoped Classical

open OnlineMeter
namespace Budget
variable {e : Departure s} {D : Swing e}

open Meter RowDirectory
variable {H : Draft.Shape e.flight.ledger}
    {I : Type} {x : A K} {h : K → ℕ}

open GroupWrite Charge
theorem holes (h : K → ℕ) (x : A K) (D : Swing e) :
    Neutral h (missing D (queued D)) x (unpaired D) := by
  have ht := Queue.dispatched (owner:=D.home) (ok:=fun i => i ∉ queued D) (h:=h) (x:=x)
    (r:=fun i => .addr (D.home i)) (f₀:=fun i => .flag (decide (i ∉ queued D)))
    Finset.univ.toList (s.Y.cover.bound.trans (Charge.count_le _))
    (fun _ => ⟨rfl,(by decide : 1 ≤ 12),le_rfl⟩) (fun _ => ⟨rfl,(by decide : 1 ≤ 24),le_rfl⟩)
  unfold missing
  refine ht.bind ?_
  convert Neutral.label h x (unpaired D) using 1
  congr 1
  ext j
  let f := winners D.home (fun i => i ∉ queued D) Finset.univ.toList
  have h : Found D.home (fun i => i ∉ queued D) j (f j) := by
    simpa using found D.home (fun i => i ∉ queued D) Finset.univ.toList j
  simp only [unpaired,novel,Finset.mem_filter,Finset.mem_univ,true_and]
  change (f j).isNone = true ↔ _
  cases he : f j with
  | none =>
    rw [he] at h
    exact ⟨fun _ ⟨i,hi,he⟩ => h i hi he,fun _ => rfl⟩
  | some i =>
    rw [he] at h
    exact ⟨by simp,fun hz => (hz ⟨i,h⟩).elim⟩


theorem directories (h : K → ℕ) (x : A K) (D : Swing e) :
    Neutral h (RowDirectory.build D) x (required D) := by
  unfold RowDirectory.build
  exact (metadata h x D).bind ((climbing h x s.Y D.Z).bind
    ((mask (flagCharge h x D.H)).bind
      ((mask (flagMark h x D)).bind ((holes h x D).bind (.label ..)))))

end Budget
end Rank2.UniformForest.Interior
