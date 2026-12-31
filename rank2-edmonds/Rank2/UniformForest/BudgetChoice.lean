import Rank2.UniformForest.BudgetPayment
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

noncomputable def label (H : Draft.Shape e.flight.ledger) :
    Option (Payment H) → Option (Finset s.origin.nodes) :=
  Option.map fun _ => Link.extras H

@[macro_inline] def check (old : Origin s) (now : Layout s.Y)
    (changed : Flags s.Y e.flight.changes) (frames : Scan.Frames m)
    (hd : Decoded H.draft frames) (u b : ℕ) : Run (Option (Payment H)) :=
  let a := payment old now changed frames hd
  Run.step (if old.spent+2*u+a.plan.extra.count 0 ≤ b then some a else none) (cost m + 16)

theorem check_ok (old : Origin s) (now : Layout s.Y)
    (changed : Flags s.Y e.flight.changes) (frames : Scan.Frames m)
    (hd : Decoded H.draft frames) (u b : ℕ) (hu : u=e.size) :
    label H (check old now changed frames hd u b).val =
    (if s.spent+2*e.size+(Link.extras H).card ≤ b then some (Link.extras H) else none) := by
  unfold label check
  simp only [Run.step,old.count,hu]
  rw [(payment old now changed frames hd).valid.extra.number]
  split <;> rfl

@[macro_inline] def admitted (old : Origin s) (now : Layout s.Y)
    (changed : Flags s.Y e.flight.changes) (frames : Scan.Frames m)
    (hd : Decoded H.draft frames) (u b : ℕ) (hu : u=e.size) :
    UniformForest.Marks (A:=A) (Meter.admitted H b) (label H) c (cost m+16) where
  run _ _ := check old now changed frames hd u b
  ok := by
    intro K _ _ N h x y hx
    obtain ⟨w,ht⟩ := admit h x H b
    rw [check_ok old now changed frames hd u b hu]
    have := rate_large (N+w)
    exact ⟨w,ht,(Nat.le_add_left _ _).trans (Nat.le_mul_of_pos_right _ (by omega))⟩
  same _ _ _ := ⟨rfl,rfl⟩

end Budget
end Rank2.UniformForest.Interior
