import Rank2.UniformForest.Bench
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


open OnlineRename Link
variable {e : Departure s} {D : Swing e} {H : Draft.Shape e.flight.ledger}


open OnlineSchedule OnlineAssets
namespace Handover
variable {B₀ : Berth m p} {q u : Thin.Choice (Fin p)} {l : Thin.Choice (Line m)}
    {g : Curtain D.Z (Swing.pivot s l)}


open OnlineFrame
variable {I : Type} {key : Address I}
set_option linter.style.haveILetI false in
theorem extend_fee (u : Indexed I key) (t : ℕ) (hf : fee u + 2 ≤ 32) :
    fee (extend u t hf).val = fee u + 1 + 1 := by
  letI := u.dec
  letI := u.numbering
  letI := u.addr
  letI := u.listing
  letI : Ranked I := by
    change @Ranked I u.numbering u.addr
    rw [u.correct]
    exact u.ranked
  have ht : Listing.fee (I ⊕ Fin t) ≤ 32 := by
    change fee u+1+1 ≤ 32
    omega
  suffices ∀ k (e : u.addr = k),
      fee (Eq.mp (congrArg (fun z => Run (More I z t)) e) (OnlineRename.pack (I ⊕ Fin t) ht)).val = fee u + 1 + 1 from this _ u.correct
  rintro _ rfl
  rfl

end Handover
end Rank2.UniformForest.Interior
