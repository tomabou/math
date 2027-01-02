import NR15.Spine.Join
import NR15.Bridge.High
import NR15.Return.Done
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Spine


open NR53 NR53.Snapshot NR15.Digit NR15.Flag NR15.Flag.Tail NR15.Mid
open NR15.Tier.Study (span radius radius_bound)
open Finset
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {S Z : Type} {δ : ℝ}
  {t : Stage F} {n d q k j f m h : ℕ} {u : Port.Data F} {x : Digit.Frame F}
  {V W : t.Snapshot} {X Y : Selection t.pairs}

def Built (F : Type) [Field F] [DecidableEq F] :=
  ∀ δ : ℝ, 0 < δ → δ ≤ 1/2 → ∀ n : ℕ, ∃ (S Z : Type) (r : Loop F S Z) (d q k j : ℕ),
    r.Funded δ d n q ∧ ∀ t, r.factor t + 1 ≤ k*(logs t)^j

theorem middle_band (a : Built F) : Mid.Solved F := by
  intro δ p y n
  obtain ⟨S,Z,r,d,q,k,j,e,h⟩ := a δ p y n
  exact ⟨S,Z,r.via (Port.entries F p y),_,_,k,j,paid (Port.entries F p y) e,h⟩

theorem solve {ε : ℝ} (a : Built F) (e : 0 < ε) : Goal F ε :=
  of_middle (middle_band a) e


end NR15.Spine
