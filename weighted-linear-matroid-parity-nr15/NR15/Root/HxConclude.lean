import NR15.Root.HxWire
import NR15.Root.TFService
import NR15.Flag.SummitSigned
import NR15.Tier.MidEntry

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.High
open NR53 NR53.Branched Finset NR15.Tier NR15.Tier.Market NR15.Digit NR15.Flag.Aux.Epoch
open scoped Classical

open NR15.Flag.Aux
variable {F : Type} [Field F] [DecidableEq F] {H : Kit F}
    {v w : Body F} {t : Stage F} {I X D Y : Type} {δ : ℝ} {b c k l : ℕ}

open NR15.Control (Plan)
open Glide (Trigger)
variable {σ μ : ℝ} {d : ℕ}

def Supply (F : Type) [Field F] [DecidableEq F] :=
  ∀ δ : ℝ, 0 < δ → δ ≤ 1/2 →
    ∃ (c : ℕ) (H : Kit F), 4194304 ≤ c ∧ Program H δ c ∧ CanPivot F δ c H.k

theorem enter (v : Supply F) (e : Boot.Safe d σ μ) (p : Boot.Proven F σ) :
    ∃ (c : ℕ) (H : Kit F),
      Nonempty (Engine H c (min μ (1/2)) d μ) := by
  obtain ⟨α,⟨recorder⟩⟩ := p
  obtain ⟨J,proof⟩ := TF.service (F:=F)
  obtain ⟨β⟩ := NR15.Flag.Ordered.Bottom.Pass.Summit.terminal proof recorder e.gt
  have p₀ : 0 < min μ (1/2) := lt_min e.pos (by norm_num)
  obtain ⟨c,H,a,P,q⟩ := v _ p₀ (min_le_right ..)
  exact ⟨c,H,engine P p₀ (min_le_left ..) α β e a q⟩

theorem summit (v : Supply F) (e : Boot.Safe d σ μ) (p : Boot.Proven F σ) :
    Nonempty (Summit.Exit F (Cost.beta (d+1)+μ)) := by
  obtain ⟨_,_,⟨a⟩⟩ := enter v e p
  exact ⟨a.exit⟩

end NR15.Root.High
