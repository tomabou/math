import FastLDMI.Window.Weak.Coast

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open Polar Arbor Motion Tier
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {n m b κ : ℕ} {θ c : ℤ} {x y : Store V K} {P : Book V K} {Y : Bin V K}
  {L M : Polar.Change V K} {t : Finset V} {g : V → V} {A : Matrix V V K}

namespace Weak
open Patch Conform Tier.Sectional Total
variable {z : Store V K} {i j h : V} {W : Polar.Change V K}
  {B X : Matrix V V K} {R : V → Prop} {D : Decision V K}
  {u : ℤ} {s : Scan.State (Polar.H V) K} {a d N : ℕ} {F : Finset V}
  {v : Axis V} {β : MM.Bank} {ε γ : ℝ}

variable [DecidableEq K]

theorem grant (e : Given m P Y x L g t b θ)
    (k : ∀ i, i ∈ F ↔ ¬Idle g t i) (a : Active P.toInput x t c) :
    Flight.PermitAll P Y (· ∈ F) t c θ x L m b := by
  have j : Flight.Begin P Y t c θ x L := ⟨e.cache,e.clear,a⟩
  refine ⟨j,e.normal,e.margin,?_,?_⟩
  · intro u y M A _ p
    exact (history e.place k a.single p).1.closed k
  intro u y M A D s h p w
  obtain ⟨z,d⟩ := history e.place k a.single p
  exact ⟨Total.proper w (e.safe.single h (p.beginAt j).cache z d),
    fun i t => sleeping w z (not_not.mp (mt (k i).mpr t))⟩

theorem success {out : Flight.Output V K} (e : Given m P Y x L g t b θ)
    (k : ∀ i, i ∈ F ↔ ¬Idle g t i) (a : Active P.toInput x t c)
    (w : Flight.Finished P Y (· ∈ F) t c θ x L m b κ out) :
    Done m P Y x L g t b θ κ out.2 := by
  have j := (grant e k a).given
  have g₀ : out.1 = b := by
    rcases w.arrived with h|⟨z,M,B,p,n⟩
    · exact h
    obtain ⟨u,d⟩ := history e.place k a.single p
    exact w.bound.eq_or_lt.resolve_right
      (fun h => n (e.safe.stop h (p.beginAt j).cache u d))
  obtain ⟨M,A,p,r⟩ := w.history
  obtain ⟨z,d⟩ := history e.place k a.single p
  have h := p.beginAt j
  rw [g₀] at h d
  exact ⟨w.normal,h.clear,z,M,A,h.cache,d,r⟩

end Weak

end
end FastLDMI.Gliding
