import FastLDMI.Window.Point.Force

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open Polar Arbor Motion Star Scan
noncomputable section
namespace Point
open Cruise SpanRun Transit
open Tier.Sectional (remainder remainder_between)
open Canopy (cut Deep mem_cut)
open DTree (Index)
open Patch Foil Total Watch
open MM (Result)
open Polar.Port
open Arms.Dag (steps)
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {i j k : V} {F J t : Finset V} {m : V → V} {q : V → ℤ}
  {u θ c : ℤ} {P : Tier.Book V K} {Y : Tier.Bin V K}
  {A B X : Matrix V V K} {M L : Polar.Change V K}
  {x y z : Store V K} {v : Axis V} {u₀ : Axis (H V)} {n b d : ℕ}
  {R T : V → Prop} {D δ : Decision V K} {order : List V} {κ : ℕ}
  {f g : V → K} {z₁ : Trace (H V)} {r : H V → ℕ} {s : State (H V) K}

variable {a : V → Star.Kind} {l : ℤ} {f₀ g₀ k₀ : V → K}
  {ρ : V → V → Result K} {π : Plate V K}

variable [DecidableEq K]
variable (h : Open P Y R t c θ x L a z₁) (p : Plain P Y R t c θ x L a f l y M)
    (w : Departure y t s P Y M D 1 (c-l) (θ-l))
    (e₂ : Signal.Regular y a D)

include h p e₂

theorem noExpiry (q₁ : Quiet (stage P.mate y D 1)) (p₀ : Pins x a l) :
    Pins x a (l+1) := by
  intro i y₀ m g₁ b₀ e₀ j
  have v := p₀ i y₀ m g₁ b₀ e₀ j
  have s₀ : a (x.m i) = .pin := (h.force.flow.same (h.force.flow.fixed i)).trans y₀
  have k : y.nodes (x.m i) = .fork (m + -l) g₁ b₀ e₀ := by
    by_cases g : l = 0
    · rw [p.sailed,g,sailing,if_pos rfl,j,neg_zero,add_zero]
    rw [(p.route.pattern h.available.cache p.sailed g).keep s₀,j,shorter]
  have n : m + -l + -1 ≠ 0 := by
    intro u
    have r := q₁ i
    change packet (Arbor.replace _ _ _ _ (rename y D i)) = none at r
    rw [e₂.unmerged,p.route.names,Arbor.replace,e₂.unchanged,s₀,k,shorter,packet,if_pos u] at r
    contradiction
  omega

include w
theorem noCollision (σ : Designed x z₁ a f) : Cruise.event x a f l := by
  have z : Slot x a D.rate l := by
    refine ⟨?_,?_⟩
    · rw [← p.route.names];exact e₂.shear w
    rw [← p.route.pricesEq,← p.route.names]
    exact e₂.fits w
  apply clear h σ p.trip.nonneg z
  rw [← p.route.pricesEq,← p.route.table,← p.route.names]
  exact e₂.safe w

end Point

end
end FastLDMI.Gliding
