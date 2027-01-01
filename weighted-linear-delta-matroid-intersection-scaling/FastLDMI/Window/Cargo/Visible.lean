import FastLDMI.Window.Cargo.Pivot

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open Polar Arbor Motion Star Scan
noncomputable section
namespace Cargo
open Cruise SpanRun Ride
open Tier.Sectional (remainder remainder_between)
open Canopy (cut Deep mem_cut)
open Patch Foil Total Watch
open MM (Result)
open Polar.Port
open Arms.Dag (steps)
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {i j h k : V} {F J t : Finset V} {m : V → V} {q : V → ℤ}
  {u θ c : ℤ} {P : Tier.Book V K} {Y : Tier.Bin V K}
  {A B X : Matrix V V K} {M L : Polar.Change V K}
  {x y z : Store V K} {v : Axis V} {u₀ : Axis (H V)} {n b d : ℕ}
  {R T : V → Prop} {D δ : Decision V K} {order : List V} {κ : ℕ}
  {f g : V → K} {z₁ : Trace (H V)} {r : H V → ℕ} {s : State (H V) K}
variable {a : V → Star.Kind} {l : ℤ} {H' : V → Prop}

variable {E E' : Data (H V) K} {α η ξ : H V} {r₀ : H V → Record (H V)}
  {a₁ a₂ : Papers (H V) K} {C₁ C₂ : Clerk (H V) K} {p₀ : Bank (H V) K}
  {ρ : V → V → Result K}

variable {τ τ' : Carry.Ledger V K} {y₀ y₁ : Cab V K}

theorem visible (w : Flow x.m a t x.q c) (e : y.nodes = knit P.mate x a f g l)
    (h₀ : a i ≠ .full) (s₀ : Shear x.m a f)
    (j₀ : Deep Y order d (Canopy.cut x.m i) (x.m i) (x.nodes (x.m i)) (τ.read x.m)) :
    Deep Y order d (Canopy.cut x.m i) (x.m i) (y.nodes (x.m i)) ((blend τ f).read x.m) := by
  have k₀ : a (x.m i) ≠ .full := by rw [w.same (w.fixed i)];exact h₀
  have n₀ : Deep Y order d (Canopy.cut x.m i) (x.m i) (y.nodes (x.m i)) (τ.read x.m) := by
    rw [e,knit]
    cases n : a (x.m i) with
    | pin => exact shorten j₀ _
    | off => exact j₀
    | full => exact (k₀ n).elim
  have no (j : V) (p : j ∈ Canopy.cut x.m i) : f j = 0 := by
    by_contra z
    exact h₀ ((w.same (mem_cut.mp p)).symm.trans (s₀ z).1)
  apply n₀.same
  intro j k u₁ v₁
  rw [read w.fixed,Motion.Code.sparse,s₀.same_rate]
  simp [no j u₁,no k v₁]

theorem due (p : Route P Y t c θ x a f l y M)
    (v₁ : ∀ i, i ∈ F ↔ a i = .full)
    (u₁ : Carry.Valid b F x.m τ) :
    Carry.Valid b F y.m (blend τ (Cruise.through x.m x.q f l)) := by
  rw [p.names]
  exact valid u₁ (fun i h => (v₁ i).mpr (p.chosen.saved l h).1)

theorem masked (p : Route P Y t c θ x a f l y M)
    (v₁ : x.B = remainder x.m (τ.read x.m)) :
    y.B = remainder y.m ((blend τ (Cruise.through x.m x.q f l)).read y.m) := by
  rw [p.names,p.table,read p.flow.fixed,← mask p.flow.fixed,contact,v₁]

end Cargo

end
end FastLDMI.Gliding
