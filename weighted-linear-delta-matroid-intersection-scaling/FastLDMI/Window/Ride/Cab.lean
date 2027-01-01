import FastLDMI.Window.Watch.Roll
import FastLDMI.Window.Layering.Orient

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open Polar Arbor Motion Star Scan
noncomputable section
namespace Ride
open Patch Foil DTree Total Watch
open MM (Result)
open Polar.Bundle Polar.Port
open Arms.Dag (steps)
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K] [DecidableEq K]
  {i j h k : V} {F J t : Finset V} {m : V → V} {q : V → ℤ}
  {u θ c : ℤ} {P : Tier.Book V K} {Y : Tier.Bin V K}
  {A B X : Matrix V V K} {M L : Polar.Change V K}
  {x y z : Store V K} {v : Axis V} {u₀ : Axis (H V)} {n b d : ℕ}
  {R T : V → Prop} {D : Decision V K} {order : List V} {κ : ℕ}
  {z₁ : Trace (H V)} {r : H V → ℕ} {α : H V}
  {E E' : Data (H V) K} {a a' : Papers (H V) K} {s s₀ : State (H V) K}
  {p : Keys (H V)} {g : Notebook (H V) K} {U : Sheet (H V) K}
  {τ τ' : Carry.Ledger V K} {β : MM.Bank} {ε γ : ℝ} {N : ℕ} {o : Setup P Y x L t c θ}
  {J₀ : Result (ResultOf V K)}
structure Cab (V K : Type) where
  top : Foil.Plate V K
  ledger : Carry.Ledger V K
  doc : Total.Papers (H V) K

structure Ready (b : ℕ) (Y : Tier.Bin V K) (R : V → Prop) (t : Finset V) (order : List V)
    (d : ℕ) (x : Store V K) (E : Data (H V) K) (F : Finset V) (y : Cab V K) : Prop where
  top : y.top = plate x
  paid : Carry.Valid b F x.m y.ledger
  mask : x.B = Tier.Sectional.remainder x.m (y.ledger.read x.m)
  visible : ∀ i, R i → i ∉ F →
    Canopy.Deep Y order d (Canopy.cut x.m i) (x.m i) (x.nodes (x.m i)) (y.ledger.read x.m)
  promises : Promised E y.doc x t F (Reporter.rank order) (Reporter.tariff b)

variable {y₀ y₁ : Cab V K}

theorem Ready.supply (p : Ready b Y R t order (d+1) x E F y₀)
    (g : F ⊆ Gain.full D) (h : ∀ i, ¬ R i → D.mode i = .off) :
    Patch.Supply Y R x D order d (y₀.ledger.read x.m) := by
  refine ⟨p.mask,h,fun i r u => p.visible i r ?_⟩
  exact fun a => u (Gain.mem_full.mp (g a))

theorem Ready.probes (p : Ready b Y R t order d x E F y₀) :
    Motor.Probes (y₀.ledger.now x.m) x.B (Carry.price b) :=
  p.paid.current p.mask

def Cab.audit (v : Axis V) (u₀ : Axis (H V)) (r : H V → ℕ) (t : Finset V)
    (c : ℤ) (y₀ : Cab V K) :=
  Watch.audit (Index.ofAxis v) (Index.ofAxis u₀) t y₀.top.q c y₀.doc r

theorem Ready.inspect (v : Axis V) (u₀ : Axis (H V)) (p : Ready b Y R t order d x E F y₀)
    (a : Current x.m x.B t x.q c) :
    Validated E y₀.doc x t c (Reporter.rank order) (Reporter.tariff b)
      (Cab.audit v u₀ (Reporter.rank order) t c y₀) := by
  rw [Cab.audit,p.top]
  exact Watch.audit_ok _ _ a p.promises.ready

end Ride

end
end FastLDMI.Gliding
