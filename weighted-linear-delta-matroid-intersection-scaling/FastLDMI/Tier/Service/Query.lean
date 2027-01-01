import FastLDMI.Tier.Flux.Charge

/-! # Access to the decision and projection solvers

Only the concrete axes, active store, directory and materialized report are
inputs. The names and support of a numerical realization occur only in the
proof obligations.
-/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Service
open Polar Arbor Sectional Numeric Scaling Traverse Pulse Rewrite Install Numeric.Dynamic Flux
noncomputable section
variable {T I K : Type} [DecidableEq T] [DecidableEq I] [Fintype T] [Fintype I] [Field K]
  {A : Mat (Axes T I) K} {c : Record I} {U t : Finset T} {p : T → ℤ} {w : I → ℤ}
  {P Q : Book (Axes T I) K} {u u₀ : Store (Axes T I) K} {Y Z : Bin (Axes T I) K}
  {M N : Polar.Change (Axes T I) K} {C d : Finset I}
  {D : Finset (Axes T I)} {x : Traverse.State (Axes T I) K}
  {S : Selection (Axes T I) K} {o : Axes T I → ℤ}

variable {m k : ℕ} {e : Axes T I ≃ Fin m} {r : Axis (Axes T I)}
  {F : Stream.Jobs (Axes T I) K k} {J : Finset (Fin m)}
  {X : Stream.Square K m k} {R : Matrix (Fin k) (Fin m) K} {v : Reform.Archive K k m}
  {policy : Policy} {z : Route.Locus policy F} {θ : Axes T I → Axes T I}

variable {a b : ℕ} {L G W d₀ H M₀ N₀ u' s' : ℕ}
  {S₀ T₀ B₀ C₀ ε : ℝ} {g₀ : MM.Kernels}
  {f : Snapshot T I K} {j : Stream.Report (Axes T I) K r.len}


variable {V : Type} {B : Numeric.Tree T V} {α : I → ℤ} {y y' : Face T I K}
  {want : Bool} {o₀ v₀ w₀ : Finset I} {base : I → Mark} {g : Snapshot T I K}

def Success (z : Seat A c U p w P u₀.toBed M) :=
  ∃ t : Finset T, t ⊆ U ∧ t.card = 2 ∧ ∃ d, Reg z.layout.table (axes t d)

theorem success (z : Seat A c y.chart.live y.chart.price (weight α y.marks) P u₀.toBed M)
    (v : Numeric.Valid A α B y) (q : c.Projects α y) :
    Success z ↔ ¬ y.chart.stopped := by
  rw [z.model.stopped v q]
  constructor
  · rintro ⟨t,h,g,d,j⟩ x
    exact x _ h d j g
  intro r
  by_contra n
  exact r (fun t u d k a => n ⟨t,u,a,d,k⟩)

abbrev Probe (T I K : Type) :=
  Axis T → Axis I → Axis (Axes T I) → Finset T → Store (Axes T I) K → Pulse Bool

def Answers (q : Probe T I K) (a : Axis T) (b : Axis I) (r : Axis (Axes T I))
    (cost : ℕ) :=
  ∀ {A c U p w P u₀ M} (z : Seat A c U p w P (Store.toBed u₀) M),
    (q a b r U u₀).Ensures (fun x => x = true ↔ Success z) cost

abbrev Picker (T I K : Type) :=
  Axis T → Axis I → (r : Axis (Axes T I)) → Bool → Finset T → Snapshot T I K →
    Traverse.State (Axes T I) K → Stream.Report (Axes T I) K r.len →
      Pulse (Finset T × Finset (Fin r.len))

def Selects (want : Bool) (U : Finset T) (Y : Bin (Axes T I) K)
    (u₀ : Store (Axes T I) K) (z : Route.Locus policy F)
    (e : Axes T I ≃ Fin m) (t : Finset T) (J : Finset (Fin m)) :=
  t ⊆ U ∧ (want = true → t.card = 2) ∧ (want = false → t = ∅ ∧ Flux.Stable Y e J) ∧
    Proposal z e u₀.B t J

/-- The price of the projection solver may depend on the actual support
chosen by the solver and on the width and area redeemed by opening packets. -/
abbrev Tariff := ℕ → ℕ → ℕ → ℕ

def Solves (pick : Picker T I K) (a₀ : Axis T) (b₀ : Axis I) (r : Axis (Axes T I))
    (policy : Policy) (price : Tariff) :=
  ∀ {A c U p w P u₀ M Y a b x j l d want}
    (s : Seat A c U p w P (Store.toBed u₀) M) (_ : Cache P Y All u₀ M)
    (_ : Known c Y) (_ : want = true → Success s)
    (_ : Stream.Output r policy u₀ Y a b x j l d)
    (z : Route.Locus policy j.events) (_ : z.stage 0 = x)
    (_ : z.contact = Route.roots (z.stage 0)) (_ : z.stage j.tape.length = beginFrom u₀ Y),
    let h := pick a₀ b₀ r want U ⟨c,Y,u₀⟩ x j
    Selects want U Y u₀ z j.axis h.val.1 h.val.2 ∧
      h.time ≤ price h.val.2.card (a-l) (b-d)


end
end FastLDMI.Tier.Service
