import FastLDMI.Window.Shelf.Relief

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Gliding
open Polar Arbor Motion
noncomputable section
namespace Shelf
open Tier (Book Bin Cache)
open Tier.Sectional (Closed)
open Conform Canopy Patch Transit
open MM (Result)
open Arms.Dag (steps)

open Distance Numeric Numeric.Dispatch Ferry Recode Dock
variable {T I W K : Type} [Fintype T] [Fintype I] [DecidableEq T] [DecidableEq I]
  [DecidableEq W] [Field K]
  {B : Tree T W} {S : Chart T I K} {D E : MatrixD (Axes T I) W}
  {P : Tier.Book (Axes T I) K} {Y : Tier.Bin (Axes T I) K}
  {L M : Polar.Change (Axes T I) K}
  {x y z : Store (Axes T I) K} {F J : Finset W} {t : Finset T}
  {A : Mat (Axes T I) K} {X : Matrix (Axes T I) (Axes T I) K}
  {u c θ l : ℤ} {d n N : ℕ} {i j : T} {a : Axes T I}
  {R : Axes T I → Prop} {σ τ : W → ℕ}
  {h : Axes T I → Bool}
  {β : MM.Bank} {ε γ : ℝ}
open scoped Classical

variable {U : Type} [Fintype U] [DecidableEq U] {w : W}
    {C : Finset (Axes T I)} {e : U → Axes T I} {g : Axes T I → U}
    {s : Finset U} {v : Axis U} {p : U} {Y₀ : Store U K} {H H₀ : Polar.Change U K}
    {A₀ : Matrix U U K} {κ m b r : ℕ} {j₀ : ℤ}
    {y₀ : Numeric.Face T I K} {α : I → ℤ} {f : Tier.Install.Snapshot T I K}
    {data : LDMI.Check.Data T I} {order : List W}
    {Q : Arbor.Input (Axes T I) K}

variable (q₀ : Start B D S x X n) (k₀ : Here B D S w e g s)

open Dock (ice)
variable (p₀ : Trip (Tier.plain (portion e g (plant S))) .empty (Dock.all U) s 0 u
    (ice (portion e g (plant S)).mate s (view e g x) u) H l Y₀ H₀ A₀)

abbrev tripReady (S : Chart T I K) (e : U → Axes T I) (g : Axes T I → U)
    (s : Finset U) (x : Store (Axes T I) K) (X : Matrix (Axes T I) (Axes T I) K)
    (u : ℤ) (n : ℕ) (H : Polar.Change U K) :=
  Epoch.Gate (Tier.plain (portion e g (plant S))) .empty (Dock.all U) s 0 u
    (ice (portion e g (plant S)).mate s (view e g x) u) H n u ∧
  slide (view e g x).B * H = screen (X.submatrix e e) (portion e g (plant S)).mat

include q₀ k₀
theorem deck (j : 0 ≤ u) :
    ∃ H, tripReady S e g s x X u n H := by
  have t₀ := q₀.forest.trim (sealed q₀ k₀.loc)
  obtain ⟨p,o⟩ := k₀.sector.pick t₀.forest q₀.alt t₀.normal
  exact Dock.gate ⟨p,o⟩ ⟨fun i => q₀.alt.diag (e i),fun i j => q₀.alt.skew (e i) (e j)⟩
    (single k₀) (parity q₀ k₀) j

include p₀
theorem fresh (z₀ : tripReady S e g s x X u n H) :
    Forest (portion e g (plant S)) All Y₀ (A₀ * X.submatrix e e) :=
  Dock.restore ⟨fun i => q₀.alt.diag (e i),fun i j => q₀.alt.skew (e i) (e j)⟩
    z₀.1 z₀.2 p₀

theorem relief (z₀ : tripReady S e g s x X u n H)
    (m : Tier.Normal n .empty All Y₀)
    (b : (twice B).Legal (wait w l.toNat)) :
    Relief B D S w x X n l (view g e Y₀) (implant (· ∈ reach B D w) g A₀) := by
  have p := Dock.source k₀.sector (sealed q₀ k₀.loc) q₀.placed
  refine ⟨k₀.sector.apply q₀.alt (whole q₀ k₀.loc) (Ferry.total p₀).2
    ⟨fresh q₀ k₀ p₀ z₀,m⟩,Dock.run k₀.sector (port q₀ k₀) p p₀ z₀.1.positive b,
    fun _ h k => active_fee q₀ k₀ p₀ h k⟩

end Shelf

end
end FastLDMI.Gliding
