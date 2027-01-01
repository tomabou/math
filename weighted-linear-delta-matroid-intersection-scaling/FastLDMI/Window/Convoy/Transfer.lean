import FastLDMI.Window.Tiles.Bill

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Gliding
open Polar Arbor Motion
noncomputable section
namespace Convoy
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

variable [DecidableEq K] {w₀ : Axis W} {v₀ : Axis (Axes T I)} {t₀ : Axis T} {i₀ : Axis I}
open Shelf

variable {w₁ : W} {d₀ : W → ℕ} {q : W → Option ℕ}

variable [Fintype W]

variable {o : Ship.Packet (Axes T I) K} {X₀ X₁ X₂ : Matrix (Axes T I) (Axes T I) K}
  {Y : Store (Axes T I) K} {F₀ : Finset W}
open Ship

/-!
A sector not yet processed retains exactly the original local data, including
the restriction of the semantic basis map. Hence the precomputed local job can
be applied to the current table by evaluating its capsule again on mixed entries.
-/

theorem multiply (a : Holds R x y X X₀) (b : Tier.Trial.Confined R X₁)
    (i j) (h : R i) (k : R j) : (X₁*X₀) i j = (X₁*X) i j := by
  have e : Borderless R X₁ := Tier.Sectional.confined_split b
  rw [Matrix.mul_apply,Matrix.mul_apply]
  apply sum_congr rfl
  intro t _
  by_cases p : X₁ i t = 0
  · simp [p]
  rw [a.map _ _ ((e p).mp h) k]

theorem transfer (a : Holds (· ∈ reach B D w) x y X X₀)
    (p : Relief B D S w x X n l z X₁) :
    Relief B D S w y X₀ n l z X₁ := by
  have f := p.applied
  have h : Holds (· ∈ reach B D w) z z (X₁*X) (X₁*X₀) :=
    ⟨fun _ _ => rfl,fun _ _ => rfl,fun _ _ _ _ => rfl,fun _ _ => rfl,multiply a f.supported⟩
  exact ⟨⟨f.supported,f.unit,h.keep f.localView⟩,⟨p.trajectory.fixed,p.trajectory.price,
    fun i j u v t => by rw [a.q i u];exact p.trajectory.pull _ _ u v t⟩,p.price⟩

theorem untouched (p : Welded (· ∈ C) y Y z X₁)
    (f : Applied (plant S) (· ∈ C) n X₀ X₁ Y)
    (s : Sealed (· ∈ C) y) (t : Sealed R y)
    (a : Holds R x y X X₀) (b : ∀ i, R i → i ∉ C) :
    Sealed R z ∧ Holds R x z X (X₁*X₀) := by
  have d := p.there f.supported X₀
  refine ⟨?_,⟨fun i h => (d.m i (b i h)).trans (a.m _ h),
    fun i h => (d.q i (b i h)).trans (a.q _ h),
    fun i j h k => (d.b i j (b i h) (b j k)).trans (a.b _ _ h k),
    fun i h => (d.child i (b i h)).trans (a.child _ h),
    fun i j h k => (d.map i j (b i h) (b j k)).trans (a.map _ _ h k)⟩⟩
  intro i
  by_cases h : i ∈ C
  · exact iff_of_false (fun k => b _ k ((p.seal s f.localView i).mpr h)) (fun k => b _ k h)
  rw [d.m i h,t i]

end Convoy

end
end FastLDMI.Gliding
