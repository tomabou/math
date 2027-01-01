import FastLDMI.Window.Convoy.Walk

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

def paid (J : Finset W) (σ : W → ℕ) (w : W) := if w ∈ J then 2*σ w else 0

theorem grow (u : w ∉ J) : paid (insert w J) σ = paid J σ + wait w (2*(σ w:ℤ)).toNat := by
  funext i
  by_cases a : i = w
  · subst i
    simp [paid,u,wait,duration]
    omega
  simp [paid,a,wait,duration]

theorem zero (σ : W → ℕ) : paid ∅ σ = 0 := by ext; simp [paid]

theorem down (J : Finset W) (q : (twice B).Legal (double σ)) :
    (twice B).Legal (paid J σ) := by
  apply legal_le q
  intro i
  simp only [paid,double]
  split <;> omega

theorem end_paid (a : B.Width S F true q σ) : paid F σ = double σ := by
  ext i
  by_cases t : i ∈ F
  · simp [paid,t,double]
  simp [paid,t,double,a.off i t]

structure Current (B : Tree T W) (D : MatrixD (Axes T I) W) (S : Chart T I K)
    (F J : Finset W) (σ : W → ℕ)
    (x y : Store (Axes T I) K) (X X₀ : Matrix (Axes T I) (Axes T I) K)
    (n m : ℕ) : Prop where
  ready : Recode.Ready (plant S) All n y X₀
  placed : Positioned (twice B) D y (paid J σ)
  live : ∀ i ∈ S.live, y.q (.inl i) = -(2*S.price i) - paid J σ (B.pos i)
  keep : ∀ i ∈ F, i ∉ J → Sealed (· ∈ reach B D i) y ∧ Holds (· ∈ reach B D i) x y X X₀
  shift : 128*m < S.live.card → Global.Shift m x y 0

theorem begin_run (q₀ : Start B D S x X n) (k : F ⊆ B.verts) :
    Current B D S F ∅ σ x x X X n m := by
  refine ⟨q₀.forest,?_,?_,?_,fun _ => Meter.Shift.refl _ _⟩
  · rw [zero]
    exact Ferry.Mobile.zero q₀.grid q₀.placed
  · intro i h
    simp [paid,q₀.price i h]
  intro i h _
  exact ⟨sealed q₀ (k h),fun _ _ => rfl,fun _ _ => rfl,fun _ _ _ _ => rfl,fun _ _ => rfl,
    fun _ _ _ _ => rfl⟩

end Convoy

end
end FastLDMI.Gliding
