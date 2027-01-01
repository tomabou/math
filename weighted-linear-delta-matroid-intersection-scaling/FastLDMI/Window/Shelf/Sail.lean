import FastLDMI.Window.Shelf.Deck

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

variable [DecidableEq K]

def search (v : Axis U) (β : MM.Bank) (e : U → Axes T I) (g : Axes T I → U)
    (s : Finset U) (x : Store (Axes T I) K) (u : ℤ) :=
  Epoch.travel v β (g ∘ mate ∘ e) (fun _ => none) univ s 0 u
    (Dock.ice (g ∘ mate ∘ e) s (view e g x) u)

def budget (γ ε : ℝ) (N m : ℕ) := Epoch.rate γ ε N * (m+1)^2 * root (m+1)

structure ResultOf (B : Numeric.Tree T W) (D : MatrixD (Axes T I) W)
    (S : Chart T I K) (w : W) (x : Store (Axes T I) K)
    (X : Matrix (Axes T I) (Axes T I) K) (n : ℕ) (u : ℤ) (e : U → Axes T I)
    (g : Axes T I → U) (κ : ℕ) (o : Epoch.Output U K) : Prop where
  endpoint : Endpoint B S {w} u o.1
  action : ∃ A₀, Relief B D S w x X n o.1 (view g e o.2.1)
      (implant (· ∈ reach B D w) g A₀) ∧ Flight.Action A₀ κ o.2.2 ∧ IsUnit A₀.det

include q₀ k₀
theorem sail (h : Flight.Fleet β ε γ) (m : v.len ≤ N)
    (t : (twice B).Legal (wait w u.toNat)) (j : 0 ≤ u) :
    let o := search v β e g s x u
    ResultOf B D S w x X n u e g (budget γ ε N v.len) o.value ∧
      o.cost ≤ budget γ ε N v.len := by
  obtain ⟨H,d₀⟩ := deck q₀ k₀ j
  obtain ⟨r,z⟩ := Epoch.travel_ok h m d₀.1
  have b₀ : Epoch.rate γ ε N * (v.len+1)^2 * root (Epoch.stages v.len u) ≤
      budget γ ε N v.len := by
    exact Nat.mul_le_mul_left _ (Nat.succ_le_succ (Nat.le_sqrt.mpr
      ((Nat.sqrt_le _).trans (min_le_right ..))))
  obtain ⟨M,A₀,p,g₀⟩ := r.history
  have h₀ := legal_le t (wait_le (Int.toNat_le_toNat r.bound) w)
  have h₁ := relief q₀ k₀ p d₀ r.normal h₀
  refine ⟨⟨⟨p.nonneg,r.bound,?_,?_⟩,A₀,h₁,g₀.weaken ((Nat.sub_le ..).trans b₀),
    (Ferry.total p).2⟩,((Nat.le_add_right ..).trans z).trans b₀⟩
  · intro j₁ b h a
    rw [mem_singleton.mp b] at a
    exact safe q₀ k₀.loc h₀ h₁ a
  intro a
  obtain ⟨y,M₁,A₁,p₁,v₁⟩ := r.arrived.resolve_left a.ne
  exact ⟨_,mem_singleton_self _,failed q₀ k₀ p₁ (fresh q₀ k₀ p₁ d₀) v₁⟩

end Shelf

end
end FastLDMI.Gliding
