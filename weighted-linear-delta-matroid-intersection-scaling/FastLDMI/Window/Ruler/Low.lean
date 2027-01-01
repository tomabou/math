import FastLDMI.Window.Ruler.Ground

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Gliding
open Polar Arbor Motion
noncomputable section
namespace Ruler
open Tier (Book Bin Cache)
open Tier.Sectional (Closed)
open Conform Canopy Patch Transit
open MM (Result)
open Arms.Dag (steps)

open Distance Numeric Numeric.Dispatch Ferry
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

variable {α : I → ℤ} {y₀ : Numeric.Face T I K} {δ : T → ℤ} {p : I → Scaling.Mark}
    {κ k m r j₀ : ℕ} {q : W → Option ℕ} {bound : Option ℕ}
    {v₀ : W} {g : ℤ} {order : List W}
    {v : Axis (Axes T I)} {t₀ : Axis T} {w : Axis W} {i₀ : Axis I}
    {f : Tier.Install.Snapshot T I K} {z₀ : Zone} {data : LDMI.Check.Data T I}

variable {ask : ℕ → Result ℕ} {fuel j₁ : ℕ}

variable [DecidableEq K] {u₀ : ℕ}

open Tier.Panel (Actual)
open Numeric.Dynamic
variable {a' : W → ℕ}

theorem low_ok (a₀ : Flight.Fleet β ε γ) (seed : T)
    (h : Dimensions w i₀ t₀ v N) (g₀ : N ≤ data.M^2)
    (all : ∀ e, e ∈ order) (a : Numeric.Valid A α B y₀) (g : Actual A α y₀ f)
    (e : Global.Low data.M B D y₀ z₀ f) (p : Query data B y₀ F false z₀.cap)
    (y : B.Width y₀.chart F false (B.limit z₀.cap order) a')
    (u₀ : ℕ) (c₀ : rate γ ε N ≤ κ) :
    ∃ U' D' t, low w t₀ v seed β z₀
        (Global.scene B D (Tier.Panel.display y₀ f) α F,a') (U',D') t ∧
      Global.Ground (B.shorten a') D' (y₀.raise (B.prices a')) U' ∧
      Tier.Normal data.M f.bank All U' ∧
      (z₀.marked = true → Tier.Rewrite.Certified A f.saved y₀.chart.live
        (y₀.raise (B.prices a')).chart.price (Tier.weight α y₀.marks) f.bank U') ∧
      (z₀.marked = false → Tier.Panel.Ordinary (y₀.raise (B.prices a')) U') ∧
      ∀ i ∈ F, t ≤ κ*N*data.M*breadth data.M u₀ z₀ (a' i) := by
  obtain ⟨⟨i,hi⟩,_,d⟩ := independent p
  have f₁ := first_eq y i hi w.indices (w.contains i)
  have vn := h.len
  have s := exact_landing a₀ t₀ w v (by omega : v.len ≤ N) all a g e p y i hi
  rw [←f₁] at s
  obtain ⟨m,b⟩ := s
  have d₁ := refreshed w v seed p.ready.shape (y.legal all d) e.grid m.ground
  refine ⟨_,_,_,⟨rfl,rfl⟩,d₁,m.normal,fun _ => m.certified,fun k => m.ordinary (e.clean k),?_⟩
  intro j k
  rw [Pulse.invoke_time,←y.shared rfl i hi j k]
  refine le_trans ?_ (cover e.low g₀ (fun _ k => y.bound_cap hi k) u₀ κ)
  refine le_trans ?_ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ c₀))
  rw [←f₁]
  exact low_price _ h.len h.sites (first_time _ _ _) b
    (Global.Sweep.doubled_time w v seed a' D p.ready.shape (by omega : 0 < N)
      h.sites (by omega))


end Ruler

end
end FastLDMI.Gliding
