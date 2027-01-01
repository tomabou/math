import FastLDMI.Window.Ship.Width

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Gliding
open Polar Arbor Motion
noncomputable section
namespace Ship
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

def rate (γ ε : ℝ) (N : ℕ) := 20000000 * (Epoch.rate γ ε N + 1)

def unit (γ ε : ℝ) (N M : ℕ) := 2000000 * (Epoch.rate γ ε N + 1) * N * M

theorem small (a : m ≤ N) (s : N ≤ b^2) (p : 0 < N) :
    root m ≤ 2*b := by
  have q := Nat.sqrt_le m
  have r : m.sqrt ≤ b := by nlinarith
  have t : 0 < b := by nlinarith
  unfold root
  omega

theorem big (w : r+1 ≤ N) (h : N ≤ b^2) (k : r+1 ≤ d) :
    budget γ ε N r ≤ 2*Epoch.rate γ ε N*(r+1)*d*b := by
  have u := small w h (by omega)
  calc
    _ = Epoch.rate γ ε N * (r+1) * (r+1) * root (r+1) := by unfold budget;ring
    _ ≤ Epoch.rate γ ε N * (r+1) * d * (2*b) := by gcongr
    _ = _ := by ring

theorem amount (w : r+1 ≤ N) (h : N ≤ b^2) :
    tariff γ ε N r + 100 ≤ 10000*(Epoch.rate γ ε N+1)*N*b*(r+1) := by
  have a := big (γ:=γ) (ε:=ε) w h w
  have b₀ : 0 < b := by
    have t := root_pos (r+1)
    have k := small w h (by omega)
    omega
  have u := Nat.mul_le_mul_right (r+1) w
  have c := Nat.mul_le_mul_right (r+1) (Nat.le_mul_of_pos_right N b₀)
  have j := Nat.le_mul_of_pos_right (N*b) (Nat.succ_pos r)
  have k := Nat.le_mul_of_pos_right N b₀
  unfold tariff
  ring_nf at a u c j ⊢
  omega

theorem total (m : v₀.len+1 ≤ N) (u : w₀.len ≤ 2*N)
    (q₀ : Start B D S x X n) (k : F ⊆ B.verts) :
    (∑ i ∈ F, (Distance.size B D i+1)) ≤ 4*N := by
  have p := size_sum q₀.valid.shape q₀.grid.label k
  rw [sum_add_distrib,sum_const,smul_eq_mul,mul_one]
  have d₀ : Fintype.card (Axes T I) < N := by rw [←v₀.length_eq];omega
  have b₀ : F.card ≤ w₀.len := by
    have h : F ⊆ w₀.indices.toFinset := fun i _ => List.mem_toFinset.mpr (w₀.contains i)
    exact (card_le_card h).trans (by rw [List.toFinset_card_of_nodup w₀.nodup];rfl)
  omega

theorem covered (k : rate γ ε N ≤ κ)
    (p : 0 < N) (s : N ≤ b^2) :
    unit γ ε N b * (4*N) + 10000*N^2 ≤ κ*N*b*N := by
  have b₀ : 0 < b := by have := small (le_refl N) s p; have := root_pos N;omega
  refine le_trans ?_ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ k)))
  have t := Nat.le_mul_of_pos_right (N^2) b₀
  unfold rate unit
  ring_nf at t ⊢
  omega

end Ship

end
end FastLDMI.Gliding
