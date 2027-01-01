import FastLDMI.Window.Ruler.Attempt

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

open Pulse hiding steps

def broadcast (w : Axis W) (F : Finset W) (d : ℕ) :=
  tab w fun i => do
    let b ← bit F i
    test b (fun _ => ref d) (fun _ => ref 0)

theorem broadcast_ok (w : Axis W) (F : Finset W) (d : ℕ) :
    (broadcast w F d).val = duration F d ∧ (broadcast w F d).time ≤ 4+w.len*11 := by
  refine ⟨?_,?_⟩
  · funext i
    simp [broadcast,Pulse.tab_val,bit,test_val,duration]
  apply tab_le (n:=7)
  intro i
  simp only [bind_time,test_time,ref_time,ite_self,bit]
  omega

def compute (w : Axis W) (i₀ : Axis I) (t₀ : Axis T) (v : Axis (Axes T I))
    (β : MM.Bank) (B : Tree T W) (f : Tier.Install.Snapshot T I K)
    (t : Finset T) (α : I → ℤ) (p : I → Scaling.Mark) (δ : T → ℤ)
    (F : Finset W) (q : W → Option ℕ) :=
  let k := cap w i₀ t₀ F q α p δ
  let r := seek (attempt t₀ w v β B f t F) k.value v.len (v.len+1) 1
  let a := broadcast w F r.value
  (⟨a.val,k.cost+r.cost+a.time+steps [
      .read,.read,.read,.read,.read,.read,.read,.read,.read,.read,
      .read,.read,.read,.read,.read,.read,.read,.read,.read,.read,
      .read,.read,.read,.read,.read,.read,.read,.read,.read,.read,
      .read,.read,.read,.read,.read,.read,.read,.read,.read,.read,
      .read,.read,.read,.read,.read,.read,.read,.read,.add,.read,
      .read,.read,.read,.read,.read,.read,.read,.read,.read,.read,
      .read,.read,.read,.read,.read,.read,.read,.read,.read,.read,
      .read,.read,.read,.read,.read,.read,.read,.read,.write,.write]⟩ :
    Result (W → ℕ))

def rate (γ ε : ℝ) (N : ℕ) := 10000 * (Ferry.rate γ ε N + 20) * (Scaling.bits N + 2)

theorem cost {n w i t d b g : ℕ} (a : w ≤ 2*N) (e : i ≤ N) (p : t ≤ N) (m : n+1 ≤ N)
    (g₀ : g ≤ 64*(w+i+t+1))
    (b₀ : b ≤ 4+w*11) :
    g + fare (price γ ε N n) (rounds n) d + b + 80 + 40 ≤
      rate γ ε N * N^2 * root d := by
  have w₀ : rounds n + 1 ≤ Scaling.bits N + 2 := by
    unfold rounds Scaling.bits
    rw [Nat.log2_eq_log_two,Nat.log2_eq_log_two]
    have := Nat.log_mono_right (b:=2) m
    omega
  have h := root_pos d
  have h₁ := Nat.le_self_pow (show 2 ≠ 0 by omega) N
  have h₂ := Nat.le_mul_of_pos_right (N^2) h
  have h₃ := Nat.le_mul_of_pos_left (N^2 * root d) (show 0 < Scaling.bits N + 2 by omega)
  have r : fare (price γ ε N n) (rounds n) d ≤
      (Scaling.bits N + 2) * (2*(Ferry.rate γ ε N + 20) * N^2 * root d + 40) := by
    unfold fare price
    rw [← Nat.mul_assoc 2]
    gcongr
  have y : 1 ≤ N^2*root d := by omega
  apply le_trans (Nat.add_le_add_right (Nat.add_le_add_right
    (Nat.add_le_add_right (Nat.add_le_add_left r g) b) _) _)
  have z := Nat.mul_le_mul_left (Scaling.bits N+2) y
  unfold rate
  ring_nf at z h₃ ⊢
  omega

end Ruler

end
end FastLDMI.Gliding
