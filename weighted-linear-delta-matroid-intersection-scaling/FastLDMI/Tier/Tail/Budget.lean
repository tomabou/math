import FastLDMI.Tier.Tail.Raw

/-! # A canonical proof-only potential for packet storage -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Tail
open Polar Arbor Sectional Numeric Scaling Traverse Pulse Rewrite Install Numeric.Dynamic Flux Service Panel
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

variable {a₀ : Axis T} {b₀ : Axis I} {pick : Picker T I K} {tax : Tariff}
  {l d₁ l₁ d₂ n c₁ c₂ k₀ : ℕ} {mode : Adapt.Mode} {y₀ : Snapshot T I K}

variable {A' R₀ : Mat (Axes T I) K} {β : I → ℤ}
  {γ h : ℕ} {r₀ : Record I}

variable {u₁ u₂ : Memory T I K} {cost paid : ℕ}

variable {cfg : Solver T I K} [DecidableEq K]



def Ledger (cfg : Solver T I K) (γ N : ℕ) (f : Snapshot T I K) :=
  ∃ l, Accounted cfg.threshold γ N cfg.threshold f.bank l

/-- The number is a potential in the proof, never a program input. -/
def potential (cfg : Solver T I K) (γ N : ℕ) (f : Snapshot T I K) : ℕ := by
  classical
  exact if v : Ledger cfg γ N f then Classical.choose v else 0

theorem Ledger.account (z : Ledger cfg γ N₀ f) :
    Accounted cfg.threshold γ N₀ cfg.threshold f.bank (potential cfg γ N₀ f) := by
  rw [potential,dif_pos z]
  exact Classical.choose_spec z

theorem value (z : Accounted cfg.threshold γ N₀ cfg.threshold f.bank l) :
    potential cfg γ N₀ f = l :=
  accounted_unique (Ledger.account ⟨_,z⟩) z

structure Funded (cfg : Solver T I K) (γ N : ℕ) (f : Snapshot T I K) : Prop where
  normal : Normal cfg.threshold f.bank All f.tree
  ledger : Ledger cfg γ N f

theorem Funded.clean (a : Clean f) (z : Normal cfg.threshold f.bank All f.tree) :
    Funded cfg γ N₀ f := ⟨z,0,a.credit ..⟩

theorem empty (cfg : Solver T I K) (γ N : ℕ) (a : Clean f) :
    potential cfg γ N f = 0 := value (a.credit ..)

open Numeric.Dispatch

theorem depth_bound (H : ℕ) : depth H ≤ 2*Dispatch.root H := by
  have a := root_pos H
  have b : Nat.sqrt (Dispatch.root H) ≤ Dispatch.root H := Nat.sqrt_le_self _
  unfold Service.depth
  change Nat.sqrt (Dispatch.root H)+1 ≤ 2*Dispatch.root H
  omega

theorem paid_open (s : Ready cfg N₀ u' γ) (H k : ℕ)
    (q : cost+l ≤ n+unit cfg γ N₀*(cfg.threshold*depth H+k)) :
    64*(cfg.left.len+cfg.right.len+1)+cost+l ≤
      n+3*unit cfg γ N₀*(cfg.threshold*Dispatch.root H+k) := by
  have p := s.space
  have a : 64*(cfg.left.len+cfg.right.len+1) ≤ unit cfg γ N₀ := by have := s.small; omega
  have b : cfg.threshold*depth H ≤ 2*(cfg.threshold*Dispatch.root H) :=
    (Nat.mul_le_mul_left _ (depth_bound H)).trans_eq (by ring)
  have e : 0 < cfg.threshold * Dispatch.root H :=
    Nat.mul_pos (by have := s.dimension.high; omega) (root_pos H)
  have u := Nat.mul_le_mul_left (unit cfg γ N₀)
    (show 1+(cfg.threshold*depth H+k) ≤ 3*(cfg.threshold*Dispatch.root H+k) by omega)
  rw [Nat.mul_add,Nat.mul_one,←Nat.mul_assoc _ 3,Nat.mul_comm _ 3] at u
  omega

end
end FastLDMI.Tier.Tail
