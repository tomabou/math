import FastLDMI.Tier.Tail.Progress

/-! # The first opening pays for its mask scan -/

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



variable {s H₀ d L₀ : ℕ} {x₀ x₁ : Progress T I K}

def Good (cfg : Solver T I K) (γ N : ℕ) (A : Mat (Axes T I) K) (α : I → ℤ)
    (y : Face T I K) (f : Snapshot T I K) (x : Progress T I K) (s : ℕ) :=
  x.first = f.saved.saved ∧ Chain cfg γ N A α y f s x.now

theorem Ready.spend (s : Ready cfg N₀ u' γ) (H x : ℕ)
    (e : cost ≤ 120*(cfg.right.len+1)+n) (g : 4*unit cfg γ N₀ ≤ paid)
    (t : n+l ≤ d+3*unit cfg γ N₀*(cfg.threshold*Dispatch.root H+x)) :
    cost+l ≤ d+paid*(cfg.threshold*Dispatch.root H+x) := by
  have r := s.space
  have q : 120*(cfg.right.len+1) ≤ unit cfg γ N₀ := by have := s.small; omega
  have p := Nat.mul_pos (show 0 < cfg.threshold by have := s.dimension.high; omega)
    (Dispatch.root_pos H)
  have j := Nat.le_mul_of_pos_right (unit cfg γ N₀)
    (show 0 < cfg.threshold*Dispatch.root H+x by omega)
  have y := Nat.mul_le_mul_right (cfg.threshold*Dispatch.root H+x) g
  rw [Nat.mul_assoc 3] at t
  rw [Nat.mul_assoc 4] at y
  omega

theorem started (s : Ready cfg N₀ u' γ) (a : Actual A α y f)
    (v : Numeric.Valid A' α B y) (w : Funded cfg γ N₀ f)
    (e : H ≤ cfg.threshold) (u : 4*unit cfg γ N₀ ≤ paid) :
    let p := startAt cfg α (display y f,H)
    Good cfg γ N₀ A α y f p.val.1 H ∧
      p.val.2 = (candidate y.marks f.saved.saved p.val.1.bits).card ∧
      p.time+potential cfg γ N₀ p.val.1.now.snap ≤ potential cfg γ N₀ f +
        paid*(cfg.threshold*Dispatch.root H + flips f.saved.saved p.val.1.bits) := by
  have b := s.opened a v w e (want:=false) (fun i => by contradiction)
  have m := b.chain
  have n := congrArg Memory.marks m.shape
  dsimp only
  rw [start_val,report_val]
  refine ⟨⟨rfl,m⟩,?_,s.spend H _ (start_time ..) u b.paid⟩
  simp only [n]
  rfl

end
end FastLDMI.Tier.Tail
