import FastLDMI.Tier.Tail.Consume

/-! # Debit a successful marked consume against the flipped support -/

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



variable {π : Pricer T I K} {loc : Site T I K} {κ s R₁ : ℕ}
  {x₀ x₁ : Progress T I K}

def reserve (cfg : Solver T I K) (γ N κ : ℕ) (x : Memory T I K) :=
  wallet (3*κ) (potential cfg γ N x.snap) x.marks x.snap.saved.saved

theorem Ready.counters (g : Ready cfg N₀ u' γ)
    (h : a ≤ 6 + γ*N₀^2) :
    a + 4 + 112*(cfg.right.len+1) ≤ 257*unit cfg γ N₀*cfg.threshold := by
  have := g.overhead
  have := g.space
  omega

theorem Ready.spare (g : Ready cfg N₀ u' γ) (q : 300*unit cfg γ N₀ ≤ κ)
    (h : a ≤ 6 + γ*N₀^2) (b : ℕ) :
    a + 4 + 112*(cfg.right.len+1) + 3*unit cfg γ N₀*(cfg.threshold+b) ≤
      κ*(cfg.threshold+b) := by
  have t := (g.counters h).trans (Nat.mul_le_mul_left (257*unit cfg γ N₀)
    (Nat.le_add_right cfg.threshold b))
  have p := Nat.mul_le_mul_right (cfg.threshold+b) q
  rw [Nat.mul_assoc 300] at p
  rw [Nat.mul_assoc 257] at t
  rw [Nat.mul_assoc 3]
  omega

theorem Ready.bill (g : Ready cfg N₀ u' γ) (q : 300*unit cfg γ N₀ ≤ κ)
    {h x y U V W : ℕ}
    (h₀ : a ≤ 6 + γ*N₀^2) (v : h ≤ x)
    (o : cost+V ≤ U+3*unit cfg γ N₀*(cfg.threshold+x))
    (j : y+W ≤ V+κ*(cfg.threshold+h)+112*(cfg.right.len+1)) :
    a+1+(2+(cost+1+y))+W ≤ U+3*κ*(cfg.threshold+x) := by
  have t := g.spare q h₀ x
  have l := Nat.mul_le_mul_left κ (Nat.add_le_add_left v cfg.threshold)
  rw [Nat.mul_assoc 3]
  omega

theorem cap (y : Face T I K) (f g : Snapshot T I K) :
    (directMask y f g).card ≤ flips f.saved.saved g.saved.saved := by
  rw [flips_eq]
  exact card_le_card direct_sub

theorem open_cost {h m n L : ℕ} (e : h = 0)
    (u : L ≤ n+m*(s*Dispatch.root h+l)) :
    L ≤ n+m*(s+l) := by
  simpa [e,Dispatch.root] using u

end
end FastLDMI.Tier.Tail
