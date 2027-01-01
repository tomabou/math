import FastLDMI.Tier.Tail.Observed

/-! # Combine support credit and packet credit in the successful branch -/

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

def Settled (cfg : Solver T I K) (γ N κ : ℕ) (loc : Site T I K) (A : Mat (Axes T I) K)
    (α : I → ℤ) (y : Face T I K) (f : Snapshot T I K) (u : Memory T I K) (c : ℕ) :=
  Step cfg γ N loc A α y u ∧
    c+reserve cfg γ N κ u ≤ reserve cfg γ N κ (display y f) +
      6*(3*κ)*(cfg.threshold+changed y.marks u.marks)

theorem Opened.settled (g : Ready cfg N₀ u' γ) (p : Repairs cfg π γ N₀ κ R₁ loc)
    (a : Actual A α y f) (v : Numeric.Valid A' α B y)
    (b : loc.accepts f.tree) (e : Opened cfg γ N₀ A α y f true 0 u₁ cost)
    (t : n ≤ 6+γ*N₀^2) :
    let q := charge cfg π α (display y f) u₁
    Settled cfg γ N₀ κ loc A α y f q.val (n+1+(2+(cost+1+q.time))) := by
  obtain ⟨y',d⟩ := e.direct a v
  obtain ⟨u,h,z,c⟩ := Immediate g p d e.funded (loc.keep e.location b)
  have o := open_cost (h:=0) rfl e.paid
  have w := g.bill p.enough t le_rfl o c
  rw [← z] at w
  have k : 0 < cfg.threshold := by have := g.dimension.high; omega
  exact ⟨u,h.consume k w⟩

theorem successful (g : Ready cfg N₀ u' γ) (p : Repairs cfg π γ N₀ κ R₁ loc)
    (a : Actual A α y f) (v : Numeric.Valid A' α B y)
    (b : loc.accepts f.tree) (w : Funded cfg γ N₀ f)
    (h : (cfg.ask (display y f)).val = true) :
    let q := consume cfg π α (display y f)
    Settled cfg γ N₀ κ loc A α y f q.val q.time := by
  have d := g.check a v
  have e := g.opened a v w (H:=0) (Nat.zero_le _) (want:=true) (fun _ => d.1.mp h)
  have z := e.settled g p a v b d.2
  obtain ⟨x,t⟩ := positive cfg π α _ h
  dsimp only
  rw [x,t]
  exact z

end
end FastLDMI.Tier.Tail
