import FastLDMI.Tier.Tail.Credit

/-! # Settlement for an immediate pivot including its mark update -/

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

structure Step (cfg : Solver T I K) (γ N : ℕ) (loc : Site T I K) (A : Mat (Axes T I) K)
    (α : I → ℤ) (y : Face T I K) (u : Memory T I K) : Prop where
  state : ∃ y', Mounted A α y' u ∧ y.Consume true y'
  funded : Funded cfg γ N u.snap
  place : loc.accepts u.snap.tree

theorem Direct.marked (d : Direct cfg A α y f y' u₁)
    (z : Updated cfg γ N₀ loc A α y' 0 (directMask y f u₁.snap) u₁.snap u₂) :
    Step cfg γ N₀ loc A α y u₂ ∧
      Observation y.marks u₂.marks f.saved.saved u₂.snap.saved.saved u₂.snap.saved.saved := by
  refine ⟨⟨⟨_,z.mounted,d.move⟩,z.funded,z.location⟩,?_⟩
  rw [z.same,z.shown,d.same]
  exact Flux.observation (fun _ _ => rfl)

theorem Immediate (s : Ready cfg N₀ u' γ) (p : Repairs cfg π γ N₀ κ R₁ loc)
    (d : Direct cfg A α y f y' u₁)
    (w : Funded cfg γ N₀ u₁.snap) (l : loc.accepts u₁.snap.tree) :
    let z := charge cfg π α (display y f) u₁
    Step cfg γ N₀ loc A α y z.val ∧
      Observation y.marks z.val.marks f.saved.saved z.val.snap.saved.saved z.val.snap.saved.saved ∧
      z.val.snap.saved = u₁.snap.saved ∧
      z.time+potential cfg γ N₀ z.val.snap ≤ potential cfg γ N₀ u₁.snap +
        κ*(cfg.threshold+flips f.saved.saved u₁.snap.saved.saved)+112*(cfg.right.len+1) := by
  have h := p.applied d.actual w l d.valid (by simp) (by simpa using d.clear)
  rw [← d.state] at h
  obtain ⟨e,t⟩ := h
  obtain ⟨a,b⟩ := d.marked e
  dsimp only
  rw [charge_val]
  refine ⟨a,b,e.same,?_⟩
  have q := charge_time cfg π α y f u₁
  simp only [Nat.mul_zero,Dispatch.root,Nat.sqrt_zero,Nat.zero_add,Nat.mul_one] at t
  have aux {x y u z a b r : ℕ} (d : x ≤ 48*(r+1)+y) (t : y+u ≤ z+a+64*(r+1))
      (k : a ≤ b) : x+u ≤ z+b+112*(r+1) := by omega
  exact aux q t le_rfl

end
end FastLDMI.Tier.Tail
