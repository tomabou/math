import FastLDMI.Tier.Tail.Start

/-! # Paid enlargement and prior-depth paths for all earlier candidates -/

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



variable {s : ℕ} {x₀ x₁ : Progress T I K}

def Near (cfg : Solver T I K) (s : ℕ) (u : Snapshot T I K) (i : I) :=
  Flux.Readable (toDepth cfg.threshold s) (beginFrom u.tree u.bank) (inr (inl i))

structure Increased (cfg : Solver T I K) (γ N : ℕ) (A : Mat (Axes T I) K) (α : I → ℤ)
    (y : Face T I K) (f : Snapshot T I K) (s H : ℕ)
    (x₀ x₁ : Progress T I K) : Prop where
  state : Good cfg γ N A α y f x₁ H
  before : x₁.previous = x₀.bits
  stable : Extends f.saved.saved x₀.bits x₁.bits
  near : ∀ i ∈ candidate y.marks f.saved.saved x₀.bits, Near cfg s x₁.now.snap i

theorem expand_one (g : Ready cfg N₀ u' γ) (a : Actual A α y f)
    (v : Numeric.Valid A' α B y) (w : Good cfg γ N₀ A α y f x₀ s)
    (m : s ≤ H) (e : H ≤ cfg.threshold) :
    ∃ y', Shift y ∅ y' ∧
      Opened cfg γ N₀ A α y' x₀.now.snap false H
        (openAt cfg α false H x₀.now).val (openAt cfg α false H x₀.now).time := by
  obtain ⟨y',k,d,r⟩ := w.2.live a v
  have p := g.opened d (k.valid v) w.2.funded e (want:=false) (fun i => by contradiction)
  rw [← r] at p
  exact ⟨y',k,p⟩

theorem expanded (g : Ready cfg N₀ u' γ) (a : Actual A α y f)
    (v : Numeric.Valid A' α B y) (w : Good cfg γ N₀ A α y f x₀ s)
    (m : s ≤ H) (e : H ≤ cfg.threshold) :
    let p := stepAt cfg α (x₀,H)
    Increased cfg γ N₀ A α y f s H x₀ p.val.1 ∧
      p.val.2 = (candidate y.marks f.saved.saved p.val.1.bits).card ∧
      p.time+potential cfg γ N₀ p.val.1.now.snap ≤ potential cfg γ N₀ x₀.now.snap +
        4*unit cfg γ N₀*(cfg.threshold*Dispatch.root H + flips x₀.bits p.val.1.bits) := by
  obtain ⟨y',k,q⟩ := expand_one g a v w m e
  obtain ⟨t,b⟩ := w.2.grow m k q
  have n := congrArg Memory.marks t.shape
  dsimp only
  rw [step_val,report_val]
  refine ⟨⟨⟨w.1,t⟩,rfl,b,?_⟩,?_,g.spend H _ (step_time ..) le_rfl q.paid⟩
  · intro i h
    have u : i ∈ x₀.now.snap.saved.visible := w.2.data.observed
      (Flux.scope (want:=true) (base:=y.marks) h)
    exact q.carry.shallow (more m) _ (w.2.reading.proof i u)
  simp only [n,w.1]
  rfl

end
end FastLDMI.Tier.Tail
