import FastLDMI.Tier.Tail.Price

/-! # A mark update computes exactly the newly watched coordinates -/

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

theorem Restored.actual (e : Restored cfg γ N₀ loc A α y s C f g) (a : Actual A α y f)
    (r : Review cfg s y f C) : Actual A α (y.watch C) g :=
  ⟨a.exact.watch C,e.same.symm ▸ a.projects.watch r.visible,e.known,e.certified⟩

theorem flags {o t : Finset I} (h : ∀ i ∈ C, i ∈ o ↔ i ∈ t)
    (m : I → Mark) : audit m C o = audit m C t := by
  funext i
  by_cases y : i ∈ C
  · simp [audit,y,Chart.record,Bits.flag,h _ y]
  simp [audit,y]

theorem audit_watch (a : Actual A α y f) (r : Review cfg s y f C) :
    audit y.marks C f.saved.saved = (y.watch C).marks :=
  flags (fun i h => (a.projects.fixed i (r.visible h)).symm) _

def update (cfg : Solver T I K) (π : Pricer T I K) (α : I → ℤ)
    (s : ℕ) (o C : Finset I) (x : Memory T I K) := do
  let g ← π α s o C x
  let a ← ref x.active
  let p ← ref x.price
  let m ← ref x.marks
  let z ← ref g.saved
  let w ← ref z.saved
  let u ← Flux.revise cfg.right m C w
  ref (Memory.mk a p u g)

theorem update_val (cfg : Solver T I K) (π : Pricer T I K) (α : I → ℤ)
    (s : ℕ) (o C : Finset I) (x : Memory T I K) :
    let g := (π α s o C x).val
    (update cfg π α s o C x).val = Memory.mk x.active x.price (audit x.marks C g.saved.saved) g := by
  simp only [update,bind_val,ref_val,Flux.revise_val]

theorem update_time (cfg : Solver T I K) (π : Pricer T I K) (α : I → ℤ)
    (s : ℕ) (o C : Finset I) (x : Memory T I K) :
    (update cfg π α s o C x).time ≤ (π α s o C x).time + 64*(cfg.right.len+1) := by
  simp only [update,bind_val,bind_time,ref_val,ref_time]
  have := Flux.revise_time cfg.right x.marks C (π α s o C x).val.saved.saved
  omega

structure Updated (cfg : Solver T I K) (γ N : ℕ) (loc : Site T I K) (A : Mat (Axes T I) K)
    (α : I → ℤ) (y : Face T I K) (s : ℕ) (C : Finset I) (f : Snapshot T I K)
    (x : Memory T I K) : Prop where
  mounted : Mounted A α (y.watch C) x
  shown : x.marks = audit y.marks C f.saved.saved
  same : x.snap.saved = f.saved
  funded : Funded cfg γ N x.snap
  location : loc.accepts x.snap.tree
  spare : Spare s x.snap

theorem Repairs.applied (z : Repairs cfg π γ N₀ κ R₁ loc)
    (a : Actual A α y f) (w : Funded cfg γ N₀ f) (b : loc.accepts f.tree)
    (r : Eligible cfg s α o₀ y f C) (e : R₁*s ≤ cfg.threshold)
    (d : Clear f.bank All f.tree (R₁*s : ℕ)) :
    let x := update cfg π α s o₀ C (display y f)
    Updated cfg γ N₀ loc A α y s C f x.val ∧
      x.time+potential cfg γ N₀ x.val.snap ≤ potential cfg γ N₀ f +
        κ*(cfg.threshold*Dispatch.root (R₁*s) + flips o₀ f.saved.saved) + 64*(cfg.right.len+1) := by
  obtain ⟨p,t⟩ := z.priced a w b r e d
  dsimp only
  rw [update_val]
  have v := p.actual a r.toReview
  refine ⟨⟨⟨?_,v⟩,?_,p.same,p.funded,p.location,p.spare⟩,?_⟩
  · rw [p.same,show (display y f).marks = y.marks from rfl,audit_watch a r.toReview]
    rfl
  · rw [p.same]; rfl
  have k {x c u v e : ℕ} (a : x ≤ c+u) (b : c+v ≤ e) : x+v ≤ e+u := by omega
  exact k (update_time ..) t

end
end FastLDMI.Tier.Tail
