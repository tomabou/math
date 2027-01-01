import FastLDMI.Tier.Tail.Call

/-! # Data preserved through a sequence of no-consumption openings -/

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



variable {s : ℕ} {y₁ : Face T I K}

theorem compose (p : Location u₀ u) {v : Store (Axes T I) K} (q : Location u v) :
    Location u₀ v :=
  ⟨fun i j => (q.1 i j).trans (p.1 i j),fun g d t => q.2 (p.2 g d t) d t⟩

theorem shown (g : Shift y ∅ y') (f : Snapshot T I K) : display y' f = display y f := by
  rw [←g.shown f f,next_empty]
  rfl

theorem Opened.empty (e : Opened cfg γ N₀ A α y f false H u₁ cost) :
    u₁ = display y u₁.snap ∧
      Effect (toDepth cfg.threshold H) A f.saved y.chart.live ∅ y.chart.price (weight α y.marks)
        u₁.snap := by
  obtain ⟨t,p,_,_,n,g⟩ := e.semantics
  rw [n rfl,next_empty] at p
  exact ⟨p,n rfl ▸ g⟩

structure Chain (cfg : Solver T I K) (γ N : ℕ) (A : Mat (Axes T I) K) (α : I → ℤ)
    (y : Face T I K) (f : Snapshot T I K) (H : ℕ) (u : Memory T I K) : Prop where
  shape : u = display y u.snap
  funded : Funded cfg γ N u.snap
  location : Location f.tree u.snap.tree
  data : Flux.Data A f.saved y α ∅ u.snap
  reading : Reached (toDepth cfg.threshold H) u.snap
  clear : Clear u.snap.bank All u.snap.tree H
  tag : Trail.Saved cfg.threshold (weight α y.marks) f.saved.saved u.snap

theorem clear (H : ℕ)
    (e : Effect (toDepth cfg.threshold H) A c U t p w f) : Clear f.bank All f.tree H := by
  apply e.clear
  intro s v
  exact (Option.some.inj v).le

theorem Opened.chain (e : Opened cfg γ N₀ A α y f false H u₁ cost) :
    Chain cfg γ N₀ A α y f H u₁ := by
  obtain ⟨p,g⟩ := e.empty
  exact ⟨p,e.funded,e.location,g.data,g.reading,clear H g,e.carry.changes.first g.observed⟩

theorem Chain.live (e : Chain cfg γ N₀ A α y f H u₁)
    (a : Actual A α y f) (v : Numeric.Valid A' α B y) :
    ∃ y', Shift y ∅ y' ∧ Actual A α y' u₁.snap ∧ u₁ = display y' u₁.snap := by
  obtain ⟨R,d,b,h⟩ := Record.lift a.projects (a.exact.change v) (empty_subset _)
    e.data.value e.data.available
  have m : Shift y ∅ (y.pivot R ∅ d) := ⟨_,_,b,rfl⟩
  exact ⟨_,m,⟨a.exact.step b,h,e.reading.free,m.certify e.data.certified⟩,
    e.shape.trans (shown m _).symm⟩

theorem Chain.grow (e : Chain cfg γ N₀ A α y f s u₁) (d : s ≤ H)
    (m : Shift y ∅ y') (g : Opened cfg γ N₀ A α y' u₁.snap false H u₂ cost) :
    Chain cfg γ N₀ A α y f H u₂ ∧ Extends f.saved.saved u₁.snap.saved.saved u₂.snap.saved.saved := by
  obtain ⟨p,r⟩ := g.empty
  obtain ⟨u,t⟩ := g.deeper rfl e.reading (more d)
  have k : Effect (toDepth cfg.threshold H) A u₁.snap.saved y.chart.live ∅ y.chart.price
      (weight α y.marks) u₂.snap := by
    have v := shown m f
    rw [←show y'.chart.live = y.chart.live from congrArg Memory.active v,
      ←show y'.chart.price = y.chart.price from congrArg Memory.price v,←m.marks]
    exact r
  have r := e.data.then_open k u
  have m₀ := g.carry.changes
  rw [m.marks] at m₀
  exact ⟨⟨p.trans (shown m _),g.funded,compose e.location g.location,
    r,k.reading,Tail.clear H k,m₀ _ e.tag (fun h => by contradiction) r.observed⟩,t _ e.data.observed⟩

end
end FastLDMI.Tier.Tail
