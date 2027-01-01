import FastLDMI.Tier.Tail.Budget

/-! # Tail request semantics including cost and packet credit -/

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



theorem Ready.invoke (s : Ready cfg N₀ u' γ) (a : Actual A α y f)
    (v : Numeric.Valid A' α B y) (w : Funded cfg γ N₀ f)
    (e : H ≤ cfg.threshold) (g : want = true → ¬y.chart.stopped) :
    let x := query cfg α want H y f
    Service.Result A (toDepth cfg.threshold H) want y.chart.live x.val.1 y.chart.price
      (weight α y.marks) f x.val.2 γ N₀ cfg.threshold (Service.depth H)
        (potential cfg γ N₀ f) x.time ∧
    Trail.Report (toDepth cfg.threshold H) (weight α y.marks) want f x.val.2 := by
  obtain ⟨_,_,_,_,_,p⟩ := s.certified
  obtain ⟨_,_,h,t⟩ := a.forest
  have l : Tier.Request.Limit (Axes T I) (toDepth cfg.threshold H) H cfg.both.len :=
    ⟨rfl,e,(p.provision.partialOpen e).window⟩
  exact Tier.Request.metered p.provision l w.normal (p.prove _) s.local_pick
    a.available h t w.ledger.account (fun q => (Service.success h (a.exact.change v) a.projects).mpr (g q))

structure Opened (cfg : Solver T I K) (γ N : ℕ) (A : Mat (Axes T I) K) (α : I → ℤ)
    (y : Face T I K) (f : Snapshot T I K) (want : Bool) (H : ℕ)
    (u : Memory T I K) (cost : ℕ) : Prop where
  funded : Funded cfg γ N u.snap
  location : Location f.tree u.snap.tree
  semantics : ∃ t, u = next (display y f) t u.snap ∧ t ⊆ y.chart.live ∧
    (want = true → t.card = 2) ∧ (want = false → t = ∅) ∧
    Effect (toDepth cfg.threshold H) A f.saved y.chart.live t y.chart.price (weight α y.marks) u.snap
  carry : Trail.Report (toDepth cfg.threshold H) (weight α y.marks) want f u.snap
  deeper : want = false → Continuation (toDepth cfg.threshold H) f u.snap
  paid : cost+potential cfg γ N u.snap ≤ potential cfg γ N f +
    3*unit cfg γ N * (cfg.threshold*Dispatch.root H + flips f.saved.saved u.snap.saved.saved)

theorem Ready.opened (s : Ready cfg N₀ u' γ) (a : Actual A α y f)
    (v : Numeric.Valid A' α B y) (w : Funded cfg γ N₀ f)
    (e : H ≤ cfg.threshold) (g : want = true → ¬y.chart.stopped) :
    let q := openAt cfg α want H (display y f)
    Opened cfg γ N₀ A α y f want H q.val q.time := by
  obtain ⟨b,c⟩ := s.invoke a v w e g
  obtain ⟨l,d,k⟩ := b.expense
  dsimp only
  rw [open_val]
  refine ⟨⟨c.normal,l,d⟩,b.location,⟨_,rfl,b.scope,b.two,b.none,b.effect⟩,c,b.deeper,?_⟩
  have t := paid_open s H _ k
  rw [← value (f:=(query cfg α want H y f).val.2) d] at t
  exact (Nat.add_le_add_right (open_time ..) _).trans t

end
end FastLDMI.Tier.Tail
