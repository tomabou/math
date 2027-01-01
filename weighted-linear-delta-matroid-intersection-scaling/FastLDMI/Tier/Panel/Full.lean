import FastLDMI.Tier.Panel.Decision

/-! # Emptying the directory gives an ordinary chart at the resulting origin -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Panel
open Polar Arbor Sectional Numeric Scaling Traverse Pulse Rewrite Install Numeric.Dynamic Flux Service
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

structure Full (A : Mat (Axes T I) K) (α : I → ℤ) (want : Bool)
    (y : Face T I K) (f : Install.Snapshot T I K) (u : Memory T I K) : Prop where
  empty : Clean u.snap
  location : Location f.tree u.snap.tree
  numerical : ∃ y', Mounted A α y' u ∧
    (want = false → y.Open false y') ∧ (want = true → y.Consume false y')

theorem full (a : Actual A α y f) (v : Numeric.Valid A' α B y)
    (e : Service.Done A (entire cfg.threshold) want y.chart.live
      (invocation cfg α want y f).val.1 y.chart.price (weight α y.marks)
      f (invocation cfg α want y f).val.2 n b l d₁) :
    Full A α want y f (cfg.full α want (display y f)).val := by
  obtain ⟨s,h,z,w⟩ := e.effect
  obtain ⟨y',u,x⟩ := pivot v a w s
  rw [full_val,u.shown]
  exact ⟨w.empty rfl,e.location,y',⟨rfl,x⟩,
    fun p => u.identity (z p),fun p => u.consumed (h p)⟩

theorem successful (s : Correct cfg N₀ u' γ) (a : Actual A α y f)
    (v : Numeric.Valid A' α B y) (n : Clean f) (z : ¬y.chart.stopped) :
    (cfg.full α true (display y f)).Ensures (Full A α true y f)
      (64*(cfg.left.len+cfg.right.len+1) + fee γ N₀ cfg.threshold * (cfg.threshold*u')) := by
  obtain ⟨_,_,_,_,_,_,g,m,t⟩ := s.tariffs
  obtain ⟨P,M,j,k⟩ := a.forest
  have o := (success j (a.exact.change v) a.projects).mpr z
  obtain ⟨l,d,r₀,i,f₀,u,e,p⟩ := Service.run_spec .dense g.all.scale g.all.window
    m a.available j k (Inventory.Account.free (show EmptyOn f.bank All from n))
      (want:=true) (fun _ => o)
  have h : f₀ = 0 := by have := e.edges; omega
  rw [h,Nat.zero_sub,Nat.zero_sub] at p
  have y₀ := bound g.rates g.all.fit e.steps t i e.support
  exact ⟨full a v u,(full_time ..).trans (Nat.add_le_add_left (p.trans y₀) _)⟩


end
end FastLDMI.Tier.Panel
