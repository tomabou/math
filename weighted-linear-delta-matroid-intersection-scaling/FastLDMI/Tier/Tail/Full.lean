import FastLDMI.Tier.Tail.Call

/-! # Complete releases from a sparse panel -/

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



theorem Ready.complete (s : Ready cfg N₀ u' γ) (a : Actual A α y f)
    (w : Ledger cfg γ N₀ f) (m₀ : ℕ) :
    Normal m₀ (invocation cfg α false y f).val.2.bank All (invocation cfg α false y f).val.2.tree := by
  cases f with
  | mk c Y u =>
    obtain ⟨ε,S₀,T₀,C₀,D₀,p⟩ := s.certified
    obtain ⟨_,_,h,t⟩ := a.forest
    obtain ⟨i,j,k,_⟩ := w.account
    have s₀ : Service.Solves cfg.pick cfg.left cfg.right cfg.both (entire cfg.threshold)
        (DTree.Admission.tariff cfg C₀ D₀ ε N₀) := DTree.Root.Proves.solves (p.prove (entire cfg.threshold))
    exact Tier.Request.dense .dense p.provision.all.scale p.provision.all.window rfl s₀
      a.available h t k (want:=false) (fun e => by contradiction) m₀

theorem linked {m₀ : ℕ} {v : Finset T × Snapshot T I K}
    (h : u₁ = next (display y f) v.1 v.2) (w : Normal m₀ v.2.bank All v.2.tree) :
    Normal m₀ u₁.snap.bank All u₁.snap.tree := by
  rw [h]; exact w

theorem Ready.ordinary (s : Ready cfg N₀ u' γ) (a : Actual A α y f)
    (w : Ledger cfg γ N₀ f) (m₀ : ℕ) :
    let u := (cfg.full α false (display y f)).val
    Normal m₀ u.snap.bank All u.snap.tree :=
  linked (v:=(invocation cfg α false y f).val) (full_val ..) (s.complete a w m₀)

end
end FastLDMI.Tier.Tail
