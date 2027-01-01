import FastLDMI.Tier.Tail.Full

/-! # A full release restores clipped ordinary rows -/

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



theorem Ready.release (s : Ready cfg N₀ u' γ) (a : Actual A α y f)
    (v : Numeric.Valid A' α B y) (w : Ledger cfg γ N₀ f) (m₀ : ℕ) :
    (cfg.full α false (display y f)).Ensures
      (fun u => Full A α false y f u ∧ Normal m₀ u.snap.bank All u.snap.tree)
      (potential cfg γ N₀ f+70*unit cfg γ N₀*N₀) := by
  obtain ⟨_,_,_,_,_,p⟩ := s.certified
  have c := p.release a v w.account
  exact ⟨⟨c.1,s.ordinary a w m₀⟩,c.2⟩

theorem Ready.unmarked (s : Ready cfg N₀ u' γ) (a : Actual A α y f)
    (v : Numeric.Valid A' α B y) (n : Clean f) :
    ((DTree.Admission.clean cfg).single α (display y f)).Ensures
      (Panel.Unmarked A α y f) (257*unit cfg γ N₀*(cfg.threshold*(1+u'))) := by
  obtain ⟨_,_,_,_,_,p⟩ := s.certified
  exact p.single a v n

end
end FastLDMI.Tier.Tail
