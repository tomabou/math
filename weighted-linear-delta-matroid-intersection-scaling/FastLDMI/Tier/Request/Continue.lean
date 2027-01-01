import FastLDMI.Tier.Request.Pivot

/-! # Couple the actual masked picker to its traversal and trace -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Request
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

variable [DecidableEq K]
  {J₀ : Finset (Fin r.len)} {z₀ : Route.Locus policy j.events}



theorem continue_spec
    (h : Scale g₀ ε S₀ T₀ B₀ C₀ r.len N₀ H policy.threshold u' s')
    (d : Limit (Axes T I) policy H r.len)
    (a₁ : Normal policy.threshold Y All u₀)
    (s : DTree.Root.Proves pick a₀ b₀ r policy tax) (k : Local pick)
    (n : Known c Y) (y : Seat A c U p w P u₀.toBed M)
    (v : Cache P Y All u₀ M) (goal : want = true → Success y)
    (e : Stream.Output r policy u₀ Y a b x j l d₁) (o₁ : Focus.Sorted policy j.tape) :
    let z := continueAt a₀ b₀ r h.installation.pos g₀ policy H pick want U p w ⟨c,Y,u₀⟩
      (x,Dues.masked policy r u₀.B j)
    ∃ d r₀, Done A policy want U z.val.1 p w ⟨c,Y,u₀⟩ z.val.2 a b l d₁ ∧
      Trail.Report policy w want ⟨c,Y,u₀⟩ z.val.2 ∧
      Charge policy r.len a b l d₁ j.tape.length d r₀ (flips c.saved z.val.2.saved.saved) ∧
      z.time ≤ tax d (a-l) (b-d₁) + 32 + Dues.finish B₀ C₀ ε N₀ r.len j.tape.length
        d r₀ policy.threshold u' s' := by
  obtain ⟨z,q,m,o⟩ := Replay.coordinates e
  have u := m.trans (congrArg Route.roots q.symm)
  have g := s y v n goal e z q u o
  dsimp only at g
  rw [← k a₀ b₀ r want U ⟨c,Y,u₀⟩ x j policy] at g
  obtain ⟨f,r',i,h⟩ := pivot_spec a₀ b₀ h d a₁ g.2.1 o₁ g.1 n y v e q u o
  exact ⟨_,_,f,r',i,next_elapsed g.2.2 h⟩

end
end FastLDMI.Tier.Request
