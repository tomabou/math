import NR15.Port.Ports

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Port


open NR53 NR53.Branched NR53.Branched.UpperFile NR53.Branched.Refill
open NR53.Phys NR53.Wedge Spin Spin.Deferred Spin.Deferred.Nested Wedge.Recover
open NR15.Root.Solo NR15.Root.Pivot NR15.Root.Mid NR53.Phase
open NR15.Tier.Study (span radius)
open NR15.Digit NR15.Flag Finset
open scoped Classical symmDiff
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {δ : ℝ}
  {t : Stage F} {x : Digit.Frame F} {X : t.Snapshot} {n p h m d j k b N H : ℕ}

open NR53.Branched.Restart NR53.Branched.Restitch NR53.Skew
open NR53.Postorder NR53.Postorder.Split NR53.Wedge.Spin.Crop
variable {f g : Refill.File F} {a : Fin m ↪ Fin n} {i j₀ : Fin m}
  {c : Upper (Fin n)} {P Q : FamilyOut F (Fin n)}
  {A₀ A₁ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {G K : Form F (Fin n → F)} {s : Fin n → Bool} {π τ χ : Fin n → ℤ}
  {r ρ : Fin n → Fin n} {κ : Replace.Packet F}
  {Z : Set (Fin n)} {z : Shelf F}

theorem sieve {v : Bool} {o : ℕ}
    (u : Upper.Kept (orderTag n κ).Known v o c ρ π τ χ Q A₀)
    (e : Entire c) :
    c.full.nodes = c.nodes ∧ Spin.Kept (orderTag n κ).Known v o c.full π τ χ Q A₀ ∧
      (∀ σ, c.uniform σ → c.full.uniform σ) := by
  induction u with
  | real z => exact ⟨rfl,z,fun _ => id⟩
  | cut _ j => exact (e _ j).elim
  | merge _ _ d a b =>
    obtain ⟨u,f,x⟩ := a (fun _ h => e _ (.inl h))
    obtain ⟨v,g,y⟩ := b (fun _ h => e _ (.inr h))
    exact ⟨congrArg₂ Nat.add u v,.merge f (u.symm ▸ g) d,fun _ ⟨l,r⟩ => ⟨x _ l,y _ r⟩⟩
  | raise _ a b c d e₀ f g h i l y =>
    obtain ⟨u,v,x⟩ := y e
    exact ⟨congrArg (·+1) u,.raise v a b c d e₀ f g h i (u.symm ▸ l),x⟩
  | adjust _ t g y =>
    obtain ⟨u,v,x⟩ := y e
    exact ⟨u,.adjust v t (fun i w => ⟨(g i w).1,(g i w).2.1,(g i w).2.2.1⟩),
      x⟩


end NR15.Port
