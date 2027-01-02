import NR15.Flag.CalmCrop
import NR15.Root.MdChill
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 750000
set_option maxRecDepth 4096
noncomputable section
namespace NR15.Root.Cargo
open NR53 NR53.Wedge NR53.Wedge.Spin NR53.Wedge.Spin.Deferred NR53.Wedge.Spin.Deferred.Nested
open NR53.Wedge.Spin.Deferred.Nested.Cut NR53.Wedge.Spin.Deferred.Ledger
open NR53.Branched NR53.Branched.Refill NR53.Repair.Actual
open NR15 NR15.Root NR15.Root.Cargo NR15.Root.Mid NR15.Root.Slice
open Finset
variable {F : Type} [Field F] [DecidableEq F] {n p r d N H a b M m t B v x : ℕ}
  {μ ν : Replace.Packet F} {lit : Mem Bool} {f : ℕ → ℕ}


open Matrix Module Skew Lens
variable [NeZero n] {z : Lens F} {I : Finset ℕ} {r₀ : Size}
    {c d₀ : Upper (Fin n)} {θ : Fin n → Fin n} {π τ : Fin n → ℤ}
    {Q : FamilyOut F (Fin n)} {A : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
    {tickets : vertices I → Ticket F n}

theorem LightOrder.retain (s : LightOrder n z.tape z.bits N H a)
    (w : Lens.Ready z r₀ c d₀ I θ π τ Q A)
    (u : loaded z r₀ c d₀ I θ π τ Q A tickets) :
    LightOrder n (z.coldTape r₀) z.bits N H a := by
  have bl (i : ℕ) (h : i < z.tape.1) : i < 0+d₀.nodes := by
    rw [Nat.zero_add,← w.depth]
    exact h
  unfold coldTape
  rw [w.agrees]
  apply s.crop
  · intro i k
    obtain ⟨j,_,x⟩ := w.tape.taped.span.active i (Nat.zero_le _) (bl _ k)
    exact ⟨j,x⟩
  · intro i j y k x a b
    exact (w.tape.taped.span.nested i j (Nat.zero_le _) y (bl _ k)).resolve_right
      (fun q => q x a b)
  intro j k y i l x a b
  by_contra q
  exact Set.disjoint_left.mp ((w.retains u j k y (Set.empty_disjoint _)).2 i l q) b a

end NR15.Root.Cargo

