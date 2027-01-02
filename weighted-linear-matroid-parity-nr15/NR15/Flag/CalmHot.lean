import NR15.Flag.CalmKeep
import NR15.Flag.CalmRetain
import NR15.Flag.VirtualOverlay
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


open Matrix Module Skew Lens ReserveSplit.Registry
variable [NeZero n] {z : Lens F} {I : Finset ℕ} {r₀ : Size}
    {c d₀ : Upper (Fin n)} {θ : Fin n → Fin n} {π₀ π τ : Fin n → ℤ}
    {Q : FamilyOut F (Fin n)} {A : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
    {tickets : vertices I → Ticket F n}

theorem hot_order (s : Canopy.Sorted n μ)
    (w : Lens.Ready z r₀ c d₀ I θ π τ Q A)
    (u : loaded z r₀ c d₀ I θ π τ Q A tickets)
    (o : Overlay n μ z.tape π₀ π f I) : Canopy.Sorted n (z.activeTape r₀) := by
  unfold activeTape
  rw [w.agrees]
  refine keep_sorted (f:=f) s o.order.asc o.order.inside ?_ ?_ ?_ ?_
  · intro i b
    ext x
    change (z.tape.2.1.2 (f i)).2.2.2.2 x.val = true ↔ _
    rw [o.flags i b]
    rfl
  · intro i b t
    by_contra! v
    have m := o.selected i b v
    have y : z.rest r₀ i = true :=
      (w.dark_iff b).mpr ⟨⟨i,m⟩,mem_univ _,le_rfl,Nat.le_add_right _ _⟩
    exact Bool.noConfusion ((show (!(z.rest r₀ i)) = true from t).symm.trans
      (congrArg Bool.not y))
  · intro k b i a t x u₀ u₁
    have ne : z.rest r₀ i ≠ true := fun b => by
      change (!(z.rest r₀ i)) = true at t
      rw [b] at t;contradiction
    have p : z.rest r₀ k ≠ true := fun y =>
      Set.disjoint_left.mp ((w.retains u k b y (Set.empty_disjoint _)).2 i a ne) u₁ u₀
    change (!(z.rest r₀ k)) = true
    simp [p]
  intro i k
  obtain ⟨j,_,x⟩ := w.tape.taped.span.active i (Nat.zero_le _)
    (by rw [Nat.zero_add,← w.depth];exact k)
  exact ⟨j,x⟩

end NR15.Root.Cargo

