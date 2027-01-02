import NR15.Flag.ChimeOpen
import NR15.Root.MdLocalBook
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxRecDepth 5000
noncomputable section
namespace NR53.Wedge.Spin.Deferred.Nested.Cut.Chime
open NR53.Branched NR53.Branched.Refill NR53.Repair NR53.Repair.Actual
open NR53.Wedge NR53.Wedge.Spin NR53.Wedge.Spin.Deferred
open NR53.Wedge.Spin.Deferred.Ledger NR53.Wedge.Spin.Deferred.Ledger.Columns
open NR53.Phys NR53.Phys.Bands NR53.Front
open NR15.Root NR15.Root.Weave NR15.Root.Slice NR15.Root.Tidy
open Matrix Finset Skew Module
open scoped Classical
local notation "idx" => NR53.Wedge.Spin.Deferred.Nested.Cut.Lens.rank
variable {F : Type} [Field F] [DecidableEq F] {n k l o N H b M : ℕ}
  {π π₁ τ : Fin n → ℤ} {ρ θ : Fin n → Fin n} {χ : Fin n → Bool}
  {c d : Upper (Fin n)} {μ ν : Replace.Packet F} {f : Mem ℕ} {I : Finset ℕ}
  {m lit : Mem Bool} {i j : Fin n} {Z : Set (Fin n)} {z : Lens F} {r : Size}
  {Q : FamilyOut F (Fin n)} {A : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}

open NR15.Flag.Lobby NR53.Repair.Actual.Middle.Veil.Pinnacle.Express
open NR15.Root.Mid NR15.Root.Tilt Lens
variable [NeZero n] {ψ : Fin n → Bool} {w : Set (Fin n) → Bool → Prop}
  {a : ℕ} {r₀ : Option ℕ} {p₀ : Mem ℕ} {D : Postorder.Split.Table}
  {α β : Spin.Structure (Fin n)} {l₀ : ℤ}

open NR15.Root.Cargo
variable {g g' u v x y : Part F n} {R T : ℕ} {e : Fin n ≃ Fin n}

abbrev Journey (N H a : ℕ) (e : Fin n ≃ Fin n) (u v : Part F n) (R T : ℕ) :=
  NR15.Flag.Lobby.Passage N H a e u.shape u.owner u.chart u.bits
    v.shape v.owner v.chart v.bits R T

namespace Link
variable {values : Option ℕ → Fin n → ℕ}
    (p : Link N H u g x values) (q : Link N H u g' y values)
    (h : Journey N H a e g g' R T) (fix : ∀ i ∈ y.shape.hidden, e i = i)
include p q fix

theorem unmoved (i : Fin n) : i ∈ y.shape.hidden ↔ e i ∈ x.shape.hidden := by
  rw [← p.common q]
  exact ⟨fun a => (fix _ a).symm ▸ a,fun a => e.injective (fix _ a) ▸ a⟩

theorem addition (a : ℕ) (i : Fin n) :
    added y.bits (charged N H a y.bits ∅) y.shape y.owner i =
      added x.bits (charged N H a x.bits ∅) x.shape x.owner (e i) := by
  by_cases u : i ∈ y.shape.hidden
  · rw [fix _ u,p.plus q]
  rw [added_clear u,added_clear (mt (p.unmoved q fix i).mpr u)]

include h

theorem difference (m : i ∈ y.shape.hidden) :
    |(allowance y.chart i.val : ℤ) - (allowance x.chart i.val : ℤ)| ≤ T := by
  obtain ⟨l,β,s,t⟩ := NR15.Flag.Lobby.source (q.held m)
  obtain ⟨l',α,s',t',u⟩ := h.site _ _ s
  have a₁ : i ∈ α.zone := by
    rw [t'] at t
    change e i ∈ α.zone at t
    rwa [fix _ m] at t
  have hv := (u i t).1
  rw [fix _ m] at hv
  rw [q.cap _ _ s i t,p.cap _ _ s' i a₁]
  have := q.positive _ _ s
  have := p.positive _ _ s'
  rw [abs_le] at hv ⊢
  omega

theorem transport (same : ∀ k i, values (some k) (e i) = values (some k) i) :
    Journey N H a e x y 0 T := by
  refine ⟨p.unmoved q fix,?_,?_,?_⟩
  · intro l α s
    have z := (p.sites _ _).mpr ((q.sites _ _).mp s)
    refine ⟨l,α,z,?_,?_⟩
    · ext i
      change i ∈ α.zone ↔ e i ∈ α.zone
      exact ⟨fun u => (fix _ (s.below u)).symm ▸ u,
        fun u => by have h₀ := fix _ ((p.unmoved q fix i).mpr (z.below u));rwa [h₀] at u⟩
    intro i t
    rw [fix _ (s.below t),p.score _ _ z i t,q.score _ _ s i t]
    exact ⟨by rw [add_sub_add_left_eq_sub];exact p.difference q h fix (s.below t),rfl⟩
  · intro i t
    have m := (abs_le.mp (p.difference q h fix t)).2
    rw [fix _ t,max_eq_right (Nat.zero_le _)]
    omega
  intro k w i
  have j := h.due k w i
  unfold dues NR15.Flag.Lobby.ledger
  rw [p.total,q.total,p.addition q fix,same]
  omega

end Link

end NR53.Wedge.Spin.Deferred.Nested.Cut.Chime
