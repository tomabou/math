import NR15.Root.MdCarrier
import NR15.Blank.Passage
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
variable {g g' u v x y : Part F n} {credit : Option ℕ → Fin n → ℕ} {R T : ℕ}

abbrev Relation (N H a : ℕ) (u v : Part F n) (R T : ℕ) :=
  NR15.Flag.Lobby.Passage N H a (Equiv.refl _) u.shape u.owner u.chart u.bits
    v.shape v.owner v.chart v.bits R T

structure Link (N H : ℕ) (u g v : Part F n) (credit : Option ℕ → Fin n → ℕ) : Prop where
  clean : v.shape.Separate
  sites : ∀ l α, v.shape.Site l α ↔ u.shape.Site l α
  held : v.shape.hidden ⊆ g.shape.hidden
  positive : ∀ l α, g.shape.Site l α → 0 < l
  score : ∀ l α, v.shape.Site l α → ∀ i ∈ α.zone,
    sizeAt N H v.bits α.zone (v.owner i) = sizeAt N H u.bits α.zone (u.owner i)
  total : ∀ a i, amount n v.chart v.bits (charged N H a v.bits ∅) i =
    dues N H a g.chart g.bits g.shape g.owner i + credit (some a) i
  cap : ∀ l α, g.shape.Site l α → ∀ i ∈ α.zone,
    allowance v.chart i.val = allowance g.chart i.val + l.toNat + credit none i

namespace Link
variable (p : Link N H u g x credit) (q : Link N H u g' y credit)
include p q

theorem common : y.shape.hidden = x.shape.hidden := by
  ext i
  constructor
  · intro h
    obtain ⟨l,β,s,t⟩ := NR15.Flag.Lobby.source h
    exact ((p.sites _ _).mpr ((q.sites _ _).mp s)).below t
  intro h
  obtain ⟨l,β,s,t⟩ := NR15.Flag.Lobby.source h
  exact ((q.sites _ _).mpr ((p.sites _ _).mp s)).below t

theorem plus (a : ℕ) (i : Fin n) :
    added y.bits (charged N H a y.bits ∅) y.shape y.owner i =
      added x.bits (charged N H a x.bits ∅) x.shape x.owner i := by
  by_cases h : i ∈ y.shape.hidden
  · obtain ⟨l,β,s,t⟩ := NR15.Flag.Lobby.source h
    have z := (p.sites _ _).mpr ((q.sites _ _).mp s)
    rw [added_at p.clean z t,added_at q.clean s t]
    have k : charged N H a y.bits ∅ β.zone (y.bits (y.owner i)) ↔
        charged N H a x.bits ∅ β.zone (x.bits (x.owner i)) := by
      unfold charged
      rw [score_at,score_at,p.score _ _ z i t,q.score _ _ s i t]
    simp only [k]
  have ht : i ∉ x.shape.hidden := fun e => h ((p.common q).symm ▸ e)
  rw [added_clear ht,added_clear h]

variable (h : Relation N H a g g' R T)
include h

theorem drift (m : i ∈ y.shape.hidden) :
    |(allowance y.chart i.val : ℤ) - (allowance x.chart i.val : ℤ)| ≤ T := by
  obtain ⟨l,β,s,t⟩ := NR15.Flag.Lobby.source (q.held m)
  obtain ⟨l',α,s',t',u⟩ := h.site _ _ s
  have a₁ : i ∈ α.zone := by rw [t'] at t; exact t
  have hv := (u i t).1
  rw [Equiv.refl_apply] at hv
  rw [q.cap _ _ s i t,p.cap _ _ s' i a₁]
  have := q.positive _ _ s
  have := p.positive _ _ s'
  rw [abs_le] at hv ⊢
  omega

theorem close : Relation N H a x y 0 T := by
  refine ⟨fun i => by rw [p.common q];rfl,?_,?_,?_⟩
  · intro l α s
    have z := (p.sites _ _).mpr ((q.sites _ _).mp s)
    refine ⟨l,α,z,rfl,?_⟩
    intro i t
    rw [Equiv.refl_apply,p.score _ _ z i t,q.score _ _ s i t]
    exact ⟨by rw [add_sub_add_left_eq_sub];exact p.drift q h (s.below t),rfl⟩
  · intro i t
    have m := (abs_le.mp (p.drift q h t)).2
    rw [Equiv.refl_apply,max_eq_right (Nat.zero_le _)]
    omega
  intro k w i
  have j := h.due k w i
  rw [Equiv.refl_apply] at j
  unfold dues NR15.Flag.Lobby.ledger
  rw [Equiv.refl_apply,p.total,q.total,p.plus q]
  omega

end Link

end NR53.Wedge.Spin.Deferred.Nested.Cut.Chime
