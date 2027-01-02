import NR15.Flag.StrokeWalk
import NR15.Tier.ThJournal

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Lobby
open NR53 Finset Skew Skew.Hubs Wedge Phys Front
open NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Middle Veil Veil.Release
open NR53.Branched NR53.Branched.Refill NR53.Branched.Restart
open NR53.Wedge.Spin NR53.Wedge.Spin.Deferred NR53.Wedge.Spin.Deferred.Nested
open Phys.Reader
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {r p n h k : ℕ} {A : Mat F r p}
    {w : Fin p → ℤ} {J K : Selection p} {S S₀ T : Selection r}
    {L : Prices r h} {a : Layout p S n} {e : Reprice.Task (Ordinary.Name p S₀) n}
    {s : S ⊆ S₀} {c d : Upper (Fin n)} {α β : Spin.Structure (Fin n)}
    {f ρ φ : Fin n → Fin n} {π q τ σ η : Fin n → ℤ}
    {Q : FamilyOut F (Fin n)}
    {E A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
    {δ l l' : ℤ} {j i : Fin n} {P : Set (Fin n)}

def menu (a : Layout p S n) (c : Upper (Fin n)) (π q σ : Fin n → ℤ) : Menu n where
  pair j i := mates a j i ∧ σ j = σ i ∧ (π i + π j) % 2 = 0 ∧
    j ∉ c.hidden ∧ i ∉ c.hidden
  cut j k α := ∃ l, c.Site l α ∧ k = l + (q j - π j)

def Room (c : Upper (Fin n)) (f : Fin n → Fin n) (π q : Fin n → ℤ) :=
  ∀ l α, c.Site l α → ∀ j ∈ α.zone, 0 < l + (q (f j) - π (f j))

theorem unique (h : c.Separate) (u : c.Site l α) (v : c.Site l' β)
    (x : i ∈ α.zone) (y : i ∈ β.zone) : l = l' ∧ α = β := by
  induction c with
  | real => exact False.elim u
  | cut =>
    obtain ⟨rfl,rfl⟩ := u
    exact v
  | rise _ _ e => exact e h u v
  | merge _ _ p q =>
    rcases u with u|u <;> rcases v with v|v
    · exact p h.1 u v
    · exact (Set.disjoint_left.mp h.2.2 (u.zone x) (v.zone y)).elim
    · exact (Set.disjoint_left.mp h.2.2 (v.zone y) (u.zone x)).elim
    exact q h.2.1 u v

theorem source (h : j ∈ c.hidden) : ∃ l α, c.Site l α ∧ j ∈ α.zone := by
  induction c with
  | real => exact False.elim h
  | cut l α => exact ⟨l,α,⟨rfl,rfl⟩,h⟩
  | merge _ _ a b =>
    rcases h with h|h
    · obtain ⟨l,α,r,u⟩ := a h
      exact ⟨l,α,.inl r,u⟩
    obtain ⟨l,α,r,u⟩ := b h
    exact ⟨l,α,.inr r,u⟩
  | rise _ _ a => exact a h

theorem named (h : Labels f ρ c) (u : c.Site l α) (e : i ∈ α.zone) :
    f i = ρ i ∧ part f (f i) = α.zone := by
  induction c with
  | real => exact False.elim u
  | cut =>
    obtain ⟨_,rfl⟩ := u
    exact ⟨(h _ e).1,Set.ext fun j => ((h _ e).2 j).symm⟩
  | merge _ _ a b => exact u.elim (a h.1) (b h.2)
  | rise _ _ a => exact a h u

theorem pin {r₀ : Bool} (b : Upper.Build r₀ c ρ π τ σ Q A₀) (u : c.Site l α) :
    ∃ j ∈ α.zone, ∀ i ∈ α.zone, ρ i = j := by
  revert u
  induction b with
    | real => exact fun h => False.elim h
    | cut _ a b =>
      intro e
      obtain ⟨_,rfl⟩ := e
      exact ⟨_,a,b⟩
    | merge _ _ _ i j => exact fun h => h.elim i j
    | raise _ _ _ _ _ _ _ _ _ i => exact i
    | adjust _ _ q i =>
      intro h
      obtain ⟨j,r,s⟩ := i h
      exact ⟨j,r,fun _ m => (q _ (h.zone m)).2.2.2.symm.trans (s _ m)⟩

theorem unit_pair (h : α.Pairs (localName f)) (r : α.Pairs (mates a))
    (u : α.uniform σ) (t : α.EvenFees π) (b : j ∈ α.zone) (g : f j = j) :
    ∃ i ∈ α.zone, i ≠ j ∧ part f j = {j,i} ∧
      mates a j i ∧ σ j = σ i ∧ (π i + π j) % 2 = 0 := by
  induction α with
  | void => exact False.elim b
  | pair y i =>
    have m : j = y := by
      rcases (show j = y ∨ j = i from b) with b|b
      · exact b
      exact g.symm.trans (b.symm ▸ h.2.1)
    subst y
    have l : i ≠ j := by
      intro e
      obtain ⟨k,z,d,v⟩ := r
      have p := a.pair (d.symm.trans (e.symm.trans v))
      cases z <;> cases p
    refine ⟨i,.inr rfl,l,?_,r,u,t⟩
    ext k
    exact ⟨h.2.2 k,fun v => by
      rcases (show k = j ∨ k = i from v) with rfl|rfl
      · exact h.1
      exact h.2.1⟩
  | merge _ _ e w =>
    rcases b with b|b
    · obtain ⟨i,q,d⟩ := e h.1 r.1 u.1 t.1 b
      exact ⟨i,.inl q,d⟩
    obtain ⟨i,q,d⟩ := w h.2 r.2 u.2 t.2 b
    exact ⟨i,.inr q,d⟩
  | stretchBy _ _ e => exact e h r u t b

end NR15.Flag.Lobby
