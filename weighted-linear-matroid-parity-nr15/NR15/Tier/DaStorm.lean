import NR15.Tier.CzStorm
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

open NR53.Branched.Rescan.Period NR53.Branched.Rescan.Period.Bound
open NR53.Wedge.Recover NR53.Wedge.Spin.Deferred.Ledger
variable [NeZero n] {U H : Type} [Fintype U] [Fintype H] {D : Family F (Fin n) U} {R : Hubs D H}
    {Y : H → FamilyOut F (Fin n)} {x y : Cabinet F} {v : Grid F}
    {B K₀ : Matrix (Fin n) (Fin n) F}
    {M₀ : (Fin n → F) →ₗ[F] (Fin n → F)}
    {G : Wedge.Form F (Fin n → F)} {m : Menu n}


variable {κ : Replace.Packet F} {M₁ : ℕ} 
    {Y' : Grid F} {X : Depot F} {b : Mem ℕ} {g : Mem Bool}
    {K₁ : Matrix (Fin n) (Fin n) F} {M₁' : (Fin n → F) →ₗ[F] (Fin n → F)}

open NR53.Front.Look
variable {rows : ℕ}


open NR53.Wedge.Spin.Deferred.Mixed
variable {μ : Fin n → Fin n} {V₀ : Grid F} {names : Mem ℕ} {virtual : Mem Bool}
    {P₀ P₁ P₂ : FamilyOut F (Fin n)}
    {A₁ A₂ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
    {ζ : Upper (Fin n)} {N : Wedge.Form F (Fin n → F)}

open NR15.Root.Weave NR53.Wedge.Spin.Fold

open NR15.Root NR15.Root.Needles NR53.Postorder.Split


open NR15.Watch NR53.Branched.Reduce.Peel NR53.Repair.Actual.Middle.Veil.Prefixes
variable {ν : Fin n → Prop} {χ : Fin n → Bool}
    {M N₀ H₀ t₀ b₀ : ℕ} {D₀ : Postorder.Split.Table}


open Nested.Cut
variable {lit : Mem Bool} {a₀ W : ℕ} {w₀ : Set (Fin n) → Prop}
open Pinnacle.Express Pinnacle.Express.Arc
variable {rel : Fin n → Fin n → Prop} {Δ : Set (Fin n)} {gate : Set (Fin n) → Prop}

open NR15.Tier.Track Postorder Branched.Restitch NR15.Root.Mid
open Postorder.Split Postorder.Split.Pages Postorder.Split.Pages.Compressed
open Branched.UpperFile Contacts.Remap
variable {κ₁ : Replace.Packet F} {T₀ T₁ : ℕ}

structure Clocked (c ζ : Upper (Fin n)) (κ κ₁ : Replace.Packet F) (χ : Fin n → Bool)
    (skip : Set (Fin n) → Prop) (T₀ : ℕ) : Prop where
  back : ∀ l' α, ζ.Site l' α → ∃ l, c.Site l α
  separate : ζ.Separate
  forward : ∀ l α, c.Site l α → ∀ i ∈ α.zone, ∃ l', ζ.Site l' α ∧
    |(l' + allowance κ₁ i.val) - (l + allowance κ i.val)| ≤ (T₀:ℤ) ∧ |l'-l| ≤ (T₀:ℤ)
  bound : ∀ (w : Set (Fin n) → Bool → Prop) , (∀ L j, skip L → ¬w L j) → ∀ (i : Fin n),
    amount n κ₁ χ w i ≤ amount n κ χ w i + T₀

theorem Clocked.both (h : Clocked c ζ κ κ₁ χ gate T₀)
    (b : c.Site l α) (u : ζ.Site l' α) (e : i ∈ α.zone) :
    |(l' + allowance κ₁ i.val) - (l + allowance κ i.val)| ≤ (T₀:ℤ) := by
  obtain ⟨m,g,v,_⟩ := h.forward _ _ b _ e
  rw [(unique_site h.separate u g e e).1]
  exact v

theorem Clocked.left (h : Clocked c ζ κ κ₁ χ gate T₀)
    (b : c.Site l α) (u : ζ.Site l' α) (e : i ∈ α.zone) :
    |l'-l| ≤ (T₀:ℤ) := by
  obtain ⟨m,g,_,v⟩ := h.forward _ _ b _ e
  rw [(unique_site h.separate u g e e).1]
  exact v

theorem Clocked.margin (h : Clocked c ζ κ κ₁ χ gate T₀) (v : Margin c κ M)
    (e : T₁ + T₀ ≤ M) : Margin ζ κ₁ T₁ := by
  intro l' α k
  obtain ⟨l,u⟩ := h.back _ _ k
  obtain ⟨i,b,w⟩ := v _ _ u
  have := abs_le.mp (h.both u k b)
  exact ⟨i,b,by omega⟩

theorem Match.from_site (v : Matches (menu a c π τ σ) f d) (h : d.Site l' α) :
    ∃ l, c.Site l α := by
  induction v with
  | empty | pair => exact h.elim
  | cut h₀ _ _ =>
    obtain ⟨rfl,rfl⟩ := h
    obtain ⟨k,u,_⟩ := h₀
    exact ⟨k,u⟩
  | merge _ _ h₁ h₂ => exact h.elim h₁ h₂
  | rise _ h₁ => exact h₁ h

namespace Docket
variable (t : Docket a c f μ π (signs (rowBits n rows)) rows y V₀ names virtual B
      d Q A₁ G ζ P₁ E q P₂ A₂ N)
include t

theorem duration_report (w : Set (Fin n) → Bool → Prop) (i : Fin n) :
    amount n (report n rows y).1 (rowBits n rows) w i ≤
    amount n (logbook y) (rowBits n rows) w i :=
  (Record.retained t.source_shadow).le.trans (Record.traced t.served.shaved.trace)

set_option maxHeartbeats 1300000 in
theorem site_report
    (h : Approved (menu a c π (leafPrice n y) (signs (rowBits n rows))) f μ
      (leafPrice n y) (signs (rowBits n rows)) c.zone)
    (s : Observed.Source n rows y) (u : i ∈ c.hidden) :
    allowance (report n rows y).1 i.val = allowance (logbook y) i.val := by
  obtain ⟨_,_,g,_⟩ := t.transcript
  have g₀ := g.kept
  rw [color_of s.size] at g₀
  have v := h.of_matches g.leaves g.zone.subset
  have z := t.served.shaved
  have q : i ∈ d.hidden := by rwa [Match.hidden t.items t.zone]
  have r := (Needles.straight z.tape z.ripe z.length).2
  rw [observed_eq] at r
  change allowance (Retie.next n (Observed.stack n y).1 (Observed.stack n y).2.2) i.val = _
  rw [Record.unchanged,observed_eq]
  exact (Record.budget_hidden v g₀ g.count (Retie.sign_odd _) (fun j => (pad_axis _ _ j).symm)
    (Needles.straight g₀ (ripened g.leaves) g.count).2 r q).symm
end Docket
end NR15.Flag.Lobby
