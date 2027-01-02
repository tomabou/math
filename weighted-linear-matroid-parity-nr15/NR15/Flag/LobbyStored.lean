import NR15.Flag.LobbyWindow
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

theorem Match.room (b : Matches (menu a c π q σ) f d) (s : Mixed.Spacious c) :
    Mixed.Spacious d := by
  induction b with
  | empty | pair => trivial
  | cut h =>
    obtain ⟨l,u,_⟩ := h
    exact (sites_iff (f:=fun _ α => ∀ i j, ¬α.zone ⊆ {i,j})).mp s _ _ u
  | merge _ _ x y => exact ⟨x,y⟩
  | rise _ x => exact x

namespace Docket
variable (t : Docket a c f μ π σ rows y V₀ names virtual B
      d Q A₁ G ζ P₁ E q P₂ A₂ N)
include t

theorem strong (s : Mixed.Spacious c) : Strong ζ := by
  have w := t.served.shaved
  refine strong_of_wide (κ:=orderTag n (Observed.stack n y).1) w.wide w.tape w.ripe ?_
  intro l α h
  have r := (sites_iff (f:=fun _ α => ∀ i j, ¬α.zone ⊆ {i,j})).mp
    (Match.room t.items s) _ _ (sites_back w.change h)
  rintro ⟨i,j,u⟩
  exact r i j u.subset

theorem same : ζ.zone = c.zone := t.served.shaved.change.zone.trans t.zone

theorem hidden : ζ.hidden = c.hidden :=
  t.served.shaved.change.hidden.trans (Match.hidden t.items t.zone)

theorem source_shadow :
    Weave.Shadow (rowBits n rows) (Observed.stack n y).1 (rowBits n rows) (report n rows y).1 := by
  let _ : NeZero (Release.renew n (Observed.stack n y).1 (Observed.stack n y).2.2).width := ‹NeZero n›
  have w := stayed t.served.license.valid
  change Weave.Shadow (Bands.colors n (Retie.lit n rows)) (boundPacket n (Observed.stack n y).1)
    (Bands.colors n (Retie.lit n rows)) (report n rows y).1 at w
  rw [Retie.lit_bits] at w
  exact ⟨w.1,fun k e => ⟨(w.2 k e).area,(w.2 k e).grade⟩⟩

theorem stored (s : Mixed.Spacious c) (p : Refill.Partners c.zone)
    (h : Observed.Source n rows y) :
    Pivot.Stored n ζ (actual n y) (rowBits n rows) (report n rows y).1
      (report n rows y).2.1 (report n rows y).2.2 (Retie.lit n rows) := by
  let _ : NeZero (Release.renew n (Observed.stack n y).1 (Observed.stack n y).2.2).width := ‹NeZero n›
  have a := t.served.ready
  have b := t.served.license.valid
  have g := stayed b
  have short := t.source_shadow.short (NR15.Coat.trimmed h.organized t.served.shaved.trace)
  refine ⟨t.strong s,by rwa [t.same],a.rated,a.compact,a.pad,short,a.bound,?_,?_⟩
  · have z := sparse_rows b g
    change Nearby (Bands.colors n (Retie.lit n rows)) (report n rows y).1
      (report n rows y).2.1 at z
    rwa [Retie.lit_bits] at z
  have z := in_window b g
  change Windowed (Bands.colors n (Retie.lit n rows)) (report n rows y).1
    (report n rows y).2.1 at z
  rwa [Retie.lit_bits] at z

end Docket
end NR15.Flag.Lobby
