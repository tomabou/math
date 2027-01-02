import NR15.Flag.LobbyRates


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


open Wedge.Recover Ledger
variable {x : Cabinet F} {K₀ : Matrix (Fin n) (Fin n) F}
    {M : (Fin n → F) →ₗ[F] (Fin n → F)}
    {G N : Wedge.Form F (Fin n → F)}
    {A₁ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}

theorem corner
    (sp : Space a c) (old : History (mates a) k c ρ π σ E η δ)
    (v : Brief.PairRates a J w η) (v₁ : Branched.Represents A J S a (reads G E))
    (odd : ∀ i, σ i % 2 = 1) (t : PayIn c f π (leafPrice n x))
    (r : Printed (menu a c π (leafPrice n x) σ) f c.zone x
      (Uncut.change K₀ M) M d Q A₁)
    (pr : Present c.zone x K₀ M d A₁ N)
    (full : Spin.physical G = Uncut.change K₀ M)
    (side : Front.paint n x.1.1 = σ) :
    Brief.Corner A w J a d f (leafPrice n x) (evalAt n x.1.1.1.2) σ Q A₁ N E
      (blend (.refl _) c η (leafPrice n x)) := by
  have b := r.kept.taped.built
  have y := pr.legal
  rw [side] at b y
  refine ⟨⟨r.zone.trans sp.cover,Match.pairs r.leaves sp.pairs⟩,
    ⟨false,b⟩,odd,Match.uniform r.leaves,y,pr.off,Match.rates r.leaves sp r.zone old t v,?_⟩
  have eq : forestForm N A₁ = G := by
    apply form_ext
    intro i j
    exact congrArg (fun u => u i j) (pr.full.trans full.symm)
  rw [eq]
  exact v₁

end NR15.Flag.Lobby
