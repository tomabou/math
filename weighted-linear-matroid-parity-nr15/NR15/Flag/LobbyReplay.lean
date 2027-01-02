import NR15.Flag.LobbyLast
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
variable [NeZero n] {U H : Type} [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
    {Y : H → FamilyOut F (Fin n)} {x y : Cabinet F} {v : Grid F}
    {B K₀ : Matrix (Fin n) (Fin n) F}
    {M₀ : (Fin n → F) →ₗ[F] (Fin n → F)}
    {G : Wedge.Form F (Fin n → F)} {m : Menu n}


variable {κ : Replace.Packet F} {M₁ : ℕ} {t : ℕ}
    {Y' : Grid F} {X : Depot F} {b : Mem ℕ} {g : Mem Bool}
    {K₁ : Matrix (Fin n) (Fin n) F} {M₁' : (Fin n → F) →ₗ[F] (Fin n → F)}

theorem Laid.increase (u : Laid c κ e f π σ (Branched.start X 0))
    (area : c.zone = realm e) (z : Stroke.Mounted e s X R Y)
    (h : Stroke.sign S g) :
    Laid c κ e f π σ (partialStart (Branched.increase X r g b) t) := by
  refine ⟨u.anchor,?_,u.paint,u.flat,u.height,u.depth⟩
  intro i y
  have e' : ∀ j : ↥S, Stroke.unit e s j ≠ i := by
    rintro j rfl
    exact unit_out _ _ (area ▸ y)
  rw [← u.origin i y]
  unfold leafPrice startPrices
  have l : (Branched.increase X r g b).1.1.2 i.val = X.1.1.2 i.val := by
    rw [z.added,z.none h i e'];simp
  exact congrArg (fun q => originalPrice i (currentPin n (Branched.start X 0) i) q
    (piles n (Branched.start X 0) i)) l

structure Backing (A : Mat F r p) (w : Fin p → ℤ) (J : Selection p)
    (a : Layout p S n) (c : Upper (Fin n)) (ρ : Fin n → Fin n) (π σ : Fin n → ℤ)
    (B : Matrix (Fin n) (Fin n) F)
    (E : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F))
    (η : Fin n → ℤ) (k : ℕ) (δ : ℤ) : Prop where
  old : History (mates a) k c ρ π σ E η δ
  rates : Brief.PairRates a J w η
  odd : ∀ i, σ i % 2 = 1
  model : ∃ G : Wedge.Form F (Fin n → F),
      Spin.physical G = B ∧ Branched.Represents A J S a (reads G E)

theorem Last.replay [Fintype H]
    (o : Origin c κ a e f ρ π σ M₁)
    (d : Last a c e f π σ y) (back : Backing A w J a c ρ π σ B E η k δ)
    (z : Portals R y Y (dummyRow e) (mate e)) (board : Stroke.Board B f y v K₀ M₀) :
    ∃ g Q A₀, Printed (menu a c π (leafPrice n y) σ) f c.zone y B M₀ g Q A₀ ∧
      Parallel Q (Join Y (others R (dummyRow e))) ∧
      History (mates a) k g f (leafPrice n y) σ E (blend (.refl _) c η (leafPrice n y)) δ ∧
      Brief.Corner A w J a g f (leafPrice n y) (evalAt n y.1.1.1.2) σ Q A₀
        (matrixForm D.form) E (blend (.refl _) c η (leafPrice n y)) := by
  obtain ⟨w₁,w₂,w₃⟩ := back.model
  obtain ⟨g,Q,A₀,r,p,l⟩ := release board z d.serves d.flat o.fixed d.anchor d.levels
  rw [← o.area] at r l
  have b₀ : Uncut.change K₀ M₀ = B := by
    ext i j
    exact (board.data.all i j).symm
  refine ⟨g,Q,A₀,by rwa [← b₀],p,?_,?_⟩
  · exact Match.history r.leaves o.separate r.zone o.labels d.charges back.old
  exact corner o.space back.old back.rates w₃ back.odd d.charges r l
    (w₂.trans b₀.symm) d.paint

end NR15.Flag.Lobby
