import NR15.Flag.LobbyCorner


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

theorem region (b : Portals R x Y (dummyRow e) (mate e)) (i : Fin n) :
    R.ofAxis i ∈ others R (dummyRow e) ↔ i ∈ realm e := by
  constructor
  · intro u
    by_contra w
    rw [← b.away] at u
    exact u i ((Glass.out i).mpr w) rfl
  intro g h
  exact (Glass.out i).mp (protected_of_home b.single i h) g

theorem permit (b : Portals R x Y (dummyRow e) (mate e)) (u : Serves m f (realm e))
    (flat : ∀ i ∉ realm e, (piles n x i).2.1 = 0) :
    Permit m f (realm e) x := by
  refine ⟨u,b.stack.root.data.length,?_,flat⟩
  intro i
  rw [(Phys.printed (z:=x) b.stack.root.data).1,← region b,← region b i]
  simp only [Wedge.home,R.own]

theorem mask (board : Stroke.Board B f x v K₀ M₀) (g : Stacked R x Y) :
    D.B = Repair.mask R K₀ := by
  ext i j
  rw [Repair.mask,Matrix.of_apply]
  split
  · exact g.clean _ _ ‹_›
  rename_i d
  exact ((board.view g).exterior (mt (home_iff R _ _).mp d)).symm

theorem release [Fintype H] (board : Stroke.Board B f x v K₀ M₀)
    (b : Portals R x Y (dummyRow e) (mate e)) (u : Serves m f (realm e))
    (flat : ∀ i ∉ realm e, (piles n x i).2.1 = 0)
    (a : ∀ i, f (f i) = f i) (l : Anchored f x) (dep : ∀ i, TrueDepth (piles n x i)) :
    ∃ d Q A₀, Printed m f (realm e) x (Uncut.change K₀ M₀) M₀ d Q A₀ ∧
      Parallel Q (Join Y (others R (dummyRow e))) ∧
      Present (realm e) x K₀ M₀ d A₀ (matrixForm D.form) := by
  have w := board.stage b.stack dep l a
  have v := permit b u flat
  have p := (Phys.printed (z:=x) b.stack.root.data).1
  obtain ⟨d,Q,A₀,h,t⟩ := v.from_stack w b.stack.saved p (region b)
  exact ⟨d,Q,A₀,h,t,h.form_of v w p (mask board b.stack)⟩

end NR15.Flag.Lobby
