import NR15.Flag.LobbyAfford
import NR15.Flag.LobbyRelease
import NR15.Flag.StrokeBriefing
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

structure Origin (c : Upper (Fin n)) (κ : Replace.Packet F)
    (a : Layout p S n) (e : Reprice.Task (Ordinary.Name p S₀) n)
    (f ρ : Fin n → Fin n) (π σ : Fin n → ℤ) (M : ℕ) : Prop where
  fixed : ∀ i, f (f i) = f i
  closed : ∀ i ∈ c.zone, f i ∈ c.zone
  area : c.zone = realm e
  labels : Labels f ρ c
  separate : c.Separate
  space : Space a c
  colors : c.uniform σ
  even : c.FitsLeaves π σ
  build : ∃ τ, ∃ Q : FamilyOut F (Fin n), ∃ A₀, Upper.Build true c ρ π τ σ Q A₀
  margin : Margin c κ M

structure Laid (c : Upper (Fin n)) (κ : Replace.Packet F)
    (e : Reprice.Task (Ordinary.Name p S₀) n)
    (f : Fin n → Fin n) (π σ : Fin n → ℤ) (x : Cabinet F) : Prop where
  anchor : Anchored f x
  origin : ∀ i ∈ c.zone, leafPrice n x i = π i
  paint : Front.paint n x.1.1 = σ
  flat : ∀ i ∉ realm e, piles n x i = blankPile F
  height : ∀ i : Fin n, Repair.length (piles n x i) = allowance κ i.val
  depth : ∀ i, TrueDepth (piles n x i)

structure Last (a : Layout p S n) (c : Upper (Fin n))
    (e : Reprice.Task (Ordinary.Name p S₀) n)
    (f : Fin n → Fin n) (π σ : Fin n → ℤ) (y : Cabinet F) : Prop where
  anchor : Anchored f y
  charges : PayIn c f π (leafPrice n y)
  paint : Front.paint n y.1.1 = σ
  flat : ∀ i ∉ realm e, (piles n y i).2.1 = 0
  levels : ∀ i, TrueDepth (piles n y i)
  serves : Serves (menu a c π (leafPrice n y) σ) f (realm e)

theorem Origin.last (o : Origin c κ a e f ρ π σ M₁)
    (u : Laid c κ e f π σ x) (z : Portals R x Y (dummyRow e) (mate e))
    (board : Stroke.Board B f x v K₀ M₀)
    (w : Front.Walk R x Y y) (h : leftTime x ≤ M₁) :
    Last a c e f π σ y := by
  obtain ⟨anchor,t,_⟩ := board.anchor z.stack w u.depth u.anchor o.fixed
  have b := pay t u.origin o.closed
  refine ⟨anchor,b,(walk_sides w).2.trans u.paint,?_,Middle.walk_depth w u.depth,?_⟩
  · intro i l
    have q := u.flat i l
    rw [(w.fixed_gates z).1 _ ((Glass.out i).mpr l) (by rw [q];rfl),q]
    rfl
  obtain ⟨_,_,_,d⟩ := o.build
  have g := o.margin.afford d o.labels b u.origin u.height (received w u.depth h)
  rw [← o.area]
  exact serves o.separate o.labels o.space.pairs o.colors o.even g

end NR15.Flag.Lobby
