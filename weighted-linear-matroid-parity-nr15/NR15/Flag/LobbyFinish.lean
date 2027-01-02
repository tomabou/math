import NR15.Flag.GlassOrigin
import NR15.Tier.TxSlots
import NR15.Tier.TsJournal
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


variable {κ : Replace.Packet F} {M₁ : ℕ} {t : ℕ}
    {Y' : Grid F} {X : Depot F} {b : Mem ℕ} {g : Mem Bool}
    {K₁ : Matrix (Fin n) (Fin n) F} {M₁' : (Fin n → F) →ₗ[F] (Fin n → F)}

open NR53.Front.Look
variable {rows : ℕ}

structure Finished (a : Layout p S n) (c : Upper (Fin n))
    (e : Reprice.Task (Ordinary.Name p S₀) n)
    (f : Fin n → Fin n) (π σ : Fin n → ℤ) (d : ℕ) (y : Cabinet F) (v : Grid F)
    (B : Matrix (Fin n) (Fin n) F) : Prop where
  last : Last a c e f π σ y
  source : Observed.Source n d y
  usage : Release.Usage n 1 y
  stage : ∃ (fix : ∀ i, f (f i) = f i), ∃ K M,
    StageAt ⟨f,fix,leafPrice n y⟩ (fun _ => (0:Fin n)) y v K M ∧ Uncut.change K M = B
  permit : Release.Permit (menu a c π (leafPrice n y) σ) f c.zone y

set_option maxHeartbeats 900000 in
theorem Origin.finish (o : Origin c κ a e f ρ π σ M₁)
    (u : Laid c κ e f π σ x) (z : Portals R x Y (dummyRow e) (mate e))
    (board : Stroke.Board B f x v K₀ M₀)
    (w : Front.Walk R x Y (conclude x)) (i : Function.Injective R.tip)
    (size : (Repair.printed x).1 = (n,rows))
    (slots : ∀ i : Fin n, Glass.Slots κ i.val (piles n x i) (currentPin n x i).val (f i).val)
    (bκ : κ.1 ≤ 10*n) (sum : Sums (piles n x)) (t : leftTime x ≤ M₁)
    (h : Uncut.LayerCompleted B f x (y,Y')) :
    Finished a c e f π σ rows (conclude x) (Stroke.offsetGrid Y') B := by
  have k := o.last u z board w t
  obtain ⟨K',M',b'⟩ := board.shift_layer w rfl h
  obtain ⟨U',H',inst,inst',D',R',P',z',_⟩ := w.portals z i
  have p := Lobby.permit z' k.serves k.flat
  have l : (Repair.printed (conclude x)).1 = (n,rows) := w.finished.2.2.trans size
  have s := b'.stage z'.stack k.levels k.anchor o.fixed
  have g := initial_usage (Middle.Proper.known z.stack.root.data) slots bκ
  refine ⟨k,tier_source s l h.ordered (w.sums sum),g.walk w,⟨o.fixed,_,_,s,?_⟩,?_⟩
  · ext i j
    exact (b'.data.all i j).symm
  rwa [o.area]

end NR15.Flag.Lobby
