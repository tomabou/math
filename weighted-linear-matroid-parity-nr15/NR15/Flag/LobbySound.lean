import NR15.Flag.LobbyReplay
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

theorem Origin.agree
    (o : Origin c κ ((Branched.layout e).restrict s) e f ρ π σ M₁)
    (u : Laid c κ e f π σ (partialStart X t))
    (z : Portals R (partialStart X t) Y (dummyRow e) (mate e))
    (board : Stroke.Board B f (partialStart X t) v K₀ M₀)
    (back : Backing A w K ((Branched.layout e).restrict s) c ρ π σ B E η k δ)
    (ref : Brief.total w K δ = 2*cost w J)
    (inj : Function.Injective R.tip) (le : t ≤ M₁) :
    Stroke.Exact A w J e s X t R Y := by
  have j := Front.walk z.stack
  have d := o.last u z board j le
  obtain ⟨_,_,_,board'⟩ := board.after j
  obtain ⟨U',H',inst,inst',D',R',P',z',_,_,trace,_⟩ := j.portals z inj
  obtain ⟨_,_,_,_,p,q,h⟩ := d.replay o back z' board'
  apply Stroke.Exact.verify q h ref _ p trace
  intro i
  have b := (j.fixed_gates z).2.1 (Stroke.port e s i) (Stroke.marked e s i)
  rw [Stroke.mates] at b
  exact b

theorem Origin.sound
    (o : Origin c κ ((Branched.layout e).restrict s) e f ρ π σ M₁)
    (u : Laid c κ e f π σ (Branched.start X 0))
    (board : Stroke.Board B f (Branched.start X 0) v K₀ M₀)
    (back : Backing A w K ((Branched.layout e).restrict s) c ρ π σ B E η k δ)
    (ref : Brief.total w K δ = 2*cost w J)
    (z : Stroke.Mounted e s X R Y) (h : Stroke.sign S g) :
    Stroke.Sound A w J e s X R Y g M₁ := by
  intro b t le p
  apply Stroke.Exact.back
  have board' : Stroke.Board B f (partialStart (increase X r g b) t) v K₀ M₀ := ⟨board.rect,board.data⟩
  exact o.agree (u.increase o.area z h) p board' back ref z.bij le

end NR15.Flag.Lobby
