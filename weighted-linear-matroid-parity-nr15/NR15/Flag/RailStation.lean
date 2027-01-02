import NR15.Flag.RailSettle
import NR53.FrameRunThin
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Rail
open NR53 NR53.Front Finset NR53.Skew NR53.Skew.Hubs NR53.Phys
open NR53.Wedge NR53.Wedge.Spin NR53.Wedge.Spin.Deferred NR53.Wedge.Spin.Deferred.Nested
open NR53.Branched NR53.Branched.Restart NR53.Branched.Refill NR53.Branched.Rescan.Period
open NR53.Packing NR53.Branched.Rescan.Period.Bound
open NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Middle NR53.Repair.Actual.Middle.Veil
open NR53.Repair.Actual.Middle.Veil.Release NR53.Repair.Actual.Middle.Veil.Prefixes
open NR15.Root NR15.Root.Mid NR15.Flag.Glass NR15.Flag.Lobby NR15.Run
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {r p n d N H M b t T : ℕ} [NeZero n]
    {S S₀ : Selection r} {s : S ⊆ S₀} {e : Reprice.Task (Ordinary.Name p S₀) n}
    {c ξ ζ : Upper (Fin n)} {f ρ : Fin n → Fin n} {π τ q : Fin n → ℤ}
    {Q P A₁ P₁ P₂ : FamilyOut F (Fin n)}
    {A₀ E E₁ E₂ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
    {A G G₁ : Wedge.Form F (Fin n → F)}
    {z : Shelf F} {U V W : Grid F} {D : Postorder.Split.Table} {p₀ : Mem ℕ}
    {a : Mem ℕ} {h : Mem F} {u : Addr} {x y : Cabinet F}
    {j : Fin n → Fin n} {Y : Fin n → FamilyOut F (Fin n)}


open NR53.Phys.Uncut
variable {ι : Type*} {δ : ℝ}

namespace Grant
variable (g : Grant e s d N H M b t 0 z V U D p₀ u h a c f ρ π τ Q A₀ A)
include g

theorem station :
    let x := (desk z V d D p₀ u h a).start
    Refit.Allowed n d N H M (finish b t 0) (cargo z D p₀) x x ∧
    ∃ ξ P E G ζ P₁ E₁ q P₂ E₂ G₁,
      Recovered e s d N H b (t+4) z c f π A₀ A x
        (revised n d H M z U D p₀ x x) ξ P E G ζ P₁ E₁ q P₂ E₂ G₁ := by
  obtain ⟨j,Y,v⟩ := g.entered
  have w := v.still (g.origin v) rfl (g.armed v).layered g.count
  have p := Front.Walk.stop v.stack rfl
  exact g.settle v w (Lobby.pass p v.depth le_rfl)

end Grant

theorem thin_desk (w : ι → Glass.Desk F) (g : ∀ i, (w i).pack.Good) :
    Paced F w (fun i => Uncut.thin (w i).start) (Desk.total ∘ w) (Desk.delay ∘ w) := by
  have b : Budget (Desk.total ∘ w) := fun i => (w i).pack.floor
  have r := launch_paced w g
  have k := r.thenFixed (show Fixed F (fun y : Depot F =>
    Uncut.thinPacket (Branched.start y 0).1) by circuit) b
  have f := Paid.input (F:=F) (a:=w) (T:=Desk.total ∘ w)
  have v := f.fst.seq (paid_pack _)
  have t := Fast.Frozen.thin_towers (fun i => (w i).pack.program) g
  have c := (Fast.paid_cache (fun i => (w i).pack.program)).paced (Desk.delay ∘ w)
  exact k.pair ((v.paced (Desk.delay ∘ w)).seq ((c.seq t).mono (fun i => (w i).pack.speed)))

end NR15.Flag.Rail
