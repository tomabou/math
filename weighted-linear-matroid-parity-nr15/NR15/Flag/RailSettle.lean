import NR15.Flag.RailStart
import NR15.Flag.RailRecovered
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

namespace Grant
variable (g : Grant e s d N H M b t T z V U D p₀ u h a c f ρ π τ Q A₀ A)
include g


set_option maxHeartbeats 1300000 in
theorem settle (v : Loaded e z V U d D p₀ u h a c f π τ Q A₀ A j Y)
    (r₀ : Finished ((Branched.layout e).restrict s) c e (completed f e) π (signs (rowBits n d)) d y W (topForm A A₀))
    (w : Prefixes.Pass n T (desk z V d D p₀ u h a).start y) :
    Refit.Allowed n d N H M (finish b t T) (cargo z D p₀) y (desk z V d D p₀ u h a).start ∧
    ∃ ξ P E G ζ P₁ E₁ q P₂ E₂ G₁,
      Recovered e s d N H b (t+(5*T+4)) z c f π A₀ A y
        (revised n d H M z U D p₀ (desk z V d D p₀ u h a).start y)
        ξ P E G ζ P₁ E₁ q P₂ E₂ G₁ := by
  have e₀ := g.ok
  have r₁ := g.stored
  let l := (Branched.layout e).restrict s
  have space := spacious r₁.strong e₀.leaves
  have o := g.origin v
  have sides := peer_color g.space e₀.uniform
  have pa := partners_local l c
  have lab : ∀ i : Fin n, z.owner i.val = (effective c.zone (completed f e) i).val := by
    rw [g.named]
    exact e₀.names
  obtain ⟨ξ,P,E,G,ζ,P₁,E₁,q,P₂,E₂,G₁,m⟩ :=
    r₀.dispatch o e₀.lasting space pa sides g.board lab e₀.virtual
  let X := desk z V d D p₀ u h a
  have laid : Laid c z.old e (completed f e) π (signs (rowBits n d)) X.start := v.laid rfl
  have charted : Charted n z.old (rowBits n d) X.start := v.charted r₁.bound.toRaw
  have large := r₁.strong.full e₀.tape e₀.length
  have sc := g.scale
  obtain ⟨r₂,cnt⟩ := m.scatter r₀ laid charted large r₁.short w g.tally (g.fit r₀)
    sc.wide sc.rank sc.large sc.height
  have hold := m.retained r₀ o laid e₀.lasting space pa (longer w sc.time) charted large
    r₁.short g.under v.leaf le_rfl sc.positive
  obtain ⟨pay,grid⟩ := m.turn r₂ r₁.bound.toRaw g.count g.runs sc.small sc.positive hold sides g.grid
  obtain ⟨bound,wide⟩ := m.scale sc.cap r₀.source
  have new := m.upper
  rw [g.named] at new
  exact ⟨pay,ξ,P,E,G,ζ,P₁,E₁,q,P₂,E₂,G₁,m,g.named,new,m.stored space r₁.pair r₀.source,
    m.sorted r₀.source,grid,cnt,bound,wide,r₀.source⟩

end Grant
end NR15.Flag.Rail
