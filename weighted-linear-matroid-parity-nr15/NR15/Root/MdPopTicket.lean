import NR15.Flag.MacroStation
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Macro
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

open NR53.Wedge.Spin.Deferred.Nested.Cut
open NR15.Flag.Rail (desk Loaded thin_desk pack)
variable {ν : Fin n → Prop} {marks : Mem Bool} {lo L C : ℕ}

namespace Grant
variable (g : Grant e s d N H M lo b t L C ν marks z V U D p₀ u h a c f ρ π τ Q A₀ A)
include g

set_option maxHeartbeats 2100000 in
theorem low_after :
    let x := (desk z V d D p₀ u h a).start
    Tidy.LowInvoice n (report n d x).1 ν L N H lo (Retie.lit n d) := by
  obtain ⟨W,j,Y,v⟩ := g.entered
  have r₀ := g.still v
  have e₀ := g.ok
  let l := (Branched.layout e).restrict s
  have space := spacious g.strong e₀.leaves
  have o := g.origin v
  have sides := peer_color g.space e₀.uniform
  have pa := partners_local l c
  have lab : ∀ i : Fin n, z.owner i.val = (effective c.zone (completed f e) i).val := by
    rw [g.named]
    exact e₀.names
  obtain ⟨ξ,P,E,G,ζ,P₁,E₁,q,P₂,E₂,G₁,m⟩ :=
    r₀.dispatch o e₀.lasting space pa sides g.board lab e₀.virtual
  let X := desk z V d D p₀ u h a
  have charted : Charted n z.old (rowBits n d) X.start := v.charted g.bound.toRaw
  have large := g.strong.full e₀.tape e₀.length
  have sc := g.scale
  obtain ⟨_,_,inv,_⟩ := m.masked_wide r₀ o e₀.lasting space pa charted large g.short
    v.leaf g.rules e₀.tape e₀.length g.strong.ripe g.tally g.ticket (g.fit r₀)
    sc.wide sc.rank (by have := sc.base;omega) sc.height
  exact inv

end Grant
end NR15.Flag.Macro
