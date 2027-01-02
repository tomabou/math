import NR15.Flag.MacroSelect
import NR15.Flag.MacroOpen
import NR15.Flag.MacroStatic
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

theorem pre : Tidy.Order n N H lo M C z.old D p₀ (Retie.lit n d) ν marks :=
  g.scale.order g.bound.toRaw g.close g.count g.runs g.tally g.ok.tape g.ok.length
    g.strong.ripe g.deep g.tracked g.ticket g.fee

theorem initial : (ingress z V d D p₀ u h).delay ≤ logFactor N ∧
    (ingress z V d D p₀ u h).total ≤ 2*Refit.setup N H := by
  have c := g.count
  have a := g.scale.wide
  have j := g.scale.room
  have l := g.scale.rank
  have m := g.runs
  have v := g.ok.width
  refine ⟨logFactor_mono (show D.1 ≤ N by omega),?_⟩
  change ((d:ℝ)+D.1+2)*Merge.price (z.width+z.old.1) ≤ _
  rw [Refit.setup,← mul_assoc]
  apply mul_le_mul _ (Glass.price_mono (by omega)) (zero_le_one.trans (Merge.floor _)) (by positivity)
  exact_mod_cast (show d+D.1+2 ≤ 2*(H*H+1) by omega)

set_option maxHeartbeats 2100000 in
theorem station :
    let x := (desk z V d D p₀ u h a).start
    Static n d N H M lo C (4*(b+1)+5+t) ν marks z V D p₀ u h a ∧
    ∃ ξ P E G ζ P₁ E₁ q P₂ E₂ G₁,
      Recovered e s d N H lo b t z c f π A₀ A x
        (sweep n d N H lo marks z U D p₀ x) ξ P E G ζ P₁ E₁ q P₂ E₂ G₁ := by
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
  obtain ⟨r₂,cnt,inv,same,one⟩ := m.masked_wide r₀ o e₀.lasting space pa charted large g.short
    v.leaf g.rules e₀.tape e₀.length g.strong.ripe g.tally g.ticket (g.fit r₀)
    sc.wide sc.rank (by have := sc.base;omega) sc.height
  obtain ⟨bound,wide⟩ := m.scale sc.cap r₀.source
  have new := m.upper
  rw [g.named] at new
  have book := m.stored space g.pair r₀.source
  have back := sc.order book.bound.toRaw book.close bound (by
    rw [Lobby.row_count sc.cap];have := sc.rank;omega) cnt new.tape new.length
    book.strong.ripe (m.darker g.deep) g.tracked inv g.fee
  have grid₀ := Macro.grid (x:=X.start) (J:=topForm G₁ E₂) g.pre back g.grid same
  exact ⟨⟨inferInstance,r₂,g.pre,back,g.base.good,e₀.width,g.initial.1,g.initial.2⟩,
    ξ,P,E,G,ζ,P₁,E₁,q,P₂,E₂,G₁,m,g.named,new,book,
    m.sorted r₀.source,grid₀,cnt,bound,wide,r₀.source,m.darker g.deep,one⟩

end Grant
end NR15.Flag.Macro

