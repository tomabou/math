import NR15.Flag.MacroGrant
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


theorem base : Glass.Known (ingress z V d D p₀ u h) a e c f π τ (rowBits n d) Q A₀ A :=
  Glass.known g.ok g.seen g.bound.toRaw g.scale.cap rfl g.access

theorem entered : ∃ W j Y, Loaded e z V W d D p₀ u h a c f π τ Q A₀ A j Y := by
  let K := Slice.fullTable z.old (topForm A A₀)
  let W : Grid F := fun i j => if b : i < n then if d : j < n then K ⟨i,b⟩ ⟨j,d⟩ else 0 else 0
  refine ⟨W,Glass.open_upper g.ok g.seen g.bound.toRaw g.scale.cap rfl g.access ?_⟩
  intro i j _
  simp [W,K,i.isLt,j.isLt]

theorem named : effective c.zone (completed f e) = f := by
  funext i
  by_cases l : i ∈ c.zone
  · exact (ite_eq_left l).trans (g.base.sleep.same l)
  exact (ite_eq_right l).trans (g.ok.scope i l).symm

theorem board :
    Flip.Encodes (rawBoard n d z.board.2.2) (topForm A A₀) (rowBits n d) :=
  ⟨rfl,fun i => congrFun (Retie.lit_bits n d) i,g.ok.values.row,g.ok.values.alt,g.ok.values.graded⟩

theorem fit (y₀ : Finished ((Branched.layout e).restrict s) c e (completed f e)
    π (signs (rowBits n d)) d y W (topForm A A₀)) :
    Release.Room n d N H y := by
  have v := g.scale
  exact y₀.room v.cap (by have := v.rank;omega) v.room (by have := v.wide;omega)

variable (v : Loaded e z V W d D p₀ u h a c f π τ Q A₀ A j Y)
include v

theorem origin :
    Lobby.Origin c z.old ((Branched.layout e).restrict s) e (completed f e) ρ π (signs (rowBits n d)) 0 :=
  g.base.origin v g.space g.ok.tape.taped.built g.ok.labels g.ok.uniform g.margin

set_option maxHeartbeats 800000 in
theorem still :
    Finished ((Branched.layout e).restrict s) c e (completed f e) π (signs (rowBits n d))
      d (desk z V d D p₀ u h a).start W (topForm A A₀) := by
  refine v.still (g.origin v) rfl ?_ g.count
  have b₀ := g.base
  have w : Restitch.Priority (desk z V d D p₀ u h a).file n :=
    g.preferred _ rfl (fun i _ => b₀.paid i)
  have c₁ : n ≤ 4*(massOf (Front.small n d)+p+1) := by
    rw [massOf,Front.small_card g.scale.cap]
    exact g.scale.labels
  exact v.layered (v.status (v.spread b₀.sleep.agree b₀.keys w c₁ g.scale.names)
    (b₀.sleep.labels b₀.labels) g.access.space.pairs)

end Grant
end NR15.Flag.Macro
