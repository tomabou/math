import NR15.Flag.RailTravel
import NR15.Flag.RailRestore
import NR15.Flag.RailPack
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

open NR53.Forest NR53.Branched.Events
open Phase Locations Graph
open NR53.Wedge.Recover NR53.Wedge.Spin.Deferred.Ledger
variable {A' : Mat F r p} {J K : Selection p} {w : Mem ℤ} {live : Mem Bool}
    {L : TreeData} {I : Locations r L.1 (Forest.count L+1)}
    {φ₀ : Fin (Forest.count L+1) → ℕ} {m j₀ : ℕ}

open NR53.Phys.Uncut
variable {ans : Cabinet F × Grid F}

def final (z : Branched.Job F) (m : ℕ) := Front.conclude (Stroke.clock z m)

namespace Grant
variable (g : Grant e s d N H M b t (2*m) z V U D p₀ u h a c f ρ π τ Q A₀ A)
    (v : Loaded e z V U d D p₀ u h a c f π τ Q A₀ A j Y)
    (k : Travel A' J L I φ₀ w live e s m c ρ π τ (signs (rowBits n d)) A₀ A)
include g v k

set_option maxHeartbeats 1500000 in
theorem walked
    (h₁ : LayerCompleted (topForm A A₀) (completed f e)
      (Stroke.clock (job r p w L live z V d D p₀ u h a) m) ans) :
    let x := (desk z V d D p₀ u h a).start
    let y := final (job r p w L live z V d D p₀ u h a) m
    Admit n d N H M (finish b t (2*m)) z V D p₀ u h a y ∧
    ∃ ξ P E G ζ P₁ E₁ q P₂ E₂ G₁,
      Recovered e s d N H b (t+(5*(2*m)+4)) z c f π A₀ A y
        (revised n d H M z U D p₀ x y) ξ P E G ζ P₁ E₁ q P₂ E₂ G₁ := by
  have u₁ := g.briefing v k
  have o := g.origin v
  let z₀ := job r p w L live z V d D p₀ u h a
  let x := Stroke.clock z₀ m
  have q : leftTime x ≤ 2*m := Nat.mul_le_mul_left 2 u₁.duration.2
  have laid : Laid c z.old e (completed f e) π (signs (rowBits n d)) x :=
    (v.laid (w:=rowBits n d) rfl).increase (t:=2*Decision.chosen z₀ m)
      (b:=(Stroke.plan z₀ m).2.1) o.area u₁.mount u₁.active
  have c₀ := v.charted g.stored.bound.toRaw
  have chart : Charted n z.old (rowBits n d) x := ⟨c₀.tape,c₀.slots⟩
  have board : Stroke.Board (topForm A A₀) (completed f e) x U
      (Slice.fullTable z.old (topForm A A₀)) (mat A₀) := ⟨v.board.rect,v.board.data⟩
  have w₀ := Front.walk u₁.portals.stack
  have r₀ := o.finish laid u₁.portals board w₀ u₁.mount.bij v.size v.slot g.count v.sums q h₁
  obtain ⟨allow,recover⟩ := g.restore v r₀ laid chart (Lobby.pass w₀ laid.depth q)
  exact ⟨g.admit allow,recover⟩

end Grant
end NR15.Flag.Rail
