import NR15.Flag.RailWalk
import NR15.Flag.RailRange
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

structure Run (n d N H M g₀ : ℕ) (z : Shelf F) (V U : Grid F)
    (D : Postorder.Split.Table) (p₀ : Mem ℕ)
    (u : Addr) (h : Mem F) (a : Mem ℕ) (Z : Branched.Job F) (m : ℕ) : Prop where
  permit : Admit n d N H M g₀ z V D p₀ u h a (final Z m)
  sized : Sized Z H N
  positive : 1 ≤ M
  small : 4*M ≤ H
  cap : m ≤ M*M
  started : ∃ K root, Stroke.Launched n K root Z (assigned (desk z V d D p₀ u h a) U) M m

theorem ends {Z : Branched.Job F} {B : RankedGrid F} {K₀ : Matrix (Fin n) (Fin n) F}
    (a : Stroke.Launched n K₀ f Z B M m) :
    ∃ r, LayerCompleted K₀ f (Stroke.clock Z m) r := by
  let U : Unit → ℕ := fun _ => n
  let W : Unit → Branched.Job F := fun _ => Z
  obtain ⟨v,_,q⟩ := Stroke.paid_ride (n:=U) (A:=fun _ => K₀) (f:=fun _ => f) (Z:=W)
    (V:=fun _ => B) (B:=fun _ => M) (M:=fun _ => m) (fun _ => a)
      (δ:=1) (by norm_num)
  exact ⟨_,q ()⟩

namespace Grant
variable (g : Grant e s d N H M b t (2*m) z V U D p₀ u h a c f ρ π τ Q A₀ A)
    (k : Travel A' J L I φ₀ w live e s m c ρ π τ (signs (rowBits n d)) A₀ A)
include g k

set_option maxHeartbeats 950000 in
theorem moved (width : Narrow r H L) :
    let Z := job r p w L live z V d D p₀ u h a
    let x := (desk z V d D p₀ u h a).start
    let y := final Z m
    Run n d N H M (finish b t (2*m)) z V U D p₀ u h a Z m ∧
    ∃ ξ P E G ζ P₁ E₁ q P₂ E₂ G₁,
      Recovered e s d N H b (t+(5*(2*m)+4)) z c f π A₀ A y
        (revised n d H M z U D p₀ x y) ξ P E G ζ P₁ E₁ q P₂ E₂ G₁ := by
  obtain ⟨j,Y,v⟩ := g.entered
  have s₀ := g.scale
  have start := g.ride v k s₀.positive
  obtain ⟨_,r₀⟩ := ends start
  obtain ⟨c₀,k₀⟩ := g.walked v k r₀
  exact ⟨⟨c₀,g.sized width w live,s₀.positive,s₀.small,by have := s₀.time;omega,
    ⟨_,_,start⟩⟩,k₀⟩

end Grant
end NR15.Flag.Rail
