import NR15.Flag.RailStart
import NR15.Flag.StrokeBriefing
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

structure Travel (A' : Mat F r p) (J : Selection p)
    (L : TreeData) (I : Locations r L.1 (Forest.count L+1))
    (φ₀ : Fin (Forest.count L+1) → ℕ) (w : Mem ℤ) (live : Mem Bool)
    (e : Reprice.Task (Ordinary.Name p S₀) n) (s : S ⊆ S₀) (m : ℕ)
    (c : Upper (Fin n)) (ρ : Fin n → Fin n) (π τ σ : Fin n → ℤ)
    (A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)) (A : Wedge.Form F (Fin n → F)) : Prop where
  positive : 0 < m
  active : Stroke.sign S live
  valid : Feasible A' (fun i => w i.val) (readTree r L) J S
  chart : ForSet r L S I
  limits : I.Maxima A' (fun i => w i.val) (readTree r L) J S φ₀
  rates : ∀ i, τ (Stroke.unit e s i) = -(2*(readTree r L).price i.val)
  dead : ∀ i : ↥S₀, i.val ∉ S → ∀ j, Spin.physical A (Units e i) j = 0
  back : ∃ K E η k δ,
    Lobby.Backing A' (fun i => w i.val) K ((Branched.layout e).restrict s) c ρ π σ
      (topForm A A₀) E η k δ ∧ Brief.total (fun i => w i.val) K δ = 2*cost (fun i => w i.val) J

def job (r p : ℕ) (w : Mem ℤ) (L : TreeData) (live : Mem Bool) (z : Shelf F)
    (V : Grid F) (d : ℕ) (D : Postorder.Split.Table) (p₀ : Mem ℕ)
    (u : Addr) (h : Mem F) (a : Mem ℕ) :=
  Stroke.job r p w L live (desk z V d D p₀ u h a).launch

namespace Grant
variable (g : Grant e s d N H M b t (2*m) z V U D p₀ u h a c f ρ π τ Q A₀ A)
    (v : Loaded e z V U d D p₀ u h a c f π τ Q A₀ A j Y)
    (k : Travel A' J L I φ₀ w live e s m c ρ π τ (signs (rowBits n d)) A₀ A)
include g v k

theorem briefing :
    Stroke.Briefing A' J L I φ₀ w live e s (desk z V d D p₀ u h a).launch
      v.live.hubs (Restart.outputs j Y) m := by
  have l := v.mounted (sub:=s) k.dead
  refine ⟨k.positive,k.active,k.valid,k.chart,k.limits,l,?_⟩
  apply l.first k.active (v.branch _ k.rates) k.valid
  obtain ⟨K,E,η,k₀,δ,back,eq⟩ := k.back
  exact (g.origin v).sound (v.laid rfl) v.board back eq l k.active

theorem ride (pos : 0 < j₀) :
    Stroke.Launched n (topForm A A₀) (completed f e) (job r p w L live z V d D p₀ u h a)
      (assigned (desk z V d D p₀ u h a) U) j₀ m :=
  (g.briefing v k).launch (g.armed v) pos

end Grant
end NR15.Flag.Rail
