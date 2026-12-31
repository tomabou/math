import NR53.InitLabPeriodExpandedDepot
import NR53.InitLabPeriodLeafOrigin
import NR53.InitLabPeriodSurround
import NR53.OrioleRootFrame
import NR53.InitLabPeriodUnseed

/-! Insert one marker for each hidden leaf and preserve both the shelf interpretation and the operator on every axis. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Period
open Matrix Finset Skew Wedge Spin Spin.Deferred Front Phys Refill Restitch
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n m d h o k r : ℕ}
  {i j : Fin n} {x : Refill.File F} {a : Bool} {v : Fast.Ranges} {name tip : Mem ℕ}
  {π s p : Fin n → ℤ} {root ρ ν : Fin n → Fin n} {L : Set (Fin n)}
  {α : Spin.Structure (Fin n)} {X : Upper (Fin n)}
  {P : FamilyOut F (Fin n)} {C : Form F (Fin n → F)}
  {B : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {ι : Type*} {T : ι → ℝ}
open Packing Ordinary Recovery.Extract Substitute.Pool
variable {S : Selection r} {τ : Reprice.Task (Ordinary.Name m S) n} {b : Addr}
open Phys.Reader Skew.Hubs
variable {β : Spin.Structure (Fin n)} {f : Fin n → Fin n}
    {J : Set (Fin n)} {G : Fin n → FamilyOut F (Fin n)}
    {E : Matrix (Fin n) (Fin n) F} {l : ℤ} {v₀ : Fin n → F}
open Wedge.Recover
variable {M : Mem ℕ} {c : Stock F} {mask : Mem Bool}
  {Y : Tagged F (Fin n) (Fin m)} {γ : Fin n → Bool} {W : Finset (Fin n)}
  {l₀ : IndexStack F} {α₀ : Fin n → Fin m → Prop}
variable {len : Mem ℕ} {D t H N : ℕ}
variable {K : Set (Fin n)} {δ : ℝ}
variable {real : Mem ℕ} {y y₀ : Cabinet F}
open Restart
variable {Ω : Form F (Fin n → F)} {i₂ : Fin n} {u₀ : Mem F} {i₀ : ↥S}
namespace Bound
namespace Expanded
variable (z : Expanded τ x X root p P B Ω f G)

section

include z

theorem markers (w : Marking x n mask len) (k : Fin n) (e : f k = k) :
    AtBase mask x.root len (x.pile n x.count) k (Reader.part f k) := by
  refine ⟨?_,fun _ _ => w.uniform _,fun _ _ => w.rate _,fun _ _ => w.positive _⟩
  intro i h
  rw [← ((z.part _ e).live _ h).head]
  exact (initial_key _ _ _).symm

theorem staged (a : Restart.Marks τ u₀) (g : UniformGate τ x.rows)
    (w : Marking x n mask len) :
    Stacked z.hubs (deposited n x mask len (Branched.start (Restart.depot x b u₀) 0)) (outputs f G) := by
  have e := z.stacked (b:=b) a g
  refine ⟨e.root,e.clean,?_⟩
  rw [deposited_piles z.size]
  change Loaded z.hubs (Front.paint n (Branched.start (Restart.depot x b u₀) 0).1.1)
    (evalAt n x.fees) _ _
  rw [Restart.paint,z.price]
  intro k
  rw [z.hub_part k]
  have h := z.part _ k.property
  exact anchor_shelf h.shelf (Refill.odd _ _) (fun _ m => (h.past _ m).1) (z.markers w _ k.property)

theorem view (w : Marking x n mask len) :
    Phys.View (topForm Ω B) root
      (piles n (deposited n x mask len y)) (Wedge.home z.hubs)
      (Restart.family τ Ω f).B (fun i => Spin.mat B (axis F i)) := by
  rw [deposited_piles z.size]
  exact ⟨z.fixed,fun _ e => anchor_tree (z.part _ e).tree (z.markers w _ e),
    fun _ _ d => z.end_cross (fun m => d (z.group _ _ m))⟩

end

/-! Reading the deepest saved key recovers the same owner before and after insertion of the hidden marker. -/
section

include z

theorem root_name (w : Marking x n mask len) :
    Bottom.readPin n (deposited n x mask len y) (Wedge.home z.hubs) = root := by
  funext i
  apply Fin.ext
  have a := (Bottom.read (z.view (y:=y) w) i).1
  unfold Bottom.readPin
  rw [← a,deposited_piles z.size,← z.label]
  change savedName (anchor mask x.root len i.val (x.pile n x.count i)) (f i).val 0 = _
  unfold anchor
  split
  · rw [savedName,seedPath_height,ite_eq_right (by omega),anchored_bottom]
    rfl
  rw [← (z.live i).head]
  exact initial_key _ _ _

theorem prices (a : Restart.Marks τ u₀) (g : UniformGate τ x.rows) :
    leafPrice n (Branched.start (Restart.depot x b u₀) 0) = origins x n := by
  let y := Branched.start (Restart.depot x b u₀) 0
  have h : currentPin n y = f := (Phys.printed (z.stacked (b:=b) a g).root.data).1
  unfold leafPrice
  rw [h,z.decode]
  change startPrices (x.pile n x.count) f (evalAt n x.fees) = _
  rw [z.price]
  exact funext fun i => (z.past i).2.symm

theorem active :
    Stock.scope z.hubs (others z.hubs (dummyRow τ)) = X.zone := by
  rw [z.area]
  ext i
  exact (z.active_iff i).symm

theorem at_root : matrixForm (Restart.family τ Ω f).form = Ω := matrix_read _

end

end Expanded
end Bound

end NR53.Branched.Rescan.Period
