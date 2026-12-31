import NR53.InitLabPeriodArmed
import NR53.InitLabPeriodPointer
import NR53.OrioleRootFrame
import NR53.HistoryWalk

/-! One numerical walk preserves the base form and the name at level zero, including at an opening or a removal of the current frame. -/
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
variable {a₁ : Ordinary.Answer} {opt : ℕ × ℕ × Bool}
   {τ₁ : Reprice.Task (Ordinary.Name m (chosen r a₁.2)) n}
variable {U V : Type} [Fintype U] {D₀ : Family F (Fin n) U} {R : Hubs D₀ V}
    {pieces : V → FamilyOut F (Fin n)}
    {g₀ : Fin n → Prop} {q₀ : Fin n → Fin n} {e₀ : ↥(chosen r a₁.2) → Fin n}
    {t₁ : Palette n m} {val₀ : Mem ℕ} {Y₁ : Tableau F}
variable {z₀ : Depot F} {stepCount : ℕ} {ρ₀ : Fin n → ℕ}
    {k₁ : Fin n} {h₁ h₂ g₁ g₂ : Pile F} {π₁ π₂ : ℤ} {a₂ : Bool}
    {u g : Fin n → Pile F} {v₁ : Fin n → Fin n → F}
    {shape : Fin n → Spin.Structure (Fin n)} {span₀ : Fin n → ℕ}

structure OnBoard (E : Matrix (Fin n) (Fin n) F) (root : Fin n → Fin n) (y : Cabinet F) :
    Prop where
  visible : ∃ v, Phys.View E root (piles n y) (currentPin n y) (entries n y) v
  good : ∀ i, TrueDepth (piles n y i)
  pin : ∀ i : Fin n, pointed y i.val 0 = (root i).val

theorem on_board (a : InputOK R y.1.1.1.1)
    (v : Phys.View E root (piles n y) (Wedge.home R) D₀.B v₁)
    (t : ∀ i, TrueDepth (piles n y i))
    (e : Bottom.readPin n y (Wedge.home R) = root) :
    OnBoard E root y := by
  refine ⟨?_,t,?_⟩
  · rw [(printed a).1,(printed a).2]
    exact ⟨_,v⟩
  intro i
  rw [pointed,a.hub]
  exact (Bottom.read v i).1.trans (congrArg Fin.val (congrFun e i))

theorem OnBoard.walk (a : OnBoard E root y) (w : Front.Walk R y pieces y₀) :
    OnBoard E root y₀ := by
  induction w with
  | stop => exact a
  | step w _ ih =>
    obtain ⟨v,e⟩ := a.visible
    rw [(printed w.state.root.data).1,(printed w.state.root.data).2] at e
    apply ih
    refine ⟨?_,StepView.next_depth w a.good,fun i =>
      (hop_pointer w i (a.good _) (Nat.zero_le _) (Nat.zero_le _)).symm.trans (a.pin i)⟩
    rw [(printed w.next.root.data).1,(printed w.next.root.data).2]
    exact StepView.fresh w e

theorem OnBoard.view (a : OnBoard E root y) (d : InputOK R y.1.1.1.1) :
    (∃ v, Phys.View E root (piles n y) (Wedge.home R) D₀.B v) ∧
    Bottom.readPin n y (Wedge.home R) = root := by
  have q := a.visible
  rw [(printed d).1,(printed d).2] at q
  refine ⟨q,?_⟩
  obtain ⟨v,t⟩ := q
  funext i
  have h := a.pin i
  rw [pointed,d.hub] at h
  exact Fin.ext ((Bottom.read t i).1.symm.trans h)

end Bound

end NR53.Branched.Rescan.Period
