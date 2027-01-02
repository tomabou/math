import NR53.InitLabPeriodRenewLive
import NR53.InitLabPeriodGateOld
import NR53.LapwingScreenNames
import NR53.InitLabPeriodRenewMirror

/-! Data needed to restart a live search at an arbitrary instant of a period. -/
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
variable {rank : ℕ} {U' V' : Type} [Fintype U'] {D' : Family F (Fin n) U'} {R' : Hubs D' V'}
  {pieces' : V' → FamilyOut F (Fin n)}

structure Guided (τ : Reprice.Task (Ordinary.Name m (chosen r a₁.2)) n)
    (y : Cabinet F) (c : Stock F) (root : Fin n → Fin n)
    {U V : Type} [Fintype U] {D₀ : Family F (Fin n) U} (R : Hubs D₀ V)
    (g₀ : Fin n → Prop) (q₀ : Fin n → Fin n) (e₀ : ↥(chosen r a₁.2) → Fin n) : Prop where
  dummies : ∀ i, g₀ i ↔ dummyRow τ i
  marker : ∀ j, q₀ (gate τ j) = Units τ j
  units : ∀ j, e₀ j = Units τ j
  head : ∀ j, y.1.1.1.1.2.1 (Units τ j).val = (gate τ j).val
  scope : Stock.scope R (others R g₀) = Restart.realm τ
  named : PairedRoots τ c root
  gates : GateFacts τ (leafPrice n (c.strip y)) (Stock.axisPrice n y)
    (Stock.columns n y) (matrixForm D₀.form)

theorem Guided.of_live
    (u : Live (a₁:=a₁) τ₁ y c b root Y₁ opt rank H N d D t ρ₀ y₀ R g₀ q₀ e₀)
    (a : ∀ i, g₀ i ↔ dummyRow τ₁ i)
    (l : ∀ j, q₀ (gate τ₁ j) = Units τ₁ j)
    (m : ∀ j, e₀ j = Units τ₁ j)
    (p : PairedRoots τ₁ c root)
    (clock : y.1.1.2.1 = 0) (g : AllGates D₀ g₀) :
    Guided (a₁:=a₁) τ₁ y c root R g₀ q₀ e₀ := by
  refine ⟨a,l,m,?_,entry_scope u.stage.request a m,p,observed_gates u.stage a m clock g⟩
  intro j
  have h := (a (gate τ₁ j)).mpr ⟨j,rfl⟩
  have v : R.ofAxis (q₀ (gate τ₁ j)) = R.ofAxis (gate τ₁ j) :=
    (u.stage.request.display.single _ h).mate.1
  have k : R.hub (R.ofAxis (gate τ₁ j)) = gate τ₁ j := u.stage.request.display.head _ h
  obtain ⟨_,w⟩ := u.stage.image.branches
  rw [w.root.data.hub,← l,v,k]

/-! The physical head of each singleton is restored from the new hub data. The labels of the leaves do not depend on elapsed time. -/
theorem Guided.after
    (p : Guided (a₁:=a₁) τ₁ (Branched.start z₀ 0) c root R g₀ q₀ e₀)
    (j : Motion z₀ root R pieces g₀ q₀ R' pieces')
    (u : Live (a₁:=a₁) τ₁ (Branched.start (moved z₀ 1) 0) c b root Y₁
      opt rank H N d D (t+2) ρ₀ y₀ R' g₀ q₀ e₀) :
    Guided (a₁:=a₁) τ₁ (Branched.start (moved z₀ 1) 0) c root R' g₀ q₀ e₀ :=
  Guided.of_live u p.dummies p.marker p.units p.named j.settled.clock j.raw.gates

end Bound

end NR53.Branched.Rescan.Period
