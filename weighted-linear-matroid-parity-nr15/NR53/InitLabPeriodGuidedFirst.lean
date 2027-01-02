import NR53.InitLabPeriodGuidedAfter
import NR53.OrioleRootExterior
import NR53.InitLabPeriodDormant
import NR53.LapwingStageGates
import NR53.LapwingScreenPaired

/-! Regrouping the active axes preserves the ordinary pair addresses. The new singleton markers are read from the rebuilt display. -/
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

theorem completed_pair
    (u : Live (a₁:=a₁) τ₁ y c b (completed root τ₁) Y₁
      opt rank H N d D t ρ₀ y₀ R g₀ q₀ e₀)
    (z : Stock.scope R (others R g₀) = realm τ₁) :
    PairedRoots τ₁ c (completed root τ₁) := by
  obtain ⟨_,_,v⟩ := u.stage.image.casting
  have eq (i j) (h : Recording.label τ₁ i = Recording.label τ₁ j) :
      completed root τ₁ i = completed root τ₁ j := congrArg root h
  have m (i) : c.virtual i.val = c.virtual (completed root τ₁ i).val := v.marks i
  refine ⟨fun i j h => (m i).trans ((congrArg (fun a : Fin n => c.virtual a.val) (eq i j h)).trans
    (m j).symm),fun i _ j h => eq _ _ h,?_⟩
  intro i h p
  rw [← z] at h
  obtain ⟨k,_,f,g⟩ := u.visible i h p
  have b₀ : ticket τ₁ i k := (Mark.ticket_iff _ _).mpr (by rw [g];exact rfl)
  exact (Mark.same_ticket b₀ _).mp (by rw [g];exact f)

theorem Reentry.Armed.guided {w : Reentry F}
    (u : Reentry.Armed (a₁:=a₁) w τ₁ (completed root τ₁) Ω P opt rank H N R pieces) :
    Guided (a₁:=a₁) τ₁ w.restored w.stock (completed root τ₁) R
      (dummyRow τ₁) (mate τ₁) (Units τ₁) :=
  Guided.of_live u.live (fun _ => Iff.rfl) (mate_gate τ₁) (fun _ => rfl)
    (completed_pair u.live u.restaged.scope) rfl u.restaged.gates

/-! Read all gate data and paired leaf names from the initial chart and the projected upper stage. -/
section
variable {K₀ : Mat F r m} {weights : Fin m → ℤ} {L₀ : Prices r h} {i₁ : ↥(chosen r a₁.2) → Fin n}
  {r₀ H₀ : ℕ}

theorem Guided.first
    (src : Source K₀ weights (chosen m a₁.1) (chosen r a₁.2) τ₁ E s z₀)
    (ch : Branched.Chart K₀ weights (chosen m a₁.1) (chosen r a₁.2) L₀ z₀ R pieces g₀ q₀ i₁)
    (q : Verified (Branched.start z₀ 0) E (Recording.label τ₁) s) (z : r₀ ≤ n)
    (m₀ : Projection.Match n c (tables n r₀ D H₀ (Branched.start z₀ 0)))
    (inv : Projection.Inverse (Branched.start z₀ 0) E (Recording.label τ₁) r₀ D H₀ v₁) :
    let a := Branched.start z₀ 0
    let y := trimmed n (tables n r₀ D H₀ a) a
    let root := Bottom.readPin n y (Wedge.home R)
    Live (a₁:=a₁) τ₁ y c b root Y₁ opt rank H N d D 0 ρ₀ a R
      g₀ q₀ (fun j => q₀ (i₁ j)) →
    Guided (a₁:=a₁) τ₁ y c root R g₀ q₀ (fun j => q₀ (i₁ j)) := by
  intro a y root act
  obtain ⟨_,v⟩ := (src.raw ch).visible
  have label := Projection.gate_names src ch
  have l (j) : q₀ (gate τ₁ j) = Units τ₁ j :=
    (congrArg q₀ (src.filed.named ch j).2.symm).trans (label.2 j)
  have m := Projection.paired_roots q z m₀ inv (Phys.printed ch.stack.root.data).1 v
  exact Guided.of_live act label.1 l label.2 m rfl ch.aux.gates

end

end Bound

end NR53.Branched.Rescan.Period
