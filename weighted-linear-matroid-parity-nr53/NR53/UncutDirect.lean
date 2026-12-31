import NR53.UncutComplete

/-! Eliminate access to the whole future movie. The actual code consumes only the initial tuple or one pair of consecutive observations and the newly obtained tie report. Its time is bounded from above by the wrapper time. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Phys
open Finset Matrix Skew Skew.Hubs Front Wedge Classical
variable {F : Type} [Field F] {n : ℕ}
  {p s r : Fin n → ℤ} {h h' : Fin n → Pile F} {j i k : Fin n} {L G : Set (Fin n)}
  {a b root : Fin n → Fin n} {A B C : Matrix (Fin n) (Fin n) F} {c : Fin n → F}
  {u v : Fin n → Fin n → F} {x y : Fin n → F}
  {M N : (Fin n → F) →ₗ[F] (Fin n → F)}
variable {U H : Type} {D : Family F (Fin n) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin n)}
  {o : H → Prop} {t : ℕ}
variable [Fintype U] {E : R.Resolution}
variable [DecidableEq F] {z : Cabinet F} {f : Grid F} {b₀ m : ℕ}
namespace Uncut
open Front.Look
variable {v₀ : Held.Frame F} {b₁ : Pocket F} {w : Look R z P}
  {X : Type} {j₀ : ℕ}
open Held.Online Held.Online.Sweep
variable {d e : Held.Offset F} {α : Fin n → Fin n} {g₀ : Fin n → F}
  {v₁ : Held.Frame F} {r₀ : Tops F} {t₀ : ℕ}
open Held.Online.Flex
variable {p₀ u₀ : Mem ℕ} {g₁ : Mem Bool}
open Bands
variable {β : Fin n → Fin n} {slot : Mem ℕ}
open Held.Online.Flex.Mass
open Stages
open Windows.Pending (span)
variable {J : Issuer F} {Q S : Tape F} {l k₀ fee : ℕ}
variable {a₀ : Batch R z P} {i₀ i₁ : ℕ} {q q' : Command F} {g : Mem Bool}
variable {K₀ N₀ T₀ s₀ : ℕ}
open Alarm.Pilot (fetch message)
variable {δ : ℝ}
namespace Timeline
open Alarm
variable {p₁ : Alarm.Relay.Scan F} {c₀ : ℕ}
variable {a₃ : Track F} {g₃ : Device F} {a₄ : Film F} {s₃ : Pocket F}

structure Direct (g : Device F) : Prop where
  first : ∀ a, (g.first.run (firstArgs a)).1 = (g.input.run a).1 ∧
    (g.first.run (firstArgs a)).2 ≤ (g.input.run a).2
  next : ∀ a, (g.step.run (stepArgs a)).1 = (g.action.run a).1 ∧
    (g.step.run (stepArgs a)).2 ≤ (g.action.run a).2

theorem direct (F : Type) [Field F] [DecidableEq F] : ∃ g : Device F, Direct g := by
  obtain ⟨g⟩ := engine F
  obtain ⟨A,p,h⟩ := first_fixed (F:=F)
  obtain ⟨B,q,f⟩ := step_fixed (F:=F)
  let e : Device F := by
    exact ⟨g,.seq p g.first,.seq q g.step,A+B,by
      intro a z t y
      unfold Returns at *
      refine ⟨(p.run a).2+t,?_,by have : (p.run a).2 ≤ A := (h a).2;omega⟩
      simp only [Code.run,(h a).1,y],by
      intro a z t y
      unfold Returns at *
      refine ⟨(q.run a).2+t,?_,by have : (q.run a).2 ≤ B := (f a).2;omega⟩
      simp only [Code.run,(f a).1,y]⟩
  refine ⟨e,?_⟩
  constructor
  · intro a
    change (g.first.run (firstArgs a)).1 = ((p.seq g.first).run a).1 ∧
      (g.first.run (firstArgs a)).2 ≤ ((p.seq g.first).run a).2
    simp only [Code.run,(h a).1]
    exact ⟨trivial,Nat.le_add_left _ _⟩
  intro a
  change (g.step.run (stepArgs a)).1 = ((q.seq g.step).run a).1 ∧
    (g.step.run (stepArgs a)).2 ≤ ((q.seq g.step).run a).2
  simp only [Code.run,(f a).1]
  exact ⟨trivial,Nat.le_add_left _ _⟩

def reading (g : Device F) (a : Film F) (i : ℕ) := g.runAll.run (a,i)
def readingStep (g : Device F) (a : Film F) (i : ℕ) :=
  g.action.run ((a,i),(reading g a i).1)

theorem initial_eq :
    reading g₃ a₄ 0 = ((g₃.input.run a₄).1,(g₃.input.run a₄).2+1) := by
  simp only [reading,Device.runAll,Code.run,iterations,zero_add]

theorem step_eq : reading g₃ a₄ (i₀+1) =
    ((readingStep g₃ a₄ i₀).1,(reading g₃ a₄ i₀).2 + ((readingStep g₃ a₄ i₀).2+2)) := by
  simp only [readingStep,reading,Device.runAll,Code.run,iterations,zero_add,add_assoc]

theorem account_eq :
    (reading g₃ a₄ k₀).2 =
      (reading g₃ a₄ 0).2 + ∑ i ∈ Finset.range k₀, ((readingStep g₃ a₄ i).2+2) := by
  induction k₀ with
  | zero => simp
  | succ k h =>
    rw [step_eq,sum_range_succ]
    dsimp only
    rw [h,add_assoc]

end Timeline

end Uncut

end NR53.Phys
