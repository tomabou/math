import NR15.Root.HaulWin

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Board
open NR53 NR15.Run Finset NR15.Root.Flag
open NR15.Root.Index (Job)
open NR15.Root.Fieldwork
open NR53.Wedge
open NR15.Root.DNS NR15.Root.DNS.Spine NR15.Root.DNS.RangeCheck NR15.DP NR53.Skew Matrix Module Schur
variable {F I J : Type} [Field F] [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  {Y : J → Type} [∀ i, Fintype (Y i)] [∀ i, DecidableEq (Y i)]
  {a b c o : ∀ i, Y i} {rank : ∀ i, Y i → ℕ} {i j : J} {k : I} {X : Finset J} {Z U W : Finset I}
  {M : Matrix (Plain I Y) (Plain I Y) F}
  {K B : Matrix (Axis I Y) (Axis I Y) F} {χ : Axis I Y → Bool}
  {S T Q D E G : Finset (Axis I Y)} {x y z : Axis I Y} {h p : Axis I Y → Axis I Y}
open Stroll Marks
variable [DecidableEq F] {ι : Axis I Y → ℕ} {s : Stack} {v : Cargo.Desk F}
    {l : List (Axis I Y)} {R V H P : Finset ℕ}
    {m n k₀ p₀ q₀ p₁ q₁ N : ℕ}
    {u u₁ u₂ u₃ : Place (Axis I Y) F}
    {permit : ℕ → Finset (Axis I Y) → Prop}
    {d₀ : Diary F} {c' : Cargo.Canvas F} {D' : Port.Factors F} {mask : Mem Bool}

open Haul Gate.Track
variable {kit : Kit} {level : Level} {cache cache' : Cache F} {rep : Gate.Horizon.Report F}
    {P₀ : Finset ℕ} {p₂ q₂ k₁ r X₀ : ℕ} {ε : ℝ}

variable (u₂' : Win K rank o a h W ι χ D N permit v kit u u₂ u₁ p₁ q₁ p₀ q₀ Q i x P H rep k₀ m)
include u₂'

theorem Win.march :
    March K h (priority I rank) ι χ (namesOf Y W) D N permit v u u₁ p₀ q₀ := by
  obtain ⟨_,_,q,rfl,rfl⟩ := u₂'.tail
  exact u₂'.head.trans q

theorem Win.panel :
    let b := keepAt u₁ rep.2.1.2
    Display.Panel ι χ v.1.2 (Cargo.notes u₂.c) u₂.e H (u₂.V ∩ H) u₂.g b ∧
      Display.Labels ι χ v.1.2 u₂.e H u₂.g b (Cargo.book u₁.c) ∧
      Display.Focus b (Pipe.plus u₂.g H) (Cargo.tick u₂.c) ∧
      ∀ j ∈ Pipe.plus u₂.g H, j < Cargo.mass u₂.c := by
  obtain ⟨_,_,q,_,_⟩ := u₂'.tail
  have y := u₂'.head.stop.rack.packed.shot.transfer q.motion.stride.flow.span.toFuture le_rfl
  exact y.trim u₂'.reply.settled u₂'.hit.live u₂'.hit.lit

theorem Win.layout :
    Display.Layout (keepAt u₁ rep.2.1.2) (Cargo.book u₁.c) (Cargo.tick u₁.c) (Cargo.cap u₁.c) := by
  obtain ⟨_,_,q,_,_⟩ := u₂'.tail
  exact q.stop.rack.packed.layout.trim u₂'.reply.settled

theorem Win.serial : decision rep = k₀+1 := by
  rw [u₂'.reply.result,u₂'.hit.trial.result]

def rollback (d : Diary F) (rep : Gate.Horizon.Report F) :=
  d.2 (decision rep - 1)
theorem Win.rollback : Board.rollback u₁.d rep = u₂.c := by
  rw [Board.rollback,u₂'.serial,Nat.add_sub_cancel,u₂'.hit.trial.note]

theorem Win.prefix :
    rep.1.1.1 = (Cargo.mass u₂.c,k₀+1) :=
  u₂'.reply.found.chosen.result.trans u₂'.hit.trial.result

theorem Win.current : Gate.Horizon.current (Cargo.panel u₁.c) rep = keepAt u₁ rep.2.1.2 :=
  u₂'.reply.current

end NR15.Root.Board
