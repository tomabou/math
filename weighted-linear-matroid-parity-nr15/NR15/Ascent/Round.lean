import NR15.Descent.Decay
import NR15.Descent.First
import NR15.Chain.Total
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Ascent

open NR53 NR53.Front NR53.Phys NR53.Repair NR15.Slope NR15.Meter NR15.Run
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n H N k d t R i₀ j₀ l b : ℕ}
  {i j r : Fin n} {x : Source F n} {S E U V : Set (Fin n)}
  {a a₀ a₁ a₂ : Bank.Old F n} {y y₀ y₁ : Panel F} {m f : Mem Bool}
  {p : Mouth.Scale} {book book' : Mem Bank.Page}
  {ι : Type*} {T : ι → ℝ}
open NR15.Pursuit
variable {A : Mem Chain.Strip} {B : Mem Chain.Strip}

open NR53.Wedge NR15.Bank NR15.Ridge NR15.Descent NR15.Handoff
variable {X : Type} {g : Actual.Middle.Target F X n}
  {b₀ b₁ b₂ : Bank.New F n} {s : Chain.Strip} {m₀ m₁ m₂ : Mem ℕ}
  {G G₁ G₂ : Matrix (Fin n) (Fin n) F} {L L₁ L₂ L₃ : List (Stroke F n)}
  {o h J Q w u l₀ w₀ z₀ z₁ j₁ j₂ t₁ t₂ : ℕ} {δ c₀ c₁ c₂ : ℝ}
  {κ : Spin.Archive F (Fin n)} {Z : List (Fin n)} {c : Deck F n} {σ : Fin n → ℤ}
  {D D₀ D₁ D₂ : Chain.Desk F} {χ : Fin n → Bool}

def low (p : Mouth.Scale) (S : Set (Fin n)) (L : List (Stroke F n)) :=
  Mouth.mass p S + Volume.lighter (placed p S) L
def missing (p : Mouth.Scale) (S : Set (Fin n)) (Z : List (Fin n)) (L : List (Stroke F n)) :=
  Volume.hits (placed p S) Z L

structure Round (x : Source F n) (g : Actual.Middle.Target F X n)
    (s : Chain.Strip) (a a₀ : Old F n) (i : Fin n) (t : ℕ)
    (b₀ b₁ : New F n) (L : List (Stroke F n)) (u : ℕ) : Prop where
  data : ∃ book E k m₀ G, Pursuit.Train x (cell a i) book 0 a a₀ i E k t ∧
    s = Descent.strip x a i book k ∧
    Chain.Process g book 0 k (a.slots i) a a₀ (cell a i) E t b₀ b₁ m₀ L G u

namespace Round
theorem make (w : Segment x a a₀ i t s) (f : x.color = g.color) (q : Good g a₀ b₀) :
    ∃ b₁ L u, Round x g s a a₀ i t b₀ b₁ L u := by
  obtain ⟨book,E,k,j,e⟩ := w.data
  have r := j.path
  rw [f] at r
  obtain ⟨_,_,_,_,_,v⟩ := r.run q
  exact ⟨_,_,_,⟨_,_,_,_,_,j,e,v⟩⟩

variable (q : Round x g s a a₀ i t b₀ b₁ L u)
include q

theorem plan : Segment x a a₀ i t s := by
  obtain ⟨_,_,_,_,_,v,e,_⟩ := q.data
  exact ⟨_,_,_,v,e⟩

theorem top : Good g a b₁ := by
  obtain ⟨_,_,_,_,_,_,_,v⟩ := q.data
  exact v.finish

theorem course : Crown.Course g.color (deck n b₀.state) (deck n b₁.state) L
    (leafPrice n b₀.state) (leafPrice n b₁.state) := by
  obtain ⟨_,_,_,_,_,_,_,v⟩ := q.data
  exact v.effect.story.axis

theorem large : x.scale.2.2 < Mouth.mass x.scale (cell a i) := by
  obtain ⟨_,_,_,_,_,v,_⟩ := q.data
  exact v.first.high
end Round


end NR15.Ascent
