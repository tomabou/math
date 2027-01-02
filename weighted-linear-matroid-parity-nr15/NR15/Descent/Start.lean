import NR15.Descent.Pay

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Descent

open NR53 NR53.Front NR53.Phys NR53.Repair NR15.Slope NR15.Meter NR15.Run
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n H N k d t R i₀ j₀ l b : ℕ}
  {i j r : Fin n} {x : Source F n} {S E U V : Set (Fin n)}
  {a a₀ a₁ a₂ : Bank.Old F n} {y y₀ y₁ : Panel F} {m f : Mem Bool}
  {p : Mouth.Scale} {book book' : Mem Bank.Page}
  {ι : Type*} {T : ι → ℝ}
open NR15.Pursuit
variable {v v' : Pursuit.Job F} {A : Mem Chain.Strip}

def finished (x : Source F n) (a : Bank.Old F n) :=
  ∀ i, ¬Hot x.scale x.hit a i

structure Valid (x : Source F n) (m : Mem Bool) (y : Panel F) (a : Bank.Old F n) : Prop where
  state : x.State a
  shown : Screen x.color a y
  marks : Handoff.Marked x.hit m

namespace Valid
variable (q : Valid x m y a)
include q

theorem width : size (ask x m y) = n := q.shown.board.width

theorem chosen : (choose (ask x m y) = 0 ∧ finished x a) ∨
    (∃ i : Fin n, choose (ask x m y) = i.val+1 ∧ Hot x.scale x.hit a i) := by
  have s : Handoff.Marked Set.univ (fun _ => true) (n:=n) := fun _ => iff_of_true rfl trivial
  rcases located q.shown.board q.marks s x.scale 0 with ⟨e,u⟩|⟨i,e,h⟩
  · refine .inl ⟨e,fun i g => u i ⟨g,trivial,?_⟩⟩
    have := g.high
    omega
  exact .inr ⟨i,e,h.toHot⟩

theorem ready (h : Hot x.scale x.hit a i) :
    Pursuit.Ready x (cell a i) m (page y.1 i.val).1 y a := by
  obtain ⟨_,r,_⟩ := q.state.forest
  have g := Slope.layer r q.shown h.live (q.state.space h)
  obtain ⟨_,u,_,l⟩ := g.actual
  refine ⟨q.state,q.shown,q.marks,?_,?_⟩
  · rw [l]
    exact u.masked
  intro j k e
  change a.owner j = a.owner i ↔ a.owner k = a.owner i
  rw [e]

omit q in
theorem lead (h : Hot x.scale x.hit a i) : Lead x a (cell a i) i := by
  refine ⟨h,rfl,?_⟩
  have b : x.scale.2.2 < Mouth.mass x.scale (cell a i) := h.high
  unfold weight
  omega

theorem start (h : Hot x.scale x.hit a i) :
    load (ask x m y,i.val+1) =
      issue x (cell a i) m (page y.1 i.val).1 y 0 empty (i.val+1) := by
  have w : length (ask x m y,i.val+1) = Mouth.mass x.scale (cell a i) :=
    Slope.mass (p:=x.scale) (m:=m) (f:=fun _ => true) (t:=0) q.shown.board i
  unfold load
  rw [w]
  rfl
end Valid

end NR15.Descent
