import NR15.Ridge.Come

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Ridge

open NR53 NR53.Front Skew Skew.Hubs Wedge Phys
open NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Middle
open NR15.Tide
variable {F : Type} [Field F] [DecidableEq F] {n k l m : ℕ}
  {U H Y : Type} [Fintype U] [Fintype H] {B : Family F (Fin n) U} {A : Hubs B H}
  {P : H → FamilyOut F (Fin n)} {q : Fin n → Y}
  {z z' : Cabinet F} {f : Mem Bool} {i j : Fin n}
  {ι : Type*} {price : ι → ℝ}
open Matrix
variable {X : Type} {τ : Reprice.Task X n} {R T : ℕ} {v v' : Grid F}
  {r : Layer F n} {e : NR53.Repair.Actual.Middle.Segment} {x : Fin n → F}
  {K C D G : Matrix (Fin n) (Fin n) F} {root : Fin n → Fin n}
  {M N : (Fin n → F) →ₗ[F] (Fin n → F)}

variable {a b c : Deck F n} {d t o : ℕ} {u y : Fin n → F} {i₀ : Fin n}
  {p s : Fin n → ℤ} {L : Set (Fin n)} {h h' : Fin n → Pile F} {P₀ : FamilyOut F (Fin n)}
  {l₀ : List (Cabinet F)}
variable {δ μ : Fin n → ℕ}
open Classical
variable {w : Look A z P}

theorem back (w : Look A z P) (x : Fin n → F) :
    Sends (crest w) (fall w) (TickMatrix w *ᵥ x) (slide w.guide *ᵥ x) := by
  intro i
  rw [TickMatrix,← mulVec_mulVec,unfold_apply,fall,add]
  split
  next h =>
    simp only [lower,(open_yes w h).2]
    rfl
  next h =>
    rw [(open_no w h).2,zero_mul,add_zero]
    rfl

def atDepth (a : Deck F n) (x : Fin n → F) (t : ℕ) (i : Fin n) :=
  lower a x (high a i-t) i

theorem bridge (w : Look A z P) (v : ∀ i, TrueDepth (piles n z i))
    (l : t ≤ high (deck n z) i) (l' : t ≤ high (deck n (hopBack z)) i) (x : Fin n → F) :
    atDepth (deck n z) x t i = atDepth (deck n (hopBack z)) (TickMatrix w *ᵥ x) t i :=
  ((upward w v).balanced (pull w x) l).symm.trans ((down w v).balanced (back w x) l')

theorem never (w : Look A z P) (i : Fin n) : swell w i = 0 ∨ fall w i = 0 := by
  by_cases e : Recording.newFrame w.guide i
  · have f : ¬release w i := fun u =>
      (by have y := ((StepView.marked w i).mp u).1;have x := e.1;omega)
    exact .inr (ite_eq_right f)
  exact .inl (ite_eq_right e)

structure Swap (a b c : Deck F n) (δ μ : Fin n → ℕ) : Prop where
  up : Bump a c δ
  down : Bump b c μ
  fixed : ∀ i, c.pin (c.pin i) = c.pin i
  exclusive : ∀ i, δ i = 0 ∨ μ i = 0

theorem both (w : Look A z P) (v : ∀ i, TrueDepth (piles n z i)) :
    Swap (deck n z) (deck n (hopBack z)) (crest w) (swell w) (fall w) :=
  ⟨upward w v,down w v,w.guide.stage.fixed,never w⟩

theorem Swap.reverse (h : Swap a b c δ μ) : Swap b a c μ δ :=
  ⟨h.down,h.up,h.fixed,fun i => (h.exclusive i).symm⟩


end NR15.Ridge
