import NR15.Ridge.Stable
import NR53.RapidWalk
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Crown

open NR15.Ridge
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
  {r : NR53.Repair.Actual.Middle.Layer F n} {e : NR53.Repair.Actual.Middle.Segment} {x : Fin n → F}
  {K C D G : Matrix (Fin n) (Fin n) F} {root : Fin n → Fin n}
  {M N : (Fin n → F) →ₗ[F] (Fin n → F)}

variable {a b c : Deck F n} {d t o : ℕ} {u y : Fin n → F} {i₀ : Fin n}
  {p s : Fin n → ℤ} {L : Set (Fin n)} {h h' : Fin n → Pile F} {P₀ : FamilyOut F (Fin n)}
  {l₀ : List (Cabinet F)}
variable {δ μ : Fin n → ℕ}
open Classical NR15.Ridge
variable {w : Look A z P}
variable {L₁ L₂ : List (Stroke F n)} {r₀ : Stroke F n}
variable {π ρ σ γ : Fin n → ℤ} {χ : Fin n → Bool}

def Sums (a : Deck F n) := ∀ i, Pile.Sums i.val (a.pole i)

def cached (h : Pile F) (d : ℕ) := (cell h d).2.2.2.2

def base (a : Deck F n) (π : Fin n → ℤ) (d : ℕ) (i : Fin n) :=
  let m := cached (a.pole i) d
  π i - ((m.1:ℤ) - 2*m.2.1)

def depot (a : Deck F n) (d : ℕ) (i : Fin n) :=
  ((cached (a.pole i) d).1:ℤ)

def quoted (z : Cabinet F) (γ : Fin n → ℤ) (i : Fin n) := leafPrice n z i - γ i

theorem home (w : Look A z P) (t : Recording.newFrame w.guide i)
    (u : Sums (deck n z)) :
    base (deck n (hopBack z)) (quoted (hopBack z) γ) 0 i = z.1.1.1.2 i.val - γ i := by
  have b : ¬release w i := fun e =>
    (by have y := ((StepView.marked w i).mp e).1;have x := t.1;omega)
  have v : (deck n (hopBack z)).pole i =
      Pile.add (piles n z i) (elapsed z) (Wedge.home A i).val
        (w.guide.coeff i) (Repair.printed z) i.val := by
    unfold Ridge.release at b
    rw [end_pile w,Peel.pile,ite_eq_right b]
    exact Recording.push_at _ _ t
  have h : leafPrice n (hopBack z) i = leafPrice n z i := by
    rw [StepView.quote w,Recording.shift,ite_eq_right (fun e => e.2 t),add_zero]
  have j : cached ((deck n (hopBack z)).pole i) 0 =
      Pile.accumulate (piles n z i) i.val (Wedge.home A i).val (w.guide.coeff i) := by
    rw [v]; simp [cached,Ridge.cell,Pile.add]
  have p : Pile.Sums i.val (piles n z i) := u i
  have a : currentPin n z = Wedge.home A := start_pin w
  rw [base,j,quoted,h,leafPrice,a]
  change originalPrice i (Wedge.home A i) (z.1.1.1.2 i.val) (piles n z i) - γ i - _ = _
  rw [← p.cash_eq]
  unfold Pile.cash Pile.accumulate Phys.adjust
  split <;> dsimp <;> omega

theorem fixed_leaf (w : Look A z P) (v : ∀ i, TrueDepth (piles n z i))
    (d : 0 < high (deck n z) i) :
    quoted (hopBack z) γ i = quoted z γ i := by
  have e : (piles n z i).1 ≠ 0 := fun t => d.ne' ((v i).head.mp t)
  rw [quoted,StepView.quote w,Recording.shift,ite_eq_right (fun g => e g.1),add_zero]
  rfl


end NR15.Crown
