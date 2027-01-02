import NR15.WP.Send

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.WP
open NR53 NR15.Run NR15.DP Finset
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {X Y Z : Type}
  {R V S P Q D E H U : Finset ℕ} {A : Columns F}
  {a b c d v w : Col F} {i j k l m n : ℕ} {x y t : F}
  {h u : ℕ} {s r : ℕ → ℕ} {γ χ : ℕ → Bool} {β η : Bool}


open Run.Flow Atlas
variable {B : ℕ} {chan : Channel F Z} {conf : Source.Params} {z z' : Z}
  {p q o : Atlas R V A} {root : ℕ} {r₀ r₁ : Reply F} {L W : List (Action F)}
  {act₀ : Action F} {x₁ x₂ : Head F} {pair : Duo F}
variable {T : Caps} {C : Cut V R A}
variable {mn mx k' i' j' : ℕ} {rows : Rows} {d₀ : Heap} {ref₀ ref₁ : Ref F}
  {v₀ : Vector F} {μ : Span} {sens : Sensor F X} {base : X}

namespace Front
open WP.Union

open Stack
variable {s₀ s₁ s₂ : State F X} {job : Job F} {w₀ : Word F X} {d₁ : Queue F} {m₀ : Msg F}
  {result : Measure.Answer F} {l₀ l₁ l₂ : List (Job F)}

variable {mode : Mode X} {ρ K : ℝ} {bound : Rate (State F X)}
  {y₁ y₂ : Z × Hub F}

def childJobs (a b : ℕ) (f : Ref F) (r : Measure.Answer F) (L : List (Job F)) :=
  let l := post (endCall F) :: L
  let i := Measure.row r
  let j := ask F i b
  let t := post (nextCall F)
  if Measure.split r then
    if Measure.reverse r then j :: t :: repeatJob a i f (Measure.left r) :: l
    else repeatJob a i (Measure.child r) (Measure.left r) :: t :: j :: l
  else l

theorem child_repr :
    children i j ref₀ result (Stack.repr (endJob F) l₀) =
      Stack.repr (endJob F) (childJobs i j ref₀ result l₀) := by
  unfold childJobs children
  dsimp only
  split_ifs <;> rfl

def trial (v : Sensor F X) (s : State F X) (i j : ℕ) (f : Ref F) (u : ℕ) :=
  Measure.run v (testData s i j f u)
def notice (s : State F X) (j : ℕ) (x : Measure.Answer F) :=
  if Measure.coeff x = 0 then blank F else warm s j

theorem branch_step (h : chan.Laws) (a : result = trial sens s₀ i j ref₀ m)
    (e : m ≤ weight s₀ i) (g : Sent chan y₁ (notice s₀ j result) y₂ k) :
    Process sens bound chan s₀ (proc i j ref₀ m :: l₀) y₁ s₀
      (post (branch s₀ i j result) :: childJobs i j ref₀ result l₀)
      y₂ (due m result / rate s₀+1+k) := by
  refine g.lift h ?_
  change write s₀ i j ref₀ m (Stack.repr (endJob F) l₀) (trial sens s₀ i j ref₀ m) = _
  rw [← a,write,child_repr,min_eq_left e]
  rfl

theorem due_recur (a : result = trial sens s₀ i j ref₀ m) (e : m ≤ weight s₀ i) :
    due m result + Measure.left result = m + 1 + 2 * Measure.extra result := by
  have u := Measure.work_amort sens (testData s₀ i j ref₀ m)
  change _ + Measure.left (trial sens s₀ i j ref₀ m) ≤ min m (weight s₀ i) + 1 +
    2 * Measure.extra (trial sens s₀ i j ref₀ m) at u
  rw [← a,min_eq_left e] at u
  unfold due;omega

theorem due_toll (a : result = trial sens s₀ i j ref₀ m)
    (e : m ≤ weight s₀ i) :
    (due m result / rate s₀+1)*rate s₀ + Measure.left result ≤
      m+1+2*Measure.extra result+rate s₀ := by
  rw [← due_recur a e,Nat.succ_mul]
  have x := Nat.div_mul_le_self (due m result) (rate s₀)
  omega

theorem paid_extra (a : result = trial sens s₀ i j ref₀ m)
    (g : Measure.Given sens (testData s₀ i j ref₀ m) R V γ rows mn mx s k b c β η) :
    Measure.extra result = if Measure.coeff result = 0 then 0 else weight s₀ i+1 := by
  rw [a,trial,Measure.extra_eq]
  have w := g.ready.main.1
  unfold Measure.overlap Measure.run
  split
  next z => rw [ite_eq_right (w.mpr z)];rfl
  next z => rw [ite_eq_left (not_ne_iff.mp (mt w.mp z))]

end Front
end NR15.WP
