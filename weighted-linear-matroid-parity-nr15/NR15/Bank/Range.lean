import NR15.Bank.Signal

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Bank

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
open Classical
variable {w : Look A z P}
variable {L₁ L₂ : List (Stroke F n)} {r₀ : Stroke F n}
variable {π ρ σ γ : Fin n → ℤ} {χ : Fin n → Bool}
open NR15.Crown NR15.Handoff
variable {S E : Set (Fin n)} {g g' : Fin n → Fin n}
  {ξ η : ℕ → Fin n → F} {m₀ : Mem ℕ}

variable {V W : ℕ → Fin n → F} {w₀ : Add r δ μ o ξ η}


/-- Columns r through r+l-1 are stored starting at index o. -/
def Window (V : ℕ → Fin n → F) (v : Grid F) (r o l : ℕ) :=
  ∀ k < l, ∀ i : Fin n, v i.val (o+k) = V (r+k) i

variable {a₀ b₀ : ℕ}

theorem Window.more (h₀ : Window V v a₀ o (l+k)) :
    Window V v (a₀+l) (o+l) k := by
  intro j e i
  rw [Nat.add_assoc,Nat.add_assoc a₀]
  exact h₀ (l+j) (Nat.add_lt_add_left e _) i

theorem Window.less (h₀ : Window V v a₀ o l) (e : k ≤ l) : Window V v a₀ o k :=
  fun j v => h₀ j (v.trans_le e)

def stripe (v : Grid F) (n o l : ℕ) := rectangle n l fun i j => v i (o+j)

theorem Window.read (h₀ : Window V v a₀ o l) :
    Mouth.Lists (stripe v n o l) n l (fun k => V (a₀+k)) := by
  intro i j a m
  rw [stripe,rectangle_in _ j m,h₀ _ m]

theorem Window.all (e : Mouth.Lists v n l V) : Window V v 0 0 l := by
  intro k h i
  simp only [Nat.zero_add,e i i.isLt k h]

def signal (n o : ℕ) (f : Mem Bool) (v : Grid F) :=
  tab (0:F) n fun i => if f i then v i o else 0

def emit (x : Fin n → F) := tab (0:F) n fun i => if h : i < n then x ⟨i,h⟩ else 0

theorem Window.select (h₀ : Window V v a₀ o 1)
    (w₀ : Add r δ μ a₀ ξ η) (v₀ : Reads μ η D V) (e : Internal r.child D)
    (g₀ : Dawn.Mask r f) :
    signal n o f v = emit (D *ᵥ r.source) := by
  unfold signal emit
  funext j
  by_cases y₀ : j < n
  · rw [tab_in _ _ y₀,tab_in _ _ y₀,dite_eq_left y₀]
    let i : Fin n := ⟨j,y₀⟩
    split
    next h =>
      exact (h₀ 0 (by decide) i).trans (v₀.sample w₀ e ((g₀ i).mp h))
    next h => exact (Reads.zero (i:=i) e (fun u => h ((g₀ i).mpr u))).symm
  · rw [tab_out _ _ (le_of_not_gt y₀),tab_out _ _ (le_of_not_gt y₀)]


end NR15.Bank
