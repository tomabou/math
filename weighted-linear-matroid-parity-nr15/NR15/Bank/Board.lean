import NR15.Bank.Range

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


/-- A cut of the old forest in the proof. Its matrix and pending signals are ghost values. -/
structure Old (F : Type) [Field F] (n : ℕ) where
  owner : Fin n → Fin n
  price : Fin n → ℤ
  pile : Fin n → Pile F
  matrix : Matrix (Fin n) (Fin n) F
  slots : Fin n → ℕ
  rows : ℕ → Fin n → F

structure New (F : Type) [Field F] (n : ℕ) where
  state : Cabinet F
  change : Matrix (Fin n) (Fin n) F
  rows : ℕ → Fin n → F

def surface (u : Old F n) (v : New F n) := transport v.change u.matrix
def hub (v : New F n) := currentPin n v.state
def active (v : New F n) := (Repair.printed v.state).2.2.1

structure Good (goal : Target F X n) (u : Old F n) (v : New F n) : Prop where
  holds : ∃ B, Corrected goal u.owner u.price u.pile u.matrix v.change (v.state,B)
  totals : Sums (deck n v.state)
  pending : Reads u.slots u.rows v.change v.rows

abbrev Page := Mem Bool × ℕ × Middle.Segment

structure Release (r : Middle.Layer F n) (u u' : Old F n) (a : Page) (o : ℕ) : Prop where
  first : u.owner = r.top
  next : u'.owner = r.child
  money : u.price = r.old
  cost : u'.price = r.price
  grid : u'.matrix = transport r.change u.matrix
  divided : Division r u.pile u'.pile
  quiet : SoundAt r.top r.price r.child u'.matrix
  signals : Add r u.slots u'.slots o u.rows u'.rows
  one : Solo r
  mask : Dawn.Mask r a.1
  hour : ∀ i, r.hours i ≤ a.2.1
  home : AtRoot r a.2.2

def plug (z : Cabinet F) (x : Mem F) : Cabinet F := ((z.1.1,0,fun _ => x),z.2)

theorem trial (z : Cabinet F) (x : Fin n → F) :
    trialRow n (plug z (emit x)).1 0 = x := by
  ext i
  change emit x i.val = _
  rw [emit,tab_in _ _ i.isLt,dite_eq_left i.isLt]

theorem patch {a₀ : Target F X n} (l : Corrected a₀ g p h K D (z,v)) (x : Mem F) :
    Corrected a₀ g p h K D (plug z x,v) := by
  obtain ⟨M,w₀,g⟩ := l.table
  exact ⟨l.width,l.bound,l.side,l.prices,l.preserves,l.localD,l.invert,
    ⟨M,⟨w₀.matrix,w₀.typed,w₀.listed,w₀.safe,w₀.tolls⟩,g⟩,l.time⟩


end NR15.Bank
