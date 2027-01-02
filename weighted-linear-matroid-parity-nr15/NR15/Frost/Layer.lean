import NR15.Ridge.Rise

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Frost

open NR53 NR53.Front Skew Skew.Hubs Wedge Phys
open NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Middle
open NR15.Tide NR15.Ridge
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

variable {a c : Deck F n} {b : ℕ} {d t o : ℕ} {u y : Fin n → F} {i₀ : Fin n}
  {p s : Fin n → ℤ} {L : Set (Fin n)} {h h' : Fin n → Pile F} {P₀ : FamilyOut F (Fin n)}
  {l₀ : List (Cabinet F)}

open Classical
variable {ρ ρ' : Fin n → ℕ} {g g' : Fin n → Fin n} {i' j' : Fin n}
  {Q : Matrix (Fin n) (Fin n) F} {D₀ : Plate F n}
  {u₀ u₁ : Fin n → Fin n → F}
  {w : Look A z P}

def link (h : Fin n → Pile F) (i : Fin n) := tag i (Pile.top (h i)).2.1
def factor (h : Fin n → Pile F) (i : Fin n) := (Pile.top (h i)).2.2.1
def sub (h : Fin n → Pile F) (L : Set (Fin n)) (i : Fin n) := {k ∈ L | link h k = i}
def back (h : Fin n → Pile F) := fun i => Pile.pop (h i)

def undo (v : Grid F) (h : Fin n → Pile F) (j i k : Fin n) :=
  v i.val k.val + factor h k * v i.val j.val +
    factor h i * (v j.val k.val + factor h k * v j.val j.val)

def agrees (b : ℕ) (L : Set (Fin n)) (v v' : Grid F) :=
  ∀ i ∈ L, i.val < b → ∀ k ∈ L, v i.val k.val = v' i.val k.val

structure Reopen (b : ℕ) (h : Fin n → Pile F) (j : Fin n) (L : Set (Fin n))
    (v v' : Grid F) : Prop where
  pivot : j ∈ L
  dark : ∀ i ∈ L, i.val < b → factor h i ≠ 0 → j.val < b
  next : ∀ i ∈ L, i.val < b → ∀ k ∈ L, v' i.val k.val = undo v h j i k
  entry : ∀ i ∈ L, i.val < b → ∀ k ∈ L,
    Front.edge (Pile.top (h i)).2.2.2 i.val k.val =
      if link h i = link h k then 0 else v' i.val k.val

inductive Ice (b : ℕ) : (Fin n → Pile F) → Fin n → Set (Fin n) →
    (Fin n → ℕ) → Grid F → Prop
  | leaf {h : Fin n → Pile F} {j : Fin n} {L : Set (Fin n)} {ρ : Fin n → ℕ} {v : Grid F} (empty : ∀ i ∈ L, (h i : Pile F).2.1 = 0 ∧ ρ i = 0) :
      Ice b h j L ρ v
  | warm {h : Fin n → Pile F} {j : Fin n} {L : Set (Fin n)} {ρ : Fin n → ℕ} {v : Grid F} (upper : ∀ i ∈ L, ρ i < (h i : Pile F).2.1)
      (kids : ∀ i ∈ L, Ice b (back h) (link h i) (sub h L (link h i)) ρ v) :
      Ice b h j L ρ v
  | cold {h : Fin n → Pile F} {j : Fin n} {L : Set (Fin n)} {ρ : Fin n → ℕ} {v v' : Grid F} (top : ∀ i ∈ L, 0 < (h i : Pile F).2.1 ∧ ρ i = (h i).2.1)
      (frozen : Reopen b h j L v v')
      (kids : ∀ i ∈ L, Ice b (back h) (link h i) (sub h L (link h i))
        (fun k => ρ k - 1) v') : Ice b h j L ρ v

def Frozen (b : ℕ) (h : Fin n → Pile F) (g : Fin n → Fin n) (ρ : Fin n → ℕ) (v : Grid F) :=
  ∀ i, Ice b h (g i) {j | g j = g i} ρ v

structure Equal (a c : Pile F) : Prop where
  height : a.2.1 = c.2.1
  cells : ∀ k < a.2.1, a.2.2 k = c.2.2 k

theorem Equal.top {a c : Pile F} (w : Equal a c) (e : 0 < a.2.1) :
    Pile.top a = Pile.top c := by
  rw [Pile.top,Pile.top,w.cells _ (by omega),w.height]

theorem Equal.pop {a c : Pile F} (w : Equal a c) : Equal (Pile.pop a) (Pile.pop c) :=
  ⟨congrArg (· - 1) w.height,fun _ e => w.cells _ (lt_of_lt_of_le e (Nat.sub_le _ _))⟩


end NR15.Frost
