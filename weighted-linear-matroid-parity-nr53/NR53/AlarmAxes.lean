import NR53.AlarmOutput
import NR53.AlarmMove

/-! Match a pair of rectangular banks to actual prices. A source is a row on the true side and a column on the false side. Targets outside the rectangle must stay at slope zero. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Alarm
open Finset
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {n m k p i j r s t w c l d : ℕ}
variable {h : ℕ} {b b' : Bool}
variable {u : Plan} {z : Banks} {P : Clocks} {K : Keys} {x y : Addr}
variable {D D' : ℤ} {r₀ : Addr → Bool}
variable {f : Result} {a₀ : Record} {L : Keys}
variable {Q V : Bool → ℕ → ℤ} {B : Grid F}

abbrev Axis := Bool → ℕ → ℤ
def rows (u : Plan) := sources u true
def cols (u : Plan) := sources u false
def row (x : Addr) := if x.1 then x.2.2 else x.2.1
def col (x : Addr) := if x.1 then x.2.1 else x.2.2
def directed (b : Bool) (j i : ℕ) : Addr := (b,if b then (i,j) else (j,i))

def Covers (u : Plan) := ∀ b, sources u (!b) ≤ 2^depth u b
def legal (u : Plan) (x : Addr) := x.2.2 < sources u x.1 ∧ x.2.1 < sources u (!x.1)
def Speeds (u : Plan) (V : Axis) := ∀ b i, i < sources u b → Rate (V b i)
def slackAt (Q : Axis) (x : Addr) := Q x.1 x.2.2 + Q (!x.1) x.2.1
def approach (V : Axis) (x : Addr) :=
  V x.1 x.2.2 = -1 ∧ 0 < slope (V (!x.1) x.2.1)
def stampAt (Q V : Axis) (x : Addr) :=
  doubled (slackAt Q x) (slope (V (!x.1) x.2.1))

def Aligned (u : Plan) (P : Clocks) (t : ℕ) (Q V : Axis) :=
  (∀ b j, j < sources u (!b) → side P b j = (slope (V (!b) j),progress t (Q (!b) j))) ∧
  (∀ b j, sources u (!b) ≤ j → j < 2^depth u b → (side P b j).1 = 0)

def SoundKeys (u : Plan) (K : Keys) (t : ℕ) (Q V : Axis) :=
  ∀ x, legal u x → 0 < score K x →
    V x.1 x.2.2 = -1 ∧ u.1-(score K x:ℤ) = intercept t (Q x.1 x.2.2)

def CompleteKeys (u : Plan) (K : Keys) (Q V : Axis) :=
  ∀ x, legal u x → V x.1 x.2.2 = -1 → 0 < slackAt Q x → 0 < score K x

structure Synced (u : Plan) (P : Clocks) (K : Keys) (t : ℕ) (Q V : Axis) : Prop where
  covers : Covers u
  rates : Speeds u V
  clocks : Aligned u P t Q V
  sound : SoundKeys u K t Q V
  complete : CompleteKeys u K Q V

theorem legal.held (e : legal u x) (m : Covers u) : inside u x :=
  ⟨e.2.trans_le (m x.1),e.1⟩

theorem legal_iff : legal u x ↔ row x < rows u ∧ col x < cols u := by
  rcases x with ⟨b,j,i⟩
  cases b <;> simp [legal,row,col,rows,cols,and_comm]

@[simp] theorem row_directed : row (directed b j i) = j := by cases b <;> rfl
@[simp] theorem col_directed : col (directed b j i) = i := by cases b <;> rfl
@[simp] theorem legal_directed :
    legal u (directed b j i) ↔ j < rows u ∧ i < cols u := by simp [legal_iff]

theorem slackAt_eq : slackAt Q x = Q true (row x) + Q false (col x) := by
  rcases x with ⟨b,j,i⟩
  cases b <;> simp [slackAt,row,col,add_comm]

theorem Speeds.pair (a : Speeds u V) (e : legal u x) :
    Rate (V x.1 x.2.2) ∧ Rate (V (!x.1) x.2.1) := ⟨a _ _ e.1,a _ _ e.2⟩

end NR53.Alarm
