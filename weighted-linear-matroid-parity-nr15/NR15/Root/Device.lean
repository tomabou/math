import NR15.Root.Inspect

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Index
open NR53 NR15.DP NR15.Run Finset Flag.Symbol

variable {F : Type} [Field F] [DecidableEq F] {M N X Y D S T V : Finset ℕ}
  {i j k l n p q h : ℕ} {u v w : ℕ → ℕ} {a b d : Clan}

variable {g : Door} {W : Window}

variable {A B : Sites} {book : Book} {c : ℕ} {x : Page}

variable {s : Sector F}

variable {α β γ : World} {Z Z' : Finset ℕ} {r : Bag} {o : Info} {f : Vault}

abbrev Schema := ℕ × ℕ × Mem ℕ × Mem ℕ × Mem Bool × Mem Bool
def width (σ : Schema) := σ.1
def count (σ : Schema) := σ.2.1
def group (σ : Schema) := σ.2.2.1
def named (σ : Schema) := σ.2.2.2.1
def rows (σ : Schema) (d : Bool) := if d then σ.2.2.2.2.2 else σ.2.2.2.2.1
def origin (X D : Finset ℕ) (d : Bool) := if d then D else X

structure Layout (X D : Finset ℕ) (h : ℕ) (α : World) (σ : Schema) : Prop where
  pos : 0 < width σ
  height : width σ < 2^h
  no : ∀ d, 0 ∉ origin X D d
  row : ∀ d i, i < width σ → (rows σ d i = true ↔ i ∈ origin X D d)
  count : Index.count σ ≤ α.size
  named : ∀ j < Index.count σ, Index.named σ j = j
  grouped : ∀ j < Index.count σ, ∀ d i, i < width σ →
    (i ∈ sites α d j ↔ i ∈ origin X D d ∧ group σ i = j)

abbrev Device (F : Type) := Bool × ℕ × ℕ × F × Mem F
def ink (x : Device F) := x.1
def site (x : Device F) := x.2.1
def cut (x : Device F) := x.2.2.1
def base (x : Device F) := x.2.2.2.1
def table (x : Device F) := x.2.2.2.2
def device (b : Bool) (j l : ℕ) (u : F) (m : Mem F) : Device F := (b,j,l,u,m)

def core (σ : Schema) (x : Device F) (i : ℕ) :=
  if ink x then table x i else if group σ i < count σ then table x (group σ i) else 0
def get (σ : Schema) (x : Device F) (i : ℕ) :=
  if i = 0 then base x else if i < cut x then core σ x i else 0

/-- The private slot is only used for a black column. -/
def Private (X D : Finset ℕ) (α : World) (σ : Schema) (x : Device F) :=
  ink x = true → site x < α.size ∧
    ∀ d i, i < width σ → (i ∈ sites α d (site x) ↔ i ∈ origin X D d ∧ table x i ≠ 0)

structure Image (X D : Finset ℕ) (α : World) (σ : Schema) (a : Col F) (x : Device F) : Prop where
  cut : Index.cut x ≤ width σ
  ready : Private X D α σ x
  start : base x = a 0
  applies : ∀ d i, i ∈ origin X D d → get σ x i = a i

def sectors (σ : Schema) (x : Device F) : Sector F :=
  if ink x then mono F (site x) else (count σ,named σ,table x)

variable {σ : Schema} {y : Device F} {a₀ : Col F}

theorem Includes.sites (w : Includes α β) (m : i < α.size) (d : Bool) :
    sites α d i = sites β d i := by cases d; exact w.2.1 _ m; exact w.2.2 _ m

theorem Layout.expand (t : Layout X D h α σ) (w : Includes α β) :
    Layout X D h β σ := by
  refine ⟨t.pos,t.height,t.no,t.row,t.count.trans w.1,t.named,?_⟩
  intro j m d i l
  rw [← w.sites (m.trans_le t.count)]
  exact t.grouped _ m _ _ l

theorem Private.expand (q : Private X D α σ y) (w : Includes α β) :
    Private X D β σ y := by
  intro e
  obtain ⟨m,t⟩ := q e
  exact ⟨m.trans_le w.1,fun d i l => by rw [← w.sites m]; exact t _ _ l⟩

theorem Image.expand (q : Image X D α σ a₀ y) (w : Includes α β) :
    Image X D β σ a₀ y := ⟨q.cut,q.ready.expand w,q.start,q.applies⟩

end NR15.Root.Index
