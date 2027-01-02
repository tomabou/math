import NR15.Root.Operate
import NR15.Root.Enumeration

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

variable {σ : Schema} {y y₁ y₂ : Device F} {a₀ b₀ : Col F} {ρ : F} {δ : Bool}

def Parent (X : Finset ℕ) (a : Col F) (i : ℕ) :=
  (i ≠ 0 → i ∈ X ∧ a i ≠ 0) ∧ ∀ j ∈ X, i < j → a j = 0

def Parents (X : Finset ℕ) (σ : Schema) (A : Columns F) (links : Mem ℕ) :=
  ∀ i ∈ X, i < width σ → Parent X (A i) (links i)

def Short (X : Finset ℕ) (a : Col F) (σ : Schema) :=
  ∀ i ∈ X, a i ≠ 0 → i < width σ

theorem short_image (p : Image X D α σ a₀ y) (t : Layout X D h α σ) :
    Short X a₀ σ := fun _ m d =>
  (p.members (δ:=false) t m d).trans_le p.cut

theorem Short.parent (s : Short X a₀ σ) (q : Last (contacts X a₀) (width σ) i) :
    Parent X a₀ i :=
  ⟨fun e => mem_filter.mp (q.found e).1,fun j m r =>
    by_contra fun d => r.not_ge (q.later _ (mem_filter.mpr ⟨m,d⟩) (s _ m d))⟩

/-- Vertices with the same physical row or column can be grouped when
counting path length, but they retain separate position numbers. -/
structure Grades (X : Finset ℕ) (σ : Schema) (A : Columns F) (r : ℕ → ℕ) : Prop where
  cap : ∀ i ∈ X, i < width σ → r i < 2*count σ + 1
  dag : ∀ i ∈ X, i < width σ → ∀ j ∈ X, A i j ≠ 0 → j < i ∧ r j < r i

def contains (x : DNS.Book) (i : ℕ) :=
  decide (x.2 i < x.1.1) && decide (x.1.2 (x.2 i) = i)

def put (x : DNS.Book) (i : ℕ) := if contains x i then x else DNS.Book.push x i

theorem put_ok {x : DNS.Book} (e : DNS.Book.Good x S) (i : ℕ) :
    DNS.Book.Good (put x i) (insert i S) := by
  rw [put]
  split
  next d =>
    have u := Bool.and_eq_true_iff.mp d
    have q := e.lists.get (of_decide_eq_true u.1)
    rw [of_decide_eq_true u.2] at q
    rwa [insert_eq_of_mem q]
  next d =>
    exact e.push (fun a => d (by simp [contains,(e.rank a).1,(e.rank a).2]))

abbrev Route := (Mem ℕ × ℕ) × ℕ × DNS.Book

def route (u : Mem ℕ) (p i : ℕ) (b : DNS.Book) : Route := ((u,p),i,b)
def next (x : Route) : Route := route x.1.1 x.1.2 (x.1.1 x.2.1) (put x.2.2 x.2.1)
def traveling (x : Route) := decide (x.2.1 ≠ 0) && decide (x.1.2 ≤ x.2.1)

def hop (F : Type) [Field F] [DecidableEq F] : Job F Route Route :=
  Job.step next (by circuit)

end NR15.Root.Index
