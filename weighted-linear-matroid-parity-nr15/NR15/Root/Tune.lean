import NR15.Root.DoublePeak

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Index
open NR53 NR15.DP NR15.Run Finset Flag.Symbol

variable {F : Type} [Field F] [DecidableEq F] {M N X Y D S T V : Finset ℕ}
  {i j k l n p q h : ℕ} {u v w : ℕ → ℕ} {a b d : Clan}

variable {g : Door} {W : Window}

variable  {book : Book} {c : ℕ} 


variable {α β γ : World} {Z Z' : Finset ℕ} {r : Bag} {o : Info} {f : Vault}

variable {σ : Schema} {y y₁ y₂ : Device F} {a₀ b₀ : Col F} {ρ : F} {δ : Bool}

variable {A : Columns F} {links : Mem ℕ} {mark : DNS.Book} {P Q : Finset ℕ}

open Flag.Symbol.Sheet
variable {x x₀ x₁ x₂ : Sheet F} {L M₀ H₀ : Log F} {t : Tag F} {e : Hint F}

variable {r₀ r₁ r₂ : Stock F}

structure Fit (X D : Finset ℕ) (σ : Schema) (h : ℕ) (α : World)
    (x : Sheet F) (r : Stock F) (i j : ℕ) (P Q : Finset ℕ) : Prop where
  stock : Stocked X D σ h α x r
  frame : Layout X D h α σ
  appeal : Appeal X x i j P Q
  left : Ready X D σ x i
  right : Ready X D σ x j
  below : x.live ⊆ D
  disj : Disjoint X D

abbrev Tune (F : Type) := Stock F × Vault × ℕ × ℕ
def hiDev (a : Tune F) := units a.1 a.2.2.1
def loDev (a : Tune F) := units a.1 a.2.2.2
def high (a : Tune F) (j : ℕ) := get (chart a.1) (hiDev a) j
def low (a : Tune F) (j : ℕ) := get (chart a.1) (loDev a) j
def pitch (a : Tune F) : Ask F :=
  ((height a.1,false,a.2.2.2,width (chart a.1)),chart a.1,a.2.1,hiDev a)
def peak (a : Tune F) (j : ℕ) := max j (linksOf a.1 a.2.2.2)
abbrev Tone (F : Type) := ℕ × Bool × F
def seek (a : Tune F) (k : ℕ) : Tone F :=
  (k,decide (low a k = 0),high a k / low a k)
def tone (F : Type) [Field F] [DecidableEq F] : Job F (Tune F) (Vault × Tone F) :=
  ((query F).along pitch (by circuit)).seq <|
    Job.step (fun z => (z.2.1,seek z.1 (peak z.1 z.2.2))) (by circuit)

def request (r : Stock F) (f : Vault) (x : Sheet F) (i j : ℕ) : Tune F :=
  (r,f,x.link i,x.link j)
def scored (X : Finset ℕ) (x : Sheet F) (i j k : ℕ) : Tone F :=
  (k,decide (lo x j k = 0),hi X x i j k / lo x j k)

variable (p₀ : Fit X D σ h α x r₀ i j P Q)
include p₀

theorem Fit.image₁ : Image X D α σ (x.cols (x.link i)) (units r₀ (x.link i)) :=
  (p₀.stock.data _ p₀.appeal.late p₀.left.2).1
theorem Fit.image₂ : Image X D α σ (lo x j) (units r₀ (x.link j)) :=
  (p₀.stock.data _ p₀.appeal.early p₀.right.2).1

theorem Fit.high_short : Short X (hi X x i j) σ := by
  intro k m q
  exact p₀.left.2.normal _ m (fun d => q (by simp [hi,trim,DP.skip,d]))

theorem Fit.limit (q : PairPeak X (hi X x i j) (lo x j) k) : k < width σ := by
  rcases mem_insert.mp q.row with r|r
  · rw [r]; exact p₀.frame.pos
  exact q.nonzero.elim (p₀.high_short k r) (p₀.right.2.normal k r)

theorem Fit.values (q : PairPeak X (hi X x i j) (lo x j) k) :
    high (request r₀ f x i j) k = hi X x i j k ∧
    low (request r₀ f x i j) k = lo x j k := by
  change get (chart r₀) (units r₀ (x.link i)) k = _ ∧ get (chart r₀) (units r₀ (x.link j)) k = _
  rw [p₀.stock.chart]
  have a : k ∉ cell X x.link (x.link j) := by
    intro e
    have m := (mem_cell.mp e).1
    exact (p₀.appeal.older m q.nonzero).2.1 ((mem_cell.mp e).2.trans p₀.appeal.rightmost.fixed)
  rw [hi,outside a]
  rcases mem_insert.mp q.row with r|r
  · rw [r,get,ite_eq_left rfl,get,ite_eq_left rfl,p₀.image₁.start,p₀.image₂.start]; exact ⟨rfl,rfl⟩
  exact ⟨p₀.image₁.applies false _ r,p₀.image₂.applies false _ r⟩

end NR15.Root.Index
