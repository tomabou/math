import NR15.Root.Duty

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

variable {z : Twins F} {pred : ℕ → Prop} {out : ℕ → Finset ℕ}

variable {voice : Voice F} {u₀ u₁ u₂ : Plot F}

variable {stack : Stack} {cmd : Op}

variable {c₀ c₁ c₂ : Core F} {b₀' b₁ b₂ : ℕ}

variable {a₁ a₂ m m₁ m₂ d₀ d₁ d₂ b₃ : ℕ} {book₀ book₁ : DNS.Book} {u₃ : Plot F}

variable {mask : Mem Bool} {v₀ : ℕ}

open NR15.Root.Flag
variable {J J₁ J₂ : Net.Plan}

variable {a₀' a₁' a₂' : Archive F} {history : Mem Receipt} {order : Mem (ℕ × ℕ)}

variable {τ : Schema}

abbrev Intervals := Mem (ℕ × ℕ)

def stripe (σ : Schema) (X : Finset ℕ) (j : ℕ) :=
  X.filter fun i => i < width σ ∧ group σ i = j

def blankBook : Book := fun _ => ((0,0,fun _ => 0),initial)
def hall (s : Mem ℕ) : Vault := ((start s,fun _ => false),0,blankBook,blankBook)
def emptyWorld : World := ⟨0,fun _ => ∅,fun _ => ∅⟩

theorem GoodLink (g : Good X x) (n : ℕ) : Heads (range n) x.link := by
  refine ⟨fun i m => mem_range.mpr ((g.all _).trans_lt (mem_range.mp m)),
    fun i m => ?_,fun _ _ => g.all _⟩
  by_cases h : i ∈ x.named
  · exact g.2.fixed i h
  simp [g.1.untouched i h]

theorem hall_room (g : Good X x) (s : Mem ℕ) (l : n < 2^h)
    (b : ∀ i < n, seed s i = x.link i) :
    Room (range n) X D D x.link h emptyWorld (hall s) 0 := by
  refine ⟨⟨start_ok (GoodLink g n) (by simpa using l) s (fun i m => b _ (mem_range.mp m)),
    fun i m => by simp [hall,m]⟩,rfl,fun i m => (Nat.not_lt_zero _ m).elim,
    0,0,rfl,?_,?_⟩ <;> exact Catalog.empty ..

structure Stripes (X D : Finset ℕ) (σ : Schema) (s : Intervals) (h : ℕ) : Prop where
  size : width σ < 2^h
  pos : 0 < width σ
  no : ∀ d, 0 ∉ origin X D d
  row : ∀ d i, i < width σ → (rows σ d i = true ↔ i ∈ origin X D d)
  seq : ∀ i < count σ, named σ i = i
  bound : ∀ i < count σ, (s i).1 + (s i).2 ≤ width σ
  reach : ∀ i < count σ, ∀ d, ∀ k ∈ stripe σ (origin X D d) i,
    (s i).1 ≤ k ∧ k < (s i).1 + (s i).2

def striped (e : (Bool × Schema × ℕ) × ℕ) :=
  rows e.1.2.1 e.1.1 e.2 && decide (group e.1.2.1 e.2 = e.1.2.2)

def addStripe (F : Type) [Field F] [DecidableEq F] :
    Job.Body F (Schema × Intervals) Vault :=
  (Job.step (fun z => (((z.1.1.1,z.1.2),z.1.1.2 z.1.2),z.2)) (by circuit)).seq
    (print striped (by circuit))

end NR15.Root.Index
