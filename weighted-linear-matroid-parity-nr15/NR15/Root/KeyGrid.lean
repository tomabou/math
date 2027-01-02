import NR15.Root.AxisKey
import NR15.Root.Windowed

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

variable {s : Intervals}

open DNS.RangeCheck
variable {ids : DNS.Stack} {bp : Mem (Blank F)}

variable {units₀ : Installed F} {pos : Mem ℕ}

structure Axes (X D : Finset ℕ) (σ : Schema) (x : Sheet F)
    (bp : Mem (Blank F)) : Prop where
  extent : ∀ i ∈ X, i < width σ
  active : ∀ i ∈ x.lead, i < ceiling X →
    (bp i).1 = σ ∧ cut (bp i).2 = width σ
  color : ∀ i ∈ x.lead, i < ceiling X → ∀ j ∈ X,
    x.cols i j ≠ 0 → x.ink i = true → count σ ≤ group σ j

def keyGrid (σ : Schema) (ids : DNS.Stack) (l : ℕ) (bp : Mem (Blank F)) (n : ℕ) :=
  scan (fun _ _ => (0:F)) (fun i M =>
    let k := ids.2 i
    if k < l then store M k (byKey σ (bp k).2) else M) n

theorem keyGrid_in (a : DNS.Stack.Lists ids S) (u : i < l) (b : n ≤ ids.1)
    (e : i ∈ DNS.RangeCheck.support (ids.front n)) :
    keyGrid σ ids l bp n i = byKey σ (bp i).2 := by
  induction n with
  | zero => simp [DNS.RangeCheck.support,DNS.Stack.front] at e
  | succ n ih =>
    rw [DNS.Stack.front_succ] at e
    rw [keyGrid,scan,←keyGrid]
    by_cases m : i = ids.2 n
    · subst i;rw [ite_eq_left u,store_same]
    have j := ih (by omega) ((mem_insert.mp e).resolve_left m)
    split
    · rw [store_other _ _ m];exact j
    exact j

def gridLines (σ : Schema) (ids : DNS.Stack) (l : ℕ) (bp : Mem (Blank F)) (free : ℕ)
    (pos : Mem ℕ) :=
  tab (fun _ => (0:F)) free fun i => keyGrid σ ids l bp ids.1 (seed pos i)
def keysAt (σ : Schema) (free : ℕ) (r : Stock F) :=
  tab 0 free fun i => axisKey σ (linksOf r i)

theorem Parent.sample (p : Parent X a₀ i) (q : Present (normal X) a₀) :
    i ∈ normal X ∧ a₀ i ≠ 0 := by
  by_cases e : i = 0
  · subst i
    obtain ⟨j,m,w⟩ := q
    rcases mem_insert.mp m with rfl|l
    · exact ⟨m,w⟩
    by_cases y : j = 0
    · subst j; exact ⟨m,w⟩
    exact (w (p.2 j l (Nat.pos_of_ne_zero y))).elim
  obtain ⟨v,u⟩ := p.1 e
  exact ⟨mem_insert_of_mem v,u⟩

end NR15.Root.Index
