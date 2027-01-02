import NR15.Root.Workshop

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

theorem copy_color (a : Issued X D x) (m : i ∈ x.named) :
    x.ink (x.link i) = x.ink i := by
  obtain ⟨k,t,p⟩ := a.good.1.normal i m
  exact (a.good.1.match_ _ (a.good.2.mem i m) _ t (by rw [a.copies _ m];exact p)).trans
    (a.good.1.match_ _ m _ t p).symm

def model (ids : DNS.Stack) (s : Installed F) (l : ℕ) (b : Bool) (n : ℕ) :=
  scan (0:ℕ) (fun i a =>
    let j := ids.2 i
    if j < l then if ink (s.1 j) = b then a+1 else a else a) n

theorem model_count (ids : DNS.Stack) (s : Installed F) (l : ℕ) (b : Bool) (n : ℕ) :
    model ids s l b n =
      ∑ i ∈ range n, if ids.2 i < l then if ink (s.1 (ids.2 i)) = b then 1 else 0 else 0 := by
  induction n with
  | zero => simp [model,scan]
  | succ n ih =>
    rw [model,scan,←model,ih,sum_range_succ]
    dsimp only
    split_ifs <;> omega

theorem model_size (m : DNS.Stack.Lists ids x.lead)
    (p : Current X D σ x α x.lead units₀) (b : Bool) :
    model ids units₀ (ceiling X) b ids.1 = (minor X x b).card := by
  rw [model_count,m.sum (fun j =>
    if j < ceiling X then if ink (units₀.1 j) = b then 1 else 0 else 0),minor,card_filter]
  apply sum_congr rfl
  intro i v
  simp only [(p _ v).2.2]
  by_cases l : i < ceiling X <;> simp [l]

abbrev Bench (F : Type) := (Profile × ℕ × Mem ℕ) × DNS.Stack × Installed F

def aliases (p : Bench F) :=
  tab (device false 0 0 (0:F) (fun _ => 0)) p.1.2.1
    fun i => p.2.2.1 (seed p.1.2.2 i)
def preds (p : Bench F) :=
  tab 0 p.1.2.1 fun i => p.2.2.2 (seed p.1.2.2 i)
def originTags (F : Type) [Field F] (n : ℕ) :=
  tab (0,0,(0:F)) n (Flag.Symbol.direct F)
def howMany (p : Bench F) (b : Bool) :=
  model p.2.1 p.2.2 p.1.1.2.1 b p.2.1.1
def bench (p : Bench F) : Stock F :=
  (p.1.1,(p.1.2.1,howMany p true,howMany p false),aliases p,preds p,originTags F p.1.2.1)

end NR15.Root.Index
