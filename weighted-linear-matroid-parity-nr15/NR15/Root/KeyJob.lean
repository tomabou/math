import NR15.Root.KeyGrid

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

abbrev KeyQuery (F : Type) := (Crate F × ℕ) × Grid F
def tested (x : KeyQuery F) := x.1.1.2.2.1.2 x.1.2
def rowOf (x : KeyQuery F) := (x.1.1.1.1.2.2,(x.1.1.2.2.2 (tested x)).2)
def eligible (x : KeyQuery F) := decide (tested x < x.1.1.1.1.2.1)
def askFee (x : Schema × Device F) := padWidth x.1 x.2

theorem ask_fast : Quick F askFee (fun z => byKey z.1 (z.2 : Device F)) :=
  tabQuick (show Fixed F (askFee (F:=F)) by circuit)
    (show Fixed F (fun _ : Schema × Device F => (0:F)) by circuit)
    (show Fixed F (fun x : (Schema × Device F) × ℕ => atKey x.1.1 x.1.2 x.2) by circuit)

def keyJob (F : Type) [Field F] [DecidableEq F] : Job.Body F (Crate F) (Grid F) :=
  Job.toggle eligible (by circuit)
    (((Job.fast _ _ (ask_fast (F:=F))).along rowOf (by circuit)).seq
      (Job.step (fun x => store x.1.2 (tested x.1) x.2) (by circuit)))
    (Job.step (fun x => x.2) (by circuit))

theorem enough (x : Blank F) (h : ℕ) : 1 ≤ lightFee h x :=
  (rate_pos _ _).trans (Nat.le_add_right ..)

theorem padded (x : Blank F) (h : ℕ) : padWidth x.1 x.2 + 1 ≤ lightFee h x := by
  unfold lightFee padWidth depth rate
  cases e : ink x.2 <;> simp only [e,ite_true,Bool.false_eq_true,ite_false] <;> nlinarith

end NR15.Root.Index
