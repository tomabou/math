import NR15.Root.Equipment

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

/-- Black rows are identified by their compact group; white rows retain the
explicit row index. Row zero is always explicit. -/
def axisKey (σ : Schema) (i : ℕ) :=
  if i = 0 then 0 else if group σ i < count σ then 1+group σ i else 1+count σ+i

def padWidth (σ : Schema) (y : Device F) :=
  1 + count σ + if ink y then width σ else 0

def atKey (σ : Schema) (y : Device F) (i : ℕ) :=
  if i = 0 then base y else if i ≤ count σ then
    (if ink y then 0 else table y (i-1)) else
    (if ink y then table y (i-1-count σ) else 0)

def byKey (σ : Schema) (y : Device F) :=
  tab 0 (padWidth σ y) (atKey σ y)

@[simp] theorem key_zero (σ : Schema) (y : Device F) :
    byKey σ y (axisKey σ 0) = base y := by
  have h : 0 < padWidth σ y := by unfold padWidth;omega
  rw [byKey,axisKey,ite_eq_left rfl,tab_in _ _ h]
  simp [atKey]

theorem key_read (h : i ≠ 0) (v : i < width σ)
    (e : cut y = width σ)
    (c : get σ y i ≠ 0 → ink y = true → count σ ≤ group σ i) :
    byKey σ y (axisKey σ i) = get σ y i := by
  rw [byKey,axisKey,ite_eq_right h]
  by_cases b : group σ i < count σ
  · rw [ite_eq_left b,tab_in _ _ (by unfold padWidth;omega)]
    have q : 1 + group σ i ≤ count σ := by omega
    simp only [atKey,ite_eq_right (by omega : 1+group σ i ≠ 0),ite_eq_left q,Nat.add_sub_cancel_left]
    cases m : ink y with
    | false => simp [get,h,e,v,core,b,m]
    | true =>
      have z : get σ y i = 0 := by_contra fun l => b.not_ge (c l m)
      simp [m,z]
  rw [ite_eq_right b]
  cases m : ink y with
  | false =>
    rw [tab_out _ _ (by simp [padWidth,m])]
    simp [get,h,e,v,core,b,m]
  | true =>
    rw [tab_in _ _ (by simp [padWidth,m,v])]
    have p : ¬ 1+count σ+i ≤ count σ := by omega
    have q : 1+count σ+i-1-count σ = i := by omega
    simp [atKey,get,h,e,v,core,m,p,q,show 1+count σ+i ≠ 0 by omega]

end NR15.Root.Index
