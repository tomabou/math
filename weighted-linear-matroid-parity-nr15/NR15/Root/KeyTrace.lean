import NR15.Root.KeyJob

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

local notation "crate" => shipment h σ (ceiling X) x.free pos s ids bp
variable (b₉ : Equipment n h X D x σ pos s ids bp)
    (a₀'₀ : Axes X D σ x bp)

include b₉ a₀'₀

theorem Equipment.keyTrace (m : i ≤ ids.1) :
    Job.Trace (keyJob F) crate (fun _ _ => 0) i (keyGrid σ ids (ceiling X) bp i)
      (1 + feeTable h ids bp i) := by
  induction i with
  | zero =>
    rw [feeTable,sum_range_zero,Nat.add_zero]
    exact .nil
  | succ i ih =>
    rw [show feeTable h ids bp (i+1) = feeTable h ids bp i + lightFee h (bp (ids.2 i)) by
      simp [feeTable,sum_range_succ],← Nat.add_assoc,keyGrid,scan,← keyGrid]
    refine .push (ih (by omega)) ?_
    have e := enough (bp (ids.2 i)) h
    simp only
    split
    next l =>
      obtain ⟨t,_⟩ := a₀'₀.active _ (b₉.units.1.get m) l
      refine Job.branch_true (decide_eq_true l)
        ⟨(_,byKey σ (bp (ids.2 i)).2),⟨rfl,rfl,?_⟩,rfl,e⟩
      change padWidth σ (bp (ids.2 i)).2 + 1 ≤ _
      rw [←t]
      exact padded .. 
    next l => exact Job.branch_false (decide_eq_false l) ⟨rfl,e⟩

end NR15.Root.Index
