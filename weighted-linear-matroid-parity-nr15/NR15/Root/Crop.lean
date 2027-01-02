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

/-- A narrow view retains exactly the black row groups in the retained prefix. -/
structure Crop (σ τ : Schema) : Prop where
  width : Index.width τ ≤ Index.width σ
  pos : 0 < Index.width τ
  count : Index.count τ ≤ Index.count σ
  group : Index.group τ = Index.group σ
  same : ∀ i < Index.width τ, Index.group σ i < Index.count σ →
    Index.group σ i < Index.count τ
  sameNames : Index.named τ = Index.named σ
  rows : ∀ d, Index.rows τ d = Index.rows σ d

variable (w₀ : Crop σ τ)
include w₀

theorem Crop.layout (a : Layout X D h α σ) : Layout X D h α τ :=
  ⟨w₀.pos,w₀.width.trans_lt a.height,a.no,
   fun d i e => by rw [w₀.rows]; exact a.row d i (e.trans_le w₀.width),
   w₀.count.trans a.count,fun j m => by
    rw [w₀.sameNames]; exact a.named j (m.trans_le w₀.count),
   fun j m d i l => by
    rw [w₀.group];exact a.grouped j (m.trans_le w₀.count) d i (l.trans_le w₀.width)⟩

theorem Crop.hot (q : Hot X D τ a₀) : Hot X D σ a₀ :=
  fun d i m e => (q d i m e).trans_le w₀.width

theorem Crop.core (p : i < Index.width τ) (t : Device F) :
    Index.core τ t i = Index.core σ t i := by
  rw [Index.core,Index.core,w₀.group]
  by_cases m : Index.group σ i < Index.count σ
  · rw [ite_eq_left m,ite_eq_left (w₀.same _ p m)]
  rw [ite_eq_right m,ite_eq_right (not_lt.mpr (w₀.count.trans (not_lt.mp m)))]

theorem Crop.image (a : Image X D α σ a₀ y) (p : Hot X D τ a₀) :
    Image X D α τ a₀ (truncate y (Index.width τ)) := by
  refine ⟨min_le_left _ _,fun m => ?_,a.start,fun d i e => ?_⟩
  · exact ⟨(a.ready m).1,fun d i t => (a.ready m).2 _ _ (t.trans_le w₀.width)⟩
  by_cases l : i = 0
  · subst i; simpa [get] using! a.start
  rw [restrict_value _ _ _ l]
  split
  next h =>
    rw [← a.applies d _ e,get,get,w₀.core h]
  next h => exact (show a₀ i = 0 from by_contra fun z => h (p d i e z)).symm

end NR15.Root.Index
