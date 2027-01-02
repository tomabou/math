import NR15.Root.WaveJoin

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

abbrev Span (F : Type) := ((File × ℕ) × ℕ) × Archive F
abbrev Quest (F : Type) := (File × (ℕ × ℕ) × Schema) × Archive F

def stageOne (r : Quest F) : Span F := (((r.1.1,0),r.1.2.1.1),r.2)
def resetView (s : Quest F × Archive F) := (s.2,s.1.1.2.2)
def stageTwo (r : (Quest F × Archive F) × Archive F) : Span F :=
  (((r.1.1.1.1,r.1.1.1.2.1.1),r.1.1.1.2.1.2),r.2)

def tour (F : Type) [Field F] [DecidableEq F] : Job F (Quest F) (Archive F) :=
  ((startWave F).cycle.along stageOne (by circuit)).seq <|
    ((refocus F).along resetView (by circuit)).seq <|
      (Job.step stageTwo (by circuit)).seq (startWave F).cycle

def depart (n : ℕ) (mask : Mem Bool) (order : Mem (ℕ × ℕ)) (a b : ℕ)
    (τ : Schema) (s : Archive F) : Quest F := ((((n,mask),order),(a,b),τ),s)

theorem tour_valid
    (p : (startWave F).cycle.Runs (((((n,mask),order),0),i),a₀') a₁' m₁)
    (q : (refocus F).Runs (a₁',τ) (cropArchive (a₁',τ)) l)
    (r : (startWave F).cycle.Runs (((((n,mask),order),i),j),cropArchive (a₁',τ)) a₂' m₂) :
    (tour F).Runs (depart n mask order i j τ a₀') a₂' (m₁+l+m₂) :=
  ⟨(depart n mask order i j τ a₀',a₁'),
    ⟨rfl,Job.mono _ p (by omega)⟩,
    ((depart n mask order i j τ a₀',a₁'),cropArchive (a₁',τ)),
    ⟨rfl,Job.mono _ q (by omega)⟩,
    _,⟨rfl,by have := Job.pos _ p;omega⟩,Job.mono _ r (by omega)⟩

structure Itinerary (X D : Finset ℕ) (σ τ : Schema) (x : Sheet F) (J₁ J₂ : Net.Plan) :
    Prop where
  wide : Lineup X D σ x J₁
  narrow : Lineup X D τ x J₂
  crop : Crop σ τ
  reduced : Reduced X D τ x
  before : ∀ a ∈ J₂, ∀ b ∈ J₁, b.1 < a.2 ∧ b.2 < a.2

theorem presents_append : Presents order 0 (J₁++J₂) ↔
    Presents order 0 J₁ ∧ Presents order J₁.length J₂ := by
  constructor
  · intro p
    refine ⟨fun i h => ?_,fun i h => ?_⟩
    · rw [p i (by simp;omega),List.getElem_append_left h]
    have w := p (J₁.length+i) (by simp;omega)
    rw [List.getElem_append_right (Nat.le_add_right _ _)] at w
    simpa using w
  rintro ⟨a,b⟩ i m
  by_cases l : i < J₁.length
  · rw [List.getElem_append_left l]; exact a i l
  rw [List.getElem_append_right (not_lt.mp l),show 0+i=J₁.length+(i-J₁.length) by omega]
  exact b _ (by simpa using Nat.sub_lt_left_of_lt_add (not_lt.mp l) (List.length_append ▸ m))

end NR15.Root.Index
