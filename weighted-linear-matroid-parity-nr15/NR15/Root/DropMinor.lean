import NR15.Root.Stocked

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

def remain (r : Stock F) (i : ℕ) (b : Bool) :=
  if decide (i < top r) && decide (ink (units r i) = b)
    then minorAt r b - 1 else minorAt r b

def lose (r : Stock F) (i : ℕ) : Stock F :=
  (r.1,(free r,remain r i true,remain r i false),r.2.2)

theorem minor_join (m : i ∈ x.lead) (n : j ∈ x.lead) (q : j < i)
    (b : Bool) :
    minor X (x.join i j) b =
      if i < ceiling X ∧ x.ink i = b then (minor X x b).erase i else minor X x b := by
  unfold minor
  rw [lead_join m n q]
  ext k
  change k ∈ ((x.lead.erase i).filter fun k => k < ceiling X ∧ x.ink k = b) ↔ _
  split <;> simp only [mem_filter,mem_erase] <;> grind

theorem minor_draft (g : Good X x) (l : ceiling X ≤ x.free) (a : Col F) (t : Tag F)
    (b : Bool) :
    minor X (x.draft a t) b = minor X x b := by
  unfold minor
  rw [g.1.draft_lead]
  ext i
  by_cases e : i = x.free
  · subst i; simp [not_lt.mpr l]
  simp only [mem_filter,mem_insert,e,false_or]
  simp [Sheet.draft,e]

theorem Hot.normal (e : Hot X D σ a₀) : Short X a₀ σ := e false
theorem Hot.live (e : Hot X D σ a₀) : Short D a₀ σ := e true

variable (p₀ : Stocked X D σ h α x r₀)
include p₀

theorem Stocked.interior (m : i ∈ x.named) (l : i < width σ) (g : Good X x) :
    Ready X D σ x i :=
  ⟨p₀.first _ m l,p₀.first _ (g.2.mem _ m) ((g.all _).trans_lt l)⟩

theorem Stocked.join (g : Good X x) (m : i ∈ x.lead) (n : j ∈ x.lead) (q : j < i) :
    Stocked X D σ h α (x.join i j) (lose r₀ i) := by
  refine ⟨p₀.profile,p₀.free,?_,p₀.start,p₀.first,p₀.color,p₀.tags,p₀.data,p₀.grades⟩
  intro b
  have u : minorAt (lose r₀ i) b = remain r₀ i b := by cases b <;> rfl
  rw [u,remain,p₀.top,p₀.color _ (g.2.leaders_iff.mp m).1,p₀.minor,minor_join m n q]
  simp only [Bool.and_eq_true,decide_eq_true_eq]
  split
  next z => rw [card_erase_of_mem (show i ∈ Sheet.minor X x b from mem_filter.mpr ⟨m,z⟩)]
  rfl

end NR15.Root.Index
