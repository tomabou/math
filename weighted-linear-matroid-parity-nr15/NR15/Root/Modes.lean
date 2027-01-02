import NR15.Root.Judgment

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

def splitAt (d : ToneData F) := d.1.1.1
def straight (d : ToneData F) := d.1.1.2.1
def subtractor (d : ToneData F) := d.1.1.2.2
def quietMode (d : ToneData F) :=
  (!straight d) && decide (d.2 = 0) && decide (base d.1.2 = 0)
def proto (X : Finset ℕ) (x : Sheet F) (i j k : ℕ) (y : Device F) (l : ℕ) :
    ToneData F := ((scored X x i j k,y),l)

def Level (X : Finset ℕ) (x : Sheet F) (i j k : ℕ) (ρ : F) :=
  lo x j k ≠ 0 ∧ ρ = ratio X x i j k


variable (j₀ : Judgment X D σ h α x r₀ i j P Q k y l)
include j₀

theorem Judgment.silent (s : Silent X x.cols (lo x j) (residue X x i j ρ)
    (x.tag i j ρ) x.live Z L) : Level X x i j k ρ := j₀.peak.shift s.zero

theorem Judgment.straight_rule
    (s : Loud X x.cols (hi X x i j) (lo x j) p x.live Z L) :
    k = p ∧ lo x j k = 0 := by
  have m := j₀.peak.unique (straight_peak s.aim)
  exact ⟨m,by rw [m]; exact s.aim.zero _ s.aim.top.1 le_rfl⟩

theorem Judgment.loan (s : Loud X x.cols (lo x j) (residue X x i j ρ) p x.live Z L) :
    k = p ∧ Level X x i j k ρ := by
  have m := j₀.peak.unique (loan_peak s.aim)
  subst p
  have e := s.aim.top.2.1
  exact ⟨rfl,e,(eq_div_iff e).mpr (sub_eq_zero.mp (s.aim.zero _ s.aim.top.1 le_rfl)).symm⟩

theorem Judgment.still (e : lo x j k = 0) :
    straight (proto X x i j k y l) = true ∧ quietMode (proto X x i j k y l) = false ∧
    ratio X x i j k = 0 := by simp [straight,proto,quietMode,scored,ratio,e]

variable (s₀ : Level X x i j k ρ)
include s₀

theorem Judgment.active : straight (proto X x i j k y l) = false := by
  simp [straight,proto,scored,s₀.1]

theorem Judgment.line :
    Blended X D α σ (units r₀ (x.link i)) (units r₀ (x.link j)) ρ y :=
  s₀.2.symm ▸ j₀.blend

theorem Judgment.equation : hi X x i j k = ρ * lo x j k := by
  rw [s₀.2,ratio,div_mul_cancel₀ _ s₀.1]

theorem Judgment.head : Parent X (residue X x i j ρ) l :=
  j₀.parent.eqOn (j₀.start.res (j₀.line s₀) j₀.peak s₀.1 (j₀.equation s₀))

theorem Judgment.quiet_iff :
    quietMode (proto X x i j k y l) = true ↔ Vanish (normal X) (residue X x i j ρ) := by
  have h := j₀.head s₀
  have w : quietMode (proto X x i j k y l) = true ↔ l = 0 ∧ residue X x i j ρ 0 = 0 := by
    rw [quietMode,j₀.active s₀]
    simp [proto,j₀.start.base (j₀.line s₀)]; intro; exact decide_eq_true_iff
  rw [w]
  constructor
  · rintro ⟨rfl,m⟩ t q
    rcases mem_insert.mp q with r|r
    · exact r ▸ m
    exact h.2 _ r (Nat.pos_of_ne_zero (j₀.start.frame.void (δ:=false) r))
  intro z
  exact ⟨by_contra (fun e => (h.1 e).2 (z _ (mem_insert_of_mem (h.1 e).1))),
    z _ (mem_insert_self ..)⟩

end NR15.Root.Index
