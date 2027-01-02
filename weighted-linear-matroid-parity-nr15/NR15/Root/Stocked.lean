import NR15.Root.TraceRead
import NR15.Root.ExceptionFee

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

def Hot (X D : Finset ℕ) (σ : Schema) (a : Col F) :=
  ∀ d, Short (origin X D d) a σ
def Ready (X D : Finset ℕ) (σ : Schema) (x : Sheet F) (i : ℕ) :=
  Hot X D σ (x.cols i) ∧ Hot X D σ (x.cols (x.link i))

abbrev Registers (F : Type) := Mem (Device F) × Mem ℕ × Mem (Tag F)
abbrev Profile := ℕ × ℕ × Schema
abbrev Counts := ℕ × ℕ × ℕ
abbrev Stock (F : Type) := Profile × Counts × Registers F

def height (r : Stock F) := r.1.1
def top (r : Stock F) := r.1.2.1
def chart (r : Stock F) := r.1.2.2
def free (r : Stock F) := r.2.1.1
def dark (r : Stock F) := r.2.1.2.1
def pale (r : Stock F) := r.2.1.2.2
def units (r : Stock F) := r.2.2.1
def linksOf (r : Stock F) := r.2.2.2.1
def tagsOf (r : Stock F) := r.2.2.2.2
def minorAt (r : Stock F) (c : Bool) := if c then dark r else pale r

structure Stocked (X D : Finset ℕ) (σ : Schema) (h : ℕ) (α : World) (x : Sheet F)
    (r : Stock F) : Prop where
  profile : r.1 = (h,ceiling X,σ)
  free : Index.free r = x.free
  minor : ∀ c, minorAt r c = (Sheet.minor X x c).card
  start : X ⊆ x.named
  first : ∀ i ∈ x.named, i < width σ → Hot X D σ (x.cols i)
  color : ∀ i ∈ x.named, ink (units r i) = x.ink i
  tags : ∀ i ∈ x.named, tagsOf r i = x.expression i
  data : ∀ i ∈ x.named, Hot X D σ (x.cols i) →
    Image X D α σ (x.cols i) (units r i) ∧ Parent X (x.cols i) (linksOf r i)
  grades : ∃ v, Grades X σ x.cols v

variable {r₀ : Stock F} (p₀ : Stocked X D σ h α x r₀)
include p₀

theorem Stocked.parents : Parents X σ x.cols (linksOf r₀) :=
  fun i m l => (p₀.data _ (p₀.start m) (p₀.first i (p₀.start m) l)).2

theorem Stocked.expand (e : Includes α β) : Stocked X D σ h β x r₀ :=
  { p₀ with data := fun i m s => ⟨(p₀.data _ m s).1.expand e,(p₀.data _ m s).2⟩ }

theorem Stocked.shrink (Z : Finset ℕ) : Stocked X D σ h α (x.shrink Z) r₀ :=
  ⟨p₀.profile,p₀.free,p₀.minor,p₀.start,p₀.first,p₀.color,p₀.tags,p₀.data,p₀.grades⟩

theorem Stocked.height : Index.height r₀ = h :=
  congrArg Prod.fst p₀.profile
theorem Stocked.top : Index.top r₀ = ceiling X :=
  congrArg (fun r => r.2.1) p₀.profile
theorem Stocked.chart : Index.chart r₀ = σ :=
  congrArg (fun r => r.2.2) p₀.profile


end NR15.Root.Index
