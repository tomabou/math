import NR15.Root.ChoiceLookup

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

abbrev Books := DNS.Book × DNS.Book
abbrev Slot (F : Type) := Stock F × ℕ × ℕ × ℕ × ℕ × DNS.Book
def read (r : Stock F) (p i : ℕ) (x : DNS.Book) :=
  (route (linksOf r) p i x,2*count (chart r)+1)

def readBoth (F : Type) [Field F] [DecidableEq F] : Job F (Slot F) Books :=
  ((follow F).along (fun x => read x.1 x.2.1 x.2.2.1 x.2.2.2.2.2) (by circuit)).seq <|
  ((follow F).along (fun x => read x.1.1 x.1.2.2.2.1 x.1.2.2.2.2.1 x.1.2.2.2.2.2)
    (by circuit)).seq <|
    Job.step (fun x => (x.1.2,x.2)) (by circuit)

def takeTwo (r : Stock F) (a : DNS.Book) (i j : ℕ) : Slot F := (r,0,i,0,j,a)
def introSlot (r : Stock F) (a : DNS.Book) (i l j p : ℕ) : Slot F :=
  (r,l,linksOf r i,p,linksOf r j,a)

def replay (F : Type) [Field F] [DecidableEq F] : Job F (Slot F) DNS.Book :=
  ((follow F).along (fun x => read x.1 x.2.1 x.2.2.1 x.2.2.2.2.2) (by circuit)).seq <|
  (Job.step (fun x => read x.1.1 x.1.2.2.2.1 x.1.2.2.2.2.1 x.2) (by circuit)).seq
    (follow F)

variable {mark₁ mark₂ : DNS.Book}

theorem both_read (p : (follow F).Runs (read r₀ 0 i mark) mark₁ n)
    (q : (follow F).Runs (read r₀ 0 j mark) mark₂ n) :
    (readBoth F).Runs (takeTwo r₀ mark i j) (mark₁,mark₂) n :=
  ⟨(_,mark₁),⟨rfl,p⟩,(_,mark₂),⟨rfl,q⟩,⟨rfl,(follow F).pos p⟩⟩

variable (p₀ : Fit X D σ h α x r₀ i j P Q)
include p₀

theorem Fit.replay (m : DNS.Book.Good mark S) :
    ∃ y, (Index.replay F).Runs (introSlot r₀ mark i (x.link i) j (x.link j)) y (rate h σ) ∧
      DNS.Book.Good y (Q ∪ P ∪ S) := by
  obtain ⟨v,w⟩ := p₀.stock.grades
  obtain ⟨a,l,u⟩ := w.replay (h:=h) p₀.stock.parents (p₀.frame.no false) p₀.appeal.left
    (p₀.stock.data _ p₀.appeal.src p₀.left.1).2 p₀.left.1.normal m
  obtain ⟨b,r,e⟩ := w.replay (h:=h) p₀.stock.parents (p₀.frame.no false) p₀.appeal.right
    (p₀.stock.data _ p₀.appeal.dst p₀.right.1).2 p₀.right.1.normal u
  rw [← p₀.stock.chart] at l r
  rw [← union_assoc] at e
  rw [← p₀.stock.chart]
  exact ⟨_,⟨(_,a),⟨rfl,l⟩,_,⟨rfl,rate_pos ..⟩,r⟩,e⟩

end NR15.Root.Index
