import NR15.Root.ReadSupports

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

def startShell (m : DNS.Book) := put (put m 0) 1
def supports (d : ToneData F) (r : Stock F) (j : ℕ) (mark : DNS.Book) :=
  takeTwo r (startShell mark)
    (if quietMode d || straight d then linksOf r j else d.2) (splitAt d)
variable {P₁ P₂ : Finset ℕ}

variable (p₀ : Fit X D σ h α x r₀ i j P Q)
include p₀

theorem Fit.chain (m : DNS.Book.Good mark S) (a : Short X a₀ σ)
    (p : Parent X a₀ l) (q : Chain X x.cols a₀ P₁) :
    ∃ x₁, (follow F).Runs (read r₀ 0 l (startShell mark)) x₁ (rate h σ) ∧
      DNS.Book.Good x₁ (shell P₁ ∪ S) := by
  obtain ⟨v,w⟩ := p₀.stock.grades
  obtain ⟨y,r,e⟩ := w.chain (h:=h) p₀.stock.parents (p₀.frame.no false) q p a
    (put_ok (put_ok m 0) 1)
  refine ⟨y,?_,by simpa [shell,normal,union_insert,insert_union] using e⟩
  rw [read,p₀.stock.chart]
  exact r

theorem Fit.second (m : DNS.Book.Good mark S)
    (a : Short X a₀ σ) (p : Peak (normal X) a₀ k) (u : k ∈ X)
    (q : Chain X x.cols (x.cols k) P₂) :
    ∃ x₂, (follow F).Runs (read r₀ 0 k (startShell mark)) x₂ (rate h σ) ∧
      DNS.Book.Good x₂ (shell (insert k P₂) ∪ S) := by
  have w : ∀ j ∈ X, k < j → a₀ j = 0 := fun _ d => p.2.2 _ (mem_insert_of_mem d)
  exact p₀.chain m a ⟨fun _ => ⟨u,p.2.1⟩,w⟩ (.step u p.2.1 w q)

theorem Fit.first (m : DNS.Book.Good mark S) (q : Chain X x.cols (lo x j) P₁) :
    ∃ x₁, (follow F).Runs (read r₀ 0 (linksOf r₀ (x.link j)) (startShell mark))
      x₁ (rate h σ) ∧ DNS.Book.Good x₁ (shell P₁ ∪ S) :=
  p₀.chain m p₀.right.2.normal (p₀.stock.data _ p₀.appeal.early p₀.right.2).2 q

omit p₀ in
theorem Parent.unique (m : Parent X a₀ i) (u : Parent X a₀ j) : i = j := by
  rcases lt_trichotomy i j with e|e|e
  · obtain ⟨a,b⟩ := u.1 (Nat.ne_of_gt (Nat.zero_lt_of_lt e))
    exact False.elim (b (m.2 _ a e))
  · exact e
  obtain ⟨a,b⟩ := m.1 (Nat.ne_of_gt (Nat.zero_lt_of_lt e))
  exact False.elim (b (u.2 _ a e))

end NR15.Root.Index
