import NR15.Root.BookPaths

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Index
open NR53 NR15.DP NR15.Run Finset Flag.Symbol

variable {F : Type} [Field F] [DecidableEq F] {M N X Y D S T V : Finset ℕ}
  {i j k l n p q h : ℕ} {u v w : ℕ → ℕ} {a b d : Clan}

variable {g : Door} {W : Window}

variable  {book : Book} {c : ℕ} {x : Page}

variable {s : Sector F}

variable {α β γ : World} {Z Z' : Finset ℕ} {r : Bag} {o : Info} {f : Vault}

variable {σ : Schema} {y y₁ y₂ : Device F} {a₀ b₀ : Col F} {ρ : F} {δ : Bool}

variable {A : Columns F} {links : Mem ℕ} {mark : DNS.Book} {P Q : Finset ℕ}

theorem peak_unique {a : Col F} (p : Peak X a i) (q : Peak X a j) : i = j := by
  by_contra e
  exact (Ne.lt_or_gt e).elim (fun h => q.2.1 (p.2.2 _ q.1 h))
    (fun h => p.2.1 (q.2.2 _ p.1 h))

theorem replay_unique (p : Replay X A l i P) (q : Replay X A l i Q) : P = Q := by
  induction p generalizing Q with
  | endAt s =>
    cases q with
    | endAt => rfl
    | more m u => exact False.elim (m.2.1 (s _ m.1 u))
  | more m u _ ih =>
    cases q with
    | endAt s => exact False.elim (m.2.1 (s _ m.1 u))
    | more t r z =>
      cases peak_unique m t
      rw [ih z]

theorem chain_unique (p : Chain X A a₀ P) (q : Chain X A a₀ Q) : P = Q := by
  induction p generalizing Q with
  | done s =>
    cases q with
    | done => rfl
    | step m u => exact False.elim (u (s _ m))
  | step m u w _ ih =>
    cases q with
    | done s => exact False.elim (u (s _ m))
    | step a b c z =>
      cases peak_unique ⟨m,u,w⟩ ⟨a,b,c⟩
      rw [ih z]

variable (g₀ : Grades X σ A v) (g₁ : Parents X σ A links) (void : 0 ∉ X)
include g₀ g₁ void

theorem Grades.replay (p : Replay X A l i P) (par : Parent X (A i) j)
    (s : Short X (A i) σ) (m : DNS.Book.Good mark S) :
    ∃ x, (Index.follow F).Runs (route links l j mark,2*count σ+1) x (rate h σ) ∧
      DNS.Book.Good x (P ∪ S) := by
  obtain ⟨Q,x,w,b,r⟩ := g₀.follow (h:=h) g₁ void l m par s
  exact ⟨x,r,replay_unique w.replay p ▸ b⟩

theorem Grades.chain (p : Chain X A a₀ P) (par : Parent X a₀ j)
    (s : Short X a₀ σ) (m : DNS.Book.Good mark S) :
    ∃ x, (Index.follow F).Runs (route links 0 j mark,2*count σ+1) x (rate h σ) ∧
      DNS.Book.Good x (P ∪ S) := by
  obtain ⟨Q,x,w,b,r⟩ := g₀.follow (h:=h) g₁ void 0 m par s
  exact ⟨x,r,chain_unique w.chain p ▸ b⟩

end NR15.Root.Index
