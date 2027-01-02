import NR15.Root.Modes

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

abbrev Twins (F : Type) := Device F × Device F
def endRow (quiet : Bool) (k cut i j : ℕ) :=
  if quiet then if j < cut then i else j
  else if k < max i j then max i j else 0

def foundAt (σ : Schema) (x : Twins F) (quiet : Bool) (k i : ℕ) :=
  if quiet then get σ (if i < cut x.1 then x.1 else x.2) i ≠ 0
    else Flag.Symbol.touched (get σ x.1) (get σ x.2) k i

structure Latest (Z : Finset ℕ) (p : ℕ → Prop) (i : ℕ) : Prop where
  chosen : i ≠ 0 → i ∈ Z ∧ p i
  missing : ∀ j ∈ Z, i < j → ¬p j

theorem latest (i : ℕ) (m : Last (contacts Z a₀) (width σ) i)
    (p : Short D a₀ σ) (e : Z ⊆ D) :
    Latest Z (fun j => a₀ j ≠ 0) i := by
  exact ⟨fun n => mem_filter.mp (m.found n).1,fun j v s t =>
    s.not_ge (m.later _ (mem_filter.mpr ⟨v,t⟩) (p _ (e v) t))⟩

variable {z : Twins F}
theorem endRow_ok (x : Latest Z (fun j => get σ z.1 j ≠ 0) i)
    (y : Latest Z (fun j => get σ z.2 j ≠ 0) j) (o : 0 ∉ Z)
    (δ : Bool) (k : ℕ) :
    Latest Z (foundAt σ z δ k) (endRow δ k (cut z.1) i j) := by
  have h (a : Device F) (j : ℕ) (m : j ∈ Z) (q : get σ a j ≠ 0) : j < cut a := by
    have v : j ≠ 0 := fun u => o (u ▸ m)
    exact by_contra (fun n => q (by simp [get,n,v]))
  cases δ
  · rw [endRow,ite_eq_right Bool.false_ne_true]
    split
    next l =>
      constructor
      · intro r
        rw [foundAt,ite_eq_right Bool.false_ne_true]
        rcases max_choice i j with a|a
        · rw [a] at r l ⊢
          exact ⟨(x.chosen r).1,l,.inl (x.chosen r).2⟩
        rw [a] at r l ⊢
        exact ⟨(y.chosen r).1,l,.inr (y.chosen r).2⟩
      intro m w s u
      exact u.2.elim (x.missing _ w ((le_max_left ..).trans_lt s))
        (y.missing _ w ((le_max_right ..).trans_lt s))
    next l =>
      refine ⟨fun r => False.elim (r rfl),?_⟩
      intro m w s u
      have v := (not_lt.mp l).trans_lt u.1
      exact u.2.elim (x.missing _ w ((le_max_left ..).trans_lt v))
        (y.missing _ w ((le_max_right ..).trans_lt v))
  rw [endRow,ite_eq_left rfl]
  split
  next l =>
    constructor
    · intro r
      obtain ⟨w,u⟩ := x.chosen r
      exact ⟨w,by simpa [foundAt,h _ _ w u] using u⟩
    intro m w a
    rw [foundAt,ite_eq_left rfl]
    split
    · exact x.missing _ w a
    next q => exact y.missing _ w (l.trans_le (not_lt.mp q))
  next l =>
    constructor
    · intro r
      obtain ⟨w,u⟩ := y.chosen r
      exact ⟨w,by simpa [foundAt,l] using u⟩
    intro m w a
    rw [foundAt,ite_eq_left rfl,ite_eq_right (by omega : ¬m < cut z.1)]
    exact y.missing _ w a

end NR15.Root.Index
