import NR15.Tier.Rate

/-!
Deterministic equality names for all blocks of all binary words.
After each letter, compress the names by mapping every key to an
occurrence. No binary encoding of a long word is used.
-/
set_option autoImplicit false
noncomputable section
namespace NR15.Tier.Compare
open NR53

def mark (k : ℕ → ℕ) (n : ℕ) :=
  NR53.scan (fun _ => 0) (fun i s => store s (k i) i) n

theorem occurs (k : ℕ → ℕ) {i n : ℕ} (h : i < n) :
    mark k n (k i) < n ∧ k (mark k n (k i)) = k i := by
  induction n with
  | zero => omega
  | succ n ih =>
    change store (mark k n) (k n) n (k i) < _ ∧ k (store (mark k n) (k n) n (k i)) = _
    by_cases e : k i = k n
    · simp [e]
    rw [store_other _ _ e]
    have v := ih (by have : i ≠ n := fun q => e (congrArg k q); omega)
    exact ⟨Nat.lt_succ_of_lt v.1,v.2⟩

def key (a : Grid Bool) (l : ℕ) (s : Mem ℕ) (i : ℕ) :=
  2*s i + if a i l then 1 else 0

theorem key_iff (a : Grid Bool) (l : ℕ) (s : Mem ℕ) (i j : ℕ) :
    key a l s i = key a l s j ↔ s i = s j ∧ a i l = a j l := by
  unfold key
  cases a i l <;> cases a j l <;> simp <;> omega

def refineBlock (a : Grid Bool) (n l : ℕ) (s : Mem ℕ) :=
  tab 0 n (fun i => mark (key a l s) n (key a l s i))

theorem refine_iff (a : Grid Bool) (n l : ℕ) (s : Mem ℕ)
    {i j : ℕ} (p : i < n) (q : j < n) :
    refineBlock a n l s i = refineBlock a n l s j ↔ s i = s j ∧ a i l = a j l := by
  simp only [refineBlock,tab_in _ _ p,tab_in _ _ q,← key_iff]
  constructor
  · intro e
    exact (occurs _ p).2.symm.trans ((congrArg _ e).trans (occurs _ q).2)
  · intro e
    rw [e]

def stamp (a : Grid Bool) (n l b : ℕ) :=
  NR53.scan (fun _ => 0) (fun j s => refineBlock a n (l+j) s) b

theorem stamp_iff (a : Grid Bool) (n l b : ℕ) {i j : ℕ} (p : i < n) (q : j < n) :
    stamp a n l b i = stamp a n l b j ↔ ∀ k < b, a i (l+k) = a j (l+k) := by
  induction b with
  | zero => simp [stamp,NR53.scan]
  | succ b ih =>
    change refineBlock a n (l+b) (stamp a n l b) i =
      refineBlock a n (l+b) (stamp a n l b) j ↔ _
    rw [refine_iff _ _ _ _ p q,ih,Nat.forall_lt_succ_right]

def names (a : Grid Bool) (n b : ℕ) :=
  tab (fun _ => 0) b (fun k => stamp a n (k*b) b)

theorem names_iff (a : Grid Bool) (n b : ℕ) {i j k : ℕ} (p : i < n) (q : j < n)
    (r : k < b) : names a n b k i = names a n b k j ↔
    ∀ z < b, a i (k*b+z) = a j (k*b+z) := by
  rw [names,tab_in _ _ r,stamp_iff _ _ _ _ p q]

end NR15.Tier.Compare
