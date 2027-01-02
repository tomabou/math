import NR53.FixedLogic

/-! Deterministic binary partition refinement on unpacked bits.
An intermediate key is twice a current representative ID plus one bit.
After every bit it is replaced by a fresh representative ID below n. -/
set_option autoImplicit false
namespace NR53.Refine

def last (f : ℕ → ℕ) := scan (fun _ => 0) (fun i a => store a (f i) i)

theorem last_mem (f : ℕ → ℕ) {n i : ℕ} (hi : i < n) :
    last f n (f i) < n ∧ f (last f n (f i)) = f i := by
  induction n with
  | zero => omega
  | succ n ih =>
    change store (last f n) (f n) n (f i) < _ ∧ f (store (last f n) (f n) n (f i)) = _
    by_cases e : f i = f n
    · simp [e]
    · rw [store_other _ _ e]
      have ne : i ≠ n := fun z => e (congrArg f z)
      exact ⟨Nat.lt_succ_of_lt (ih (by omega)).1,(ih (by omega)).2⟩

def key (b : ℕ → Bool) (a : Mem ℕ) (i : ℕ) := 2*a i + if b i then 1 else 0

def split (n : ℕ) (b : ℕ → Bool) (a : Mem ℕ) :=
  let l := last (key b a) n
  tab 0 n (fun i => l (key b a i))

def classes (n : ℕ) (b : ℕ → ℕ → Bool) :=
  scan (fun _ => 0) (fun j a => split n (b j) a)

variable {i k n : ℕ} {b : ℕ → ℕ → Bool}

theorem key_eq (d : ℕ → Bool) (a : Mem ℕ) (i k) :
    key d a i = key d a k ↔ a i = a k ∧ d i = d k := by
  unfold key
  cases d i <;> cases d k <;> simp <;> omega

theorem split_of_lt (d : ℕ → Bool) (a : Mem ℕ) (hi : i < n) :
    split n d a i < n ∧ a (split n d a i) = a i ∧ d (split n d a i) = d i := by
  rw [split,tab_in _ _ hi]
  obtain ⟨h,t⟩ := last_mem (key d a) hi
  exact ⟨h,(key_eq _ _ _ _).mp t⟩

theorem bounded (b : ℕ → ℕ → Bool) (m) (hi : i < n) : classes n b m i < n := by
  cases m
  · exact Nat.zero_lt_of_lt hi
  · exact (split_of_lt _ _ hi).1

theorem fresh (b : ℕ → ℕ → Bool) (m) (hi : i < n) :
    key (b m) (classes n b m) i < 2*n := by
  have := bounded b m hi
  unfold key
  split <;> omega

theorem represents (b : ℕ → ℕ → Bool) (hi : i < n) (m : ℕ) :
    ∀ j < m, b j (classes n b m i) = b j i := by
  induction m generalizing i with
  | zero => simp
  | succ m ih =>
    intro j hj
    obtain ⟨small,t,bm⟩ := split_of_lt (b m) (classes n b m) hi
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with a|a
    · subst j; exact bm
    · exact ((ih small j a).symm.trans (congrArg (b j) t)).trans (ih hi j a)

theorem same (b : ℕ → ℕ → Bool) (hi : i < n) (hk : k < n) (m : ℕ)
    (eq : ∀ j < m, b j i = b j k) : classes n b m i = classes n b m k := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have e := (key_eq (b m) (classes n b m) i k).mpr
      ⟨ih (fun j h => eq j (by omega)),eq m (by omega)⟩
    change split _ _ (classes n b m) i = split _ _ (classes n b m) k
    rw [split,tab_in _ _ hi,tab_in _ _ hk,e]

end NR53.Refine
