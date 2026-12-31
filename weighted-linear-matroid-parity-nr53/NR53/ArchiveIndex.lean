import NR53.BisectCost

/-! Append-only files and upper bounds found by a paid binary search. The end of the live data acts as a sentinel. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Front.Archive
open Finset
variable {F X Y : Type} [Field F] {I : Type*} {T : I → ℝ}
variable {i j k l m n t u b r σ : ℕ}

abbrev File (X : Type) := ℕ × Mem X

def nil (z : X) : File X := (0,fun _ => z)
def snoc (q : File X) (x : X) : File X := (q.1+1,store q.2 q.1 x)

@[simp] theorem snoc_get (q : File X) (x : X) : (snoc q x).2 q.1 = x := by
  simp [snoc]

theorem snoc_prior {q : File X} (x : X) (h : i < q.1) :
    (snoc q x).2 i = q.2 i := by simp [snoc,store,h.ne]

def stopAt (n : ℕ) (p : ℕ → Bool) (i : ℕ) := decide (n ≤ i) || p i
def cut (n : ℕ) (p : ℕ → Bool) := Bisect.boundary (stopAt n p) n

structure Split (n : ℕ) (p : ℕ → Bool) (k : ℕ) : Prop where
  bound : k ≤ n
  before : ∀ i < k, p i = false
  after : ∀ i, k ≤ i → i < n → p i = true

theorem Split.exact {p : ℕ → Bool} (h : Split n p k) : cut n p = k := by
  obtain ⟨l,r,u⟩ := Bisect.spec (n:=n) (f:=stopAt n p) (by simp [stopAt])
  unfold cut
  apply le_antisymm
  · by_contra! a
    have e := h.after _ (Nat.le_sub_one_of_lt a) (by omega)
    have f := u (by omega)
    simp [stopAt,e] at f
  by_contra! a
  have c := (a.trans_le h.bound).not_ge
  simp [stopAt,h.before _ a,c] at r

theorem split_of_monotone {p : ℕ → Bool}
    (h : ∀ i j, i ≤ j → j < n → p i = true → p j = true) :
    Split n p (cut n p) := by
  obtain ⟨l,r,u⟩ := Bisect.spec (n:=n) (f:=stopAt n p) (by simp [stopAt])
  unfold cut
  refine ⟨l,?_,?_⟩
  · intro i a
    apply Bool.eq_false_iff.mpr
    intro e
    have v := h i _ (Nat.le_sub_one_of_lt a) (by omega) e
    have z := u (by omega)
    simp [stopAt,v] at z
  intro i a t
  apply h _ i a t
  simpa [stopAt,(a.trans_lt t).not_ge] using r

end NR53.Front.Archive
