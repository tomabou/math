import GMP.Ownership.Events

/-! # The two loop rules with owner tracking -/

namespace GMP.Execution.Ownership

variable {X : Type}

def rounds (a : Action (ℕ × X) X) : ℕ → ℕ → Action X X
  | 0, _, x, s => ⟨(x,[.guard]),s⟩
  | n+1, i, x, s =>
    let y := a (i,x) (s.pair .empty)
    let z := rounds a n (i+1) y.result.1 y.bank
    ⟨(z.result.1,.guard :: (y.result.2 ++ .arithmetic :: z.result.2)),z.bank⟩

def early (a : Action (ℕ × X) (X × Bool)) : ℕ → ℕ → Action X X
  | 0, _, x, s => ⟨(x,[.guard]),s⟩
  | n+1, i, x, s =>
    let y := a (i,x) (s.pair .empty)
    if y.result.1.2 then
      ⟨(y.result.1.1,.guard :: (y.result.2 ++ [.guard])),y.bank.left⟩
    else
      let z := early a n (i+1) y.result.1.1 y.bank.left
      ⟨(z.result.1,.guard :: (y.result.2 ++ .guard :: .arithmetic :: z.result.2)),z.bank⟩

theorem rounds_good {a : Action (ℕ × X) X} {f : ℕ × X → Log X}
    (h : ∀ y t, Good t (f y) (a y t)) (n i : ℕ) (x : X) (s : Bank) :
    Good s (repeatFrom f n i x) (rounds a n i x s) := by
  induction n generalizing i x s with
  | zero => exact ⟨rfl,Balance.same s⟩
  | succ n ih =>
    let y := a (i,x) (s.pair .empty)
    have u := h (i,x) (s.pair .empty)
    have v := ih (i+1) y.result.1 y.bank
    have b := u.balance.index
    rw [← u.same] at b
    rw [rounds,repeatFrom,← u.same]
    constructor
    · dsimp only [y] at v
      dsimp only
      rw [v.same]
    refine (b.trans v.balance).mono ?_
    simp only [List.length_append,List.length_cons,y]
    omega

theorem early_good {a : Action (ℕ × X) (X × Bool)} {f : ℕ × X → Log (X × Bool)}
    (h : ∀ y t, Good t (f y) (a y t)) (n i : ℕ) (x : X) (s : Bank) :
    Good s (stopFrom f n i x) (early a n i x s) := by
  induction n generalizing i x s with
  | zero => exact ⟨rfl,Balance.same s⟩
  | succ n ih =>
    let y := a (i,x) (s.pair .empty)
    have u := h (i,x) (s.pair .empty)
    have b := u.balance.index.flag
    rw [← u.same] at b
    rw [early,stopFrom,← u.same]
    dsimp only
    split
    · refine ⟨rfl,b.mono ?_⟩
      simp only [List.length_append,List.length_cons]
      omega
    have v := ih (i+1) y.result.1.1 y.bank.left
    constructor
    · dsimp only [y] at v
      dsimp only
      rw [v.same]
    refine (b.trans v.balance).mono ?_
    simp only [List.length_append,List.length_cons,y]
    omega

end GMP.Execution.Ownership
