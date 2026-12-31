import Rank2.OnlineLocal.Iterate

/-! Recursion on runtime data with an erased result family. The
recursive continuation is passed as a thunk. In particular a precompiled
arithmetic command occurring in the result family is never generated. -/
set_option autoImplicit false
namespace Rank2.OnlineLocal
universe u

def descend {P : ℕ → Type u} (z : Unit → P 0) (s : ∀ k, (Unit → P k) → P (k+1)) :
    ∀ k, P k
  | 0 => z ()
  | k+1 => s k (fun _ => descend z s k)

def traverse {A : Type} {P : List A → Type u} (z : Unit → P [])
    (s : ∀ i l, (Unit → P l) → P (i::l)) : ∀ l, P l
  | [] => z ()
  | i::l => s i l (fun _ => traverse z s l)

theorem cuts_length (d : ℕ) : (Sparse.cuts d).length = d := by
  induction d <;> simp [Sparse.cuts, *]

end Rank2.OnlineLocal
