import Mathlib.Logic.Equiv.Fin.Basic
import Rank2.Stack

/-! Fixed numbering of the two coordinates of each variable and of
the extra border position used by a transfer test. -/
set_option autoImplicit false
namespace Rank2.OnlineLocal

def number (m : ℕ) : Line m ≃ Fin (2*m) :=
  finProdFinEquiv.trans (finCongr (Nat.mul_comm m 2))

def border (m : ℕ) : Fin (m*2+1) ≃ Line m ⊕ Unit :=
  finSumFinEquiv.symm.trans (Equiv.sumCongr finProdFinEquiv.symm finOneEquiv)

end Rank2.OnlineLocal
