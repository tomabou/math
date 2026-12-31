import Rank2.RightBasis.Ready
import Rank2.RightBasis.Build

/-! Explicit array copy for extending the retained list by one entry. -/
set_option autoImplicit false
namespace Rank2.RightBasis
open Run
variable {m : ℕ}

def boundDim (n p : ℕ) := n*p+1

def extend (u : Book m) (i : Fin m) : Run (Book m) :=
  (collect fun j => Run.step (u.labels.get j) 2).bind fun v =>
    Run.step ⟨u.count+1,v.push i⟩ 4

theorem extend_ok (u : Book m) (i : Fin m) :
    Meets (extend u i) (u.put i) (6+u.count*7) 0 := by
  have hs (j : Fin u.count) : Meets (Run.step (u.labels.get j) 2) (u.labels.get j) 2 0 :=
    ⟨rfl,le_rfl,le_rfl⟩
  have h : Vector.ofFn u.labels.get = u.labels := by
    ext j hj : 1
    exact Vector.getElem_ofFn (f := u.labels.get) hj
  have he := collected hs
  rw [h] at he
  have ha : Meets (Run.step (u.put i) 4) (u.put i) 4 0 := ⟨rfl,le_rfl,le_rfl⟩
  unfold extend
  exact (he.bind ha).weaken (by omega) le_rfl

end Rank2.RightBasis
