import GMP.Panels.RegistryMerge
import GMP.Panels.RegistryErase
import GMP.Panels.Edit

/-!
# A ghost account for the color registry

The least callback reserve is used in the correctness proof only. The
checked procedures never inspect a proof, a front, or a reserve.
-/

namespace GMP.Panels.Registry

open GMP.Cost GMP.Structures.Mutations Colors Dispatch

variable {S : Type} {n c k : ℕ} {R : Model S} {s : State S}
  {u : Front (Fin n)} {φ : Equiv.Perm (Fin n)} {p : Listener S}

def Valid (R : Model S) (u : Front (Fin n)) (s : State S) :=
  ∃ k φ, Registration R u φ s k

theorem Registration.valid (h : Registration R u φ s k) : Valid R u s := ⟨k,φ,h⟩

noncomputable def minCredit (R : Model S) (u : Front (Fin n)) (s : State S) : ℕ := by
  classical
  exact if h : Valid R u s then Nat.find h else 0

noncomputable def credit (R : Model S) (c : ℕ) (u : Front (Fin n)) (s : State S) :=
  allowance c u (minCredit R u s)

theorem Valid.open (h : Valid R u s) : ∃ φ, Registration R u φ s (minCredit R u s) := by
  classical
  unfold minCredit
  rw [dite_eq_left h]
  exact Nat.find_spec h

theorem Registration.minCredit_le (h : Registration R u φ s k) : minCredit R u s ≤ k := by
  classical
  unfold minCredit
  rw [dite_eq_left h.valid]
  exact Nat.find_min' h.valid ⟨φ,h⟩

theorem Registration.credit_le (h : Registration R u φ s k) (c : ℕ) :
    credit R c u s ≤ allowance c u k :=
  Nat.add_le_add_right h.minCredit_le _

theorem Valid.take {t : State S} {v : Front (Fin n)} {j spent price : ℕ}
    (h : Registration R v φ t j)
    (pay : spent + allowance c v j ≤ allowance c u (minCredit R u s) + price) :
    Valid R v t ∧ spent + credit R c v t ≤ credit R c u s + price :=
  ⟨h.valid,(Nat.add_le_add_left (h.credit_le c) spent).trans pay⟩

noncomputable def catalog (level : Fin n → ℕ) (q : Directory (State S))
    (funded : Funded p (Legal n) R c) (del : q.erase.run = erase p)
    (join : q.merge.run = merge p) : Catalog q n where
  level := level
  valid := Valid R
  credit := credit R c
  price := c+80
  remove := by
    intro u s valid i active
    obtain ⟨_,h⟩ := Valid.open valid
    obtain ⟨_,reg,pay⟩ := h.erase funded active (level i)
    dsimp only
    rw [del]
    exact Valid.take reg pay
  combine := by
    intro u s valid i j req _
    obtain ⟨_,h⟩ := Valid.open valid
    obtain ⟨_,_,reg,pay⟩ := h.merge funded req.2.2 (level i)
    dsimp only
    rw [join]
    exact Valid.take reg pay

end GMP.Panels.Registry
