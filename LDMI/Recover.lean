import LDMI.Dual

/-! Storing routes as masks suffices. A rigid support matching can be
read from the intersection of the supports before and after one principal
pivot. This operation is needed once per augmentation, not per route. -/

open Finset
open scoped symmDiff
namespace LDMI
variable {V K : Type*} [DecidableEq V] [Fintype V] [Field K]
  {A B : Mat V K} {s : Finset V} {m : V → V} {i j : V}

theorem Rigid.partner (h : Rigid (Edge A) s m) (a : Alt A) (c : Alt B) (p : Pivot A s B)
    (hi : i ∈ s) (hj : j ∈ s) : Edge A i j ∧ Edge B i j ↔ j = m i := by
  have pm : Edge B i j ↔ Reg A (s \ {i,j}) := by
    rw [← reg_two c,p.reg a c,xor_subset (by grind)]
  rw [pm]
  constructor
  · rintro ⟨e,q⟩
    obtain ⟨n,hn⟩ := q.matching a
    have l := hn.link (x := i) (y := j) (by simp) (by simp) (a.ne e) e (a.flip e)
    rw [show insert i (insert j (s \ {i,j})) = s by grind] at l
    exact (link_l (m := n)).symm.trans (h.2 _ l i hi)
  · rintro rfl
    exact ⟨h.1.edge hi,(h.remove hi).reg a⟩

end LDMI
