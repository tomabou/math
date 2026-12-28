import GMP.Hues.Access
import GMP.Hues.Edits
import GMP.Near.Pure.Probe
import GMP.Panels.Schedule.Booted

/-!
# Installing the color registry and sharing it with every near table
-/

namespace GMP.Hues

open GMP.Cost GMP.Panels GMP.Shell.Meta GMP.Search GMP.Search.Ordered.Input

variable {N n m k : ℕ}

theorem names (u : Front (Fin N)) (s : Near.Source k) (size : s.2.2.size ≤ N) :
    Near.Pure.Names s (snap u) access := by
  constructor
  · intro z ok i hi
    let a : Fin N := ⟨i,lt_of_lt_of_le hi size⟩
    change (access.alive (z,a.val)).1 = true ↔ active u a.val
    rw [Valid.alive ok,active_val]
  · intro z ok i hi
    let a : Fin N := ⟨i,lt_of_lt_of_le hi size⟩
    change (access.palette.row.read (z,a.val+1)).1 = color u a.val
    rw [Valid.row ok,color_val]
  · intro z ok j pos hj
    cases j with
    | zero => exact False.elim (Nat.lt_irrefl 0 pos)
    | succ i =>
      let a : Fin N := ⟨i,hj⟩
      change (access.palette.ref.read (z,a.val+1)).1 = color u a.val
      rw [Valid.ref ok,color_val]

variable {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t : UMP.HI.State (Node n m) Bit} {a : Frozen.Archive}

theorem start_spec (h : FrozenChart G s t k a) :
    let v := start h.pack.1.1
    let N := numRows n m
    v.1.1 = h.pack.1.1 ∧ Valid (h.atStart true) v.1.2 ∧
      v.2 + bank (h.atStart true) v.1.2 ≤ 52*N+19+40*(N*N.log2) := by
  apply seeded
  rw [FrozenChart.atStart,h.empty_front]
  exact h.seed_fits

end GMP.Hues
