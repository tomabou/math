import GMP.Outer.Laws
import GMP.Time.Search.SeedRows
import GMP.Time.Search.Core

/-!
# Initialization from the unprocessed board

No mathematical certificate or dense chart is a program argument.
The returned root list is in the order of the singleton search rows.
-/

namespace GMP.Search.Change

open GMP.Cost GMP.Graphic UMP.HI Names Ordered.Input Climb GMP.Outer

abbrev Boot := Board × Roll.Data × Core

def boot (b : Board) : Run Boot :=
  Cost.bind (Cost.size b.2) fun m =>
  Cost.bind (Cost.frame Tree.setup ((b.1.1,m),b)) fun a =>
  Cost.bind (Cost.frame seedRows ((a.2.1,a.1),a.1,a.2.2)) fun p =>
  Cost.bind (Cost.frame Core.start ((p.1.1,p.2.1),p.1.2,p.2.2.1,p.2.2.2)) fun u =>
  ret (u.1.1,u.1.2,u.2)

theorem boot_checked : Checked Bit boot := by
  certify_cost [Tree.checkedSetup (F := Bit),seedRows_checked,Core.start_checked]

variable {n m : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}

theorem boot_spec (hs : UMP.Independent G.matrix s) :
    let N := Tree.capacity n m
    let z := boot (board G s)
    z.1.1 = board G s ∧ z.1.2.1 = Tags.roots (config G.matrix s) ∧
      z.1.2.2.Ready G s (initial G.matrix s) Physical.unit ∧
      z.2 + z.1.2.2.credit G s ≤ 156 + 994*N + 159*n + 268*m + 10*(N*Nat.log 2 N) := by
  obtain ⟨same,⟨T⟩,ord,one⟩ := Tree.setup_sorted ((G.feasible_iff_independent s).mpr hs)
  obtain ⟨roots,inputs,_,ok,two⟩ := seedRows_spec hs T ord
  obtain ⟨_,read,three⟩ := Core.start_spec ok inputs
  have sz : (GMP.encode G).1 = n := rfl
  simp only [boot,Cost.size,GMP.size_mask,sz,Cost.bind,Cost.frame,ret,board]
  exact ⟨same,roots,read,by omega⟩

end GMP.Search.Change
