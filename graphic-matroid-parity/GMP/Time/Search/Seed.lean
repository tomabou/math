import GMP.Time.Search.Stock
import GMP.Time.Search.First

/-!
# Combining the live registry with the initial roll of roots

The rows used by the equality proofs below are exactly the rows
constructed from the selected labels at entry.
-/

namespace GMP.Search.Change.Registry

open GMP.Cost GMP.Graphic UMP.HI Names Ordered.Input Climb

def start (z : ℕ × Probe.Rows × Roll.Data) : Run (Roll.Data × Registry) :=
  Cost.bind (Cost.size z.2.1) fun N =>
  Cost.bind (Cost.frame First.start (((z.1,N),z.2.1),z.2.2,N)) fun a =>
  Cost.bind (Cost.frame Stock.start ((a.1.2,a.2),a.1.1)) fun b =>
  ret (b.1.2.1,(b.2.1,b.1.2.2.2,b.2.2.1),(b.1.2.2.1,b.2.2.2.1),b.1.1,b.2.2.2.2)

theorem start_checked : Checked Bit start := by
  certify_cost [First.start_checked,Stock.start_checked]

variable {n m : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m} {a : Probe.Rows}

theorem start_spec (T : Tree.Chart G s a) (ord : ∃ high, Tree.Sorted n a high) :
    let N := Tree.capacity n m
    let r := Tags.roots (config G.matrix s)
    let u := start (m,a,r)
    u.1.1 = r ∧ u.1.2.rows = a ∧
      u.1.2.Ready G s (initial G.matrix s) Physical.unit ∧
      u.2 + u.1.2.group.charge ≤ 63 + 70*N + 89*n + 10*(N*Nat.log 2 N) := by
  obtain ⟨keep,tags,time,bill⟩ := First.start_spec G.matrix s
  obtain ⟨dir,image,cuts,code,cost⟩ := Stock.start_spec n m G.matrix s
  simp only [start,Cost.size,T.size,Cost.bind,Cost.frame,ret,keep,rows,witness,group]
  refine ⟨trivial,trivial,⟨initial_ok G.matrix s,⟨dir,time,image,Routes.initial_named⟩,⟨tags,cuts⟩,⟨T⟩,ord,
    Physical.initial _ _,code⟩,?_⟩
  simp only [Group.charge,Group.directory,Group.timeline]
  omega

end GMP.Search.Change.Registry
