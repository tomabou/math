import GMP.Time.Search.Seed
import GMP.Time.Search.InputList

/-!
# Building both permutations and the initial search tables
-/

namespace GMP.Search.Change

open GMP.Cost GMP.Graphic UMP.HI Names Ordered.Input Climb

abbrev SeedRows := Roll.Data × Array ℕ × Registry

def seedRows (z : (ℕ × ℕ) × Probe.Rows) : Run SeedRows :=
  Cost.bind (Cost.frame RootIds.build (z.1.2,z)) fun a =>
  Cost.bind (Cost.frame InputList.build ((a.1,a.2.2),a.1,a.2.1)) fun b =>
  Cost.bind (Cost.frame Registry.start (b.2.2,b.1.1,b.2.1,b.1.2)) fun c =>
  ret (c.2.1,c.1,c.2.2)

theorem seedRows_checked : Checked Bit seedRows := by
  certify_cost [RootIds.build_checked,InputList.build_checked,Registry.start_checked]

variable {n m : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m} {a : Probe.Rows}

theorem seedRows_spec (hs : UMP.Independent G.matrix s)
    (T : Tree.Chart G s a) (ord : ∃ high, Tree.Sorted n a high) :
    let N := Tree.capacity n m
    let z := seedRows ((n,m),a)
    z.1.1 = Tags.roots (config G.matrix s) ∧ z.1.2.1.toList = (config G.matrix s).input.map num ∧
      z.1.2.2.rows = a ∧ z.1.2.2.Ready G s (initial G.matrix s) Physical.unit ∧
      z.2 + z.1.2.2.group.charge ≤ 79 + 70*N + 102*n + 44*m + 10*(N*Nat.log 2 N) := by
  obtain ⟨r,one⟩ := RootIds.build_spec T hs
  obtain ⟨p,inputs,two⟩ := InputList.build_spec T
  obtain ⟨same,rows,ok,three⟩ := Registry.start_spec T ord
  simp only [seedRows,Cost.bind,Cost.frame,ret,r,p]
  exact ⟨same,inputs,rows,ok,by omega⟩

end GMP.Search.Change
