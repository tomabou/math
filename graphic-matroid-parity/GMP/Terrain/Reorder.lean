import GMP.Terrain.Transport
import GMP.Near.Fixed.Tables
import GMP.Near.Fixed.Compile
import GMP.Panels.Front

/-!
# Returning a vertex array for the saved search chart
-/

namespace GMP.Terrain

open GMP.Cost GMP.Near.Fixed GMP.Reduction.ArrayCode GMP.Tree

abbrev Source := Array Row × Array Node

def point (p : Source × ℕ) : Node :=
  let v := p.1.2[p.2]?.getD (unseen 0)
  ((row p.1.1 v.2.2).2.1,v.2)

def lengthCode : Formula Panels.Bit (fun s : Source => s.2.size) := by fixed_formula
def pointCode : Formula Panels.Bit point := by fixed_formula

def restore := Near.Fixed.table lengthCode pointCode (0,0,0)

theorem checkedRestore : Checked Panels.Bit (fun x => keep x (restore x)) :=
  checkedTable lengthCode pointCode (0,0,0)

variable {n m : ℕ} {G : Instance (Fin n) (Fin m)} {s : Finset (Fin m)}
  {b : Array Row} {v : Array Node} {high : ℕ → ℕ}

theorem restore_spec : ∃ c, ∀ {n m} {G : Instance (Fin n) (Fin m)} {s : Finset (Fin m)}
    {b : Array Row} {high : ℕ → ℕ}, UMP.Independent G.matrix s →
    Chart G s b → Sorted n b high →
    let p := Tree.index (board G s)
    let q := restore (b,p.1.2)
    Named G s b q.1 ∧ q.2 ≤ c*(n+1) := by
  obtain ⟨c,bill⟩ := Near.Fixed.table_spec lengthCode pointCode (0,0,0)
  refine ⟨c,?_⟩
  intro n m G s b high hs chart ordered
  have forest := (G.feasible_iff_independent s).mpr hs
  obtain ⟨size,a,p,e⟩ := traversal forest
  let u := (Tree.index (board G s)).1.2
  change u.size = n at size
  obtain ⟨ok,cost⟩ := bill (b,u)
  have result : Named G s b (restore (b,u)).1 := by
    refine ⟨chart,?_⟩
    intro x
    rw [node]
    have cell : (restore (b,u)).1[x.val]? = some (point ((b,u),x.val)) :=
      ok.cell x.val (x.isLt.trans_eq size.symm)
    rw [cell,Option.getD_some,point]
    dsimp only
    have ne : x.val < u.size := x.isLt.trans_eq size.symm
    have key : u[x.val]?.getD (unseen 0) = node u x := by
      simp only [node,Array.getElem?_eq_getElem ne,Option.getD_some]
    rw [key]
    exact (e.transported hs chart ordered x).symm
  exact ⟨result,cost.trans_eq (congrArg (fun i => c*(i+1)) size)⟩

end GMP.Terrain
