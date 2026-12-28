import GMP.Time.Search.Gap
import GMP.Time.Search.Side
import GMP.Time.Search.Four

/-!
# The geometry of real and padded units

A selected input edge or active root gives one point and an empty
path. An unselected unit gives one dummy point and its path. The
same coordinates handle absent units, dormant roots, and the entire
auxiliary address range.
-/

namespace GMP.Search.Geometry

open GMP.Cost GMP.Shell GMP.Cluster GMP.Queries.Digit

abbrev Points := ℕ × ℕ
abbrev Ends := ℕ × ℕ
abbrev UnitData := ℕ × Ends
abbrev Term := UnitData × UnitData

def unitData (z : (Store × Probe.Rows) × ℕ) : Run UnitData :=
  Cost.bind (Cost.read z.1.2 z.2 Tree.blank) fun r =>
  branch (ret r.1)
    (fun _ => Cost.bind (leaf z.1.1 z.2) fun e => ret (e,1,1))
    (fun _ =>
      Cost.bind (leaf z.1.1 0) fun d =>
      Cost.bind (vertex z.1.1 r.2.1) fun a =>
      Cost.bind (vertex z.1.1 r.2.2) fun b =>
      ret (d,a,b))

def geometry (z : (Store × Probe.Rows) × Probe.Pair) : Run Term :=
  Cost.bind (unitData (z.1,z.2.1)) fun e =>
  Cost.bind (unitData (z.1,z.2.2)) fun f =>
  ret (e,f)

theorem unitData_checked : Expr Bit unitData := by
  certify_cost [exprLeaf (F := Bit),exprVertex (F := Bit)]

theorem geometry_checked : Expr Bit geometry := by certify_cost [unitData_checked]

variable {c : Store} {a : Probe.Rows} {n m H i j : ℕ} {G : Instance (Fin n) (Fin m)}
  {s : UMP.Selection m}

def atom (c : Store) (a : Probe.Rows) (i : ℕ) := (unitData ((c,a),i)).1

theorem onPoint (r : (Tree.row a i).1 = true) (c : Store) :
    atom c a i = ((leaf c i).1,1,1) ∧ (unitData ((c,a),i)).2 = 5 := by
  simp only [atom,unitData,Tree.row,Cost.bind,Cost.read,ret,branch,leaf] at *
  simp [r]

theorem off (r : (Tree.row a i).1 = false) (c : Store) :
    atom c a i = ((leaf c 0).1,(vertex c (Tree.row a i).2.1).1,(vertex c (Tree.row a i).2.2).1) ∧
      (unitData ((c,a),i)).2 = 13 := by
  simp only [atom,unitData,Tree.row,Cost.bind,Cost.read,ret,branch,leaf,vertex,Cost.mul,Cost.add] at *
  simp [r]

theorem unitData_cost (z : (Store × Probe.Rows) × ℕ) : (unitData z).2 ≤ 13 := by
  cases h : (Tree.row z.1.2 z.2).1 with
  | false => exact (off h z.1.1).2.le
  | true => exact (onPoint h z.1.1).2.le.trans (by decide)

theorem geometry_eq (c : Store) (a : Probe.Rows) (p : Probe.Pair) :
    (geometry ((c,a),p)).1 = (atom c a p.1,atom c a p.2) ∧
    (geometry ((c,a),p)).2 ≤ 28 := by
  refine ⟨rfl,?_⟩
  have := unitData_cost ((c,a),p.1)
  have := unitData_cost ((c,a),p.2)
  simp only [geometry,Cost.bind,ret]
  omega

theorem inactive (T : Tree.Chart G s a) (hn : 0 < n)
    (r : (Tree.row a i).1 = false) :
    (Tree.row a i).2.1 < n ∧ (Tree.row a i).2.2 < n := by
  have blank (e : Tree.row a i = Tree.blank) :
      (Tree.row a i).2.1 < n ∧ (Tree.row a i).2.2 < n := e.symm ▸ And.intro hn hn
  by_cases z : i = 0
  · subst i; exact blank T.null
  by_cases tail : 2*m+n < i
  · exact blank (T.aux _ tail)
  let x := Names.decode n m i
  have id : Names.num x = i :=
    Names.num_decode (Nat.pos_of_ne_zero z) (by unfold Tree.capacity; omega)
  rw [← id] at r ⊢
  rcases x with ⟨i,p⟩|v|⟨u,b⟩
  · by_cases inSet : i ∈ s
    · rw [Names.num,T.selected _ (Instance.mem_positions.mpr inSet)] at r
      contradiction
    rw [Names.num,T.other _ (mt Instance.mem_positions.mp inSet)]
    exact ⟨Fin.isLt _,Fin.isLt _⟩
  · by_cases eq : T.c v = v
    · rw [Names.num,T.root _ eq] at r
      contradiction
    rw [Names.num,T.inactive _ eq]
    exact ⟨hn,hn⟩
  rw [Names.num,Intervals.unused T]
  exact ⟨hn,hn⟩

end GMP.Search.Geometry
