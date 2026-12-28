import GMP.Near.Contact.Pack

/-!
# Constructing the terrain from the actual forest

The returned label mask and the graph in the base still form the
original board. One extra linear traversal retains the node lookup.
No endpoint or token map is assumed to be present initially.
-/

namespace GMP.Near.Contact

open GMP.Cost GMP.Queries.Digit

abbrev Ground := (Array Bool × Array Tree.Row) × Terrain
abbrev Work := Array Tree.Row × Outer.Board × Array Tree.Node

def initWith (cs : Cluster.Input → Run Cluster.Store)
    (ts : GMP.Input → Array Tree.Row → Run Tour.Points) (z : Work) : Run Ground :=
  Cost.bind (cs (z.2.1.1.1,z.1)) fun c =>
  Cost.bind (ts z.2.1.1 z.1) fun p =>
  ret ((z.2.1.2,z.1),(z.2.1.1,z.2.2),c,p)

def initializeTerrain := initWith Cluster.setup Tour.setup

def create (b : Outer.Board) : Run Ground :=
  Cost.bind (Tree.setup b) fun z =>
  Cost.bind (Tree.index z.1) fun x =>
  initializeTerrain (z.2,x)

abbrev Changes := (Outer.Board × Array Tree.Node) × (ℕ × Array Tree.Row) × Cluster.Store

private theorem checkedWith {cs : Cluster.Input → Run Cluster.Store}
    {ts : GMP.Input → Array Tree.Row → Run Tour.Points}
    (stage : Checked Bit (fun z => Reduction.ArrayCode.keep z (cs z)))
    (last : Checked Bit (fun z : Changes =>
      Reduction.ArrayCode.keep z (ts z.1.1.1 z.2.1.2))) : Checked Bit (initWith cs ts) := by
  have pre : Move Bit (fun z : Work => (z.2,z.2.1.1.1,z.1)) := by certify_cost
  have output : Move Bit (fun v : Changes × Tour.Points =>
      ((v.1.1.1.2,v.1.2.1.2),(v.1.1.1.1,v.1.1.2),v.1.2.2,v.2)) := by
    certify_cost
  have top := Checked.input pre (.frame stage)
  exact .pipe top (.pipe last (.value output))

theorem checkedInit : Checked Bit initializeTerrain :=
  checkedWith Cluster.checkedSetup (Tour.checkedSetup (d := fun z : Changes => z.1.1.1)
    (a := fun z => z.2.1.2) (by certify_cost) (by certify_cost))

theorem checkedCreate : Checked Bit create :=
  .pipe Tree.checkedSetup (.pipe (.input .swap (.frame Tree.checkedIndex)) checkedInit)

variable {n m A B C D : ℕ}

theorem construction_cost (pos : 0 < n) (bounded : n ≤ 4*m)
    (hA : A ≤ 52+57*n+224*m) (hB : B ≤ 52+57*n+224*m)
    (hC : C ≤ 3400*(n+1)*(Time.width n+1)+24*Tree.capacity n m)
    (hD : D ≤ 100+174*n+232*m) :
    A+(B+(C+(D+0+1)+1)+1)+1 ≤ 38000*(m*Time.width n) := by
  have hw := Time.width_pos pos
  have hi := Nat.le_mul_of_pos_right m hw
  have core := Nat.mul_le_mul (show n+1 ≤ 5*m by omega)
    (show Time.width n+1 ≤ 2*Time.width n by omega)
  rw [mul_mul_mul_comm] at core
  unfold Tree.capacity at hC
  rw [Nat.mul_assoc 3400] at hC
  omega

end GMP.Near.Contact

namespace GMP.Near.Contact

open GMP.Cost

variable {n m : ℕ} {G : Instance (Fin n) (Fin m)} {s : Finset (Fin m)}
    {a : Array Tree.Row} {v : Array Tree.Node} {high : ℕ → ℕ}

structure Installed (G : Instance (Fin n) (Fin m)) (s : Finset (Fin m)) (x : Ground) : Prop where
  mask : x.1.1 = GMP.mask s
  valid : Context G s x.1.2 x.2.1 x.2.2.1 x.2.2.2
  width : x.2.2.2.size = Tour.room n m
  cluster : x.2.2.1 = (Cluster.setup (n,x.1.2)).1
  points : x.2.2.2 = (Tour.setup (GMP.encode G) x.1.2).1

theorem initialize_spec (names : Tree.Named G s a v) (h : Tree.Sorted n a high) :
    let x := initializeTerrain (a,Tree.board G s,v)
    x.1.1.2 = a ∧ Installed G s x.1 ∧
    x.2 ≤ (3400*(n+1)*(Time.width n+1)+24*Tree.capacity n m) + ((100+174*n+232*m)+0+1)+1 := by
  obtain ⟨chart,index⟩ := names
  obtain ⟨ready,cost⟩ := Cluster.setup_spec h chart.null
  obtain ⟨size,order,time⟩ := Tour.setup_spec chart
  have station := Cluster.station h chart.null
  rw [chart.size] at cost
  have ord : (GMP.encode G).1 = n := rfl
  simp only [initializeTerrain,initWith,Cost.bind,ret,Tree.board,ord]
  generalize ce : Cluster.setup (n,a) = cx at station ready cost ⊢
  generalize te : Tour.setup (GMP.encode G) a = tx at size order time ⊢
  refine ⟨trivial,⟨rfl,⟨rfl,⟨chart,index⟩,station,ready,order⟩,size,(congrArg Prod.fst ce).symm,(congrArg Prod.fst te).symm⟩,?_⟩
  exact Nat.add_le_add_right (Nat.add_le_add cost
    (Nat.add_le_add_right (Nat.add_le_add_right time 0) 1)) 1

theorem create_spec (forest : G.Feasible s) (hn : 0 < n) (hm : n ≤ 4*m) :
    let y := create (Tree.board G s)
    y.1.1.2 = (Tree.setup (Tree.board G s)).1.2 ∧
    Installed G s y.1 ∧ y.2 ≤ 38000*(m*Time.width n) := by
  obtain ⟨b,_,⟨high,sorted⟩,time⟩ := Tree.setup_sorted forest
  obtain ⟨r,names,fee⟩ := Tree.index_spec forest
  have eq : (Tree.setup (Tree.board G s)).1.1 = Tree.board G s := b
  obtain ⟨rows,valid,price⟩ := initialize_spec names sorted
  simp only [create,Cost.bind,eq]
  rw [← Prod.eta (Tree.index (Tree.board G s)).1,r]
  refine ⟨rows,valid,?_⟩
  exact (Nat.add_le_add_right (Nat.add_le_add_left
    (Nat.add_le_add_right (Nat.add_le_add_left price _) _) _) _).trans
      (construction_cost hn hm time fee le_rfl le_rfl)

end GMP.Near.Contact
