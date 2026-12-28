import GMP.Cluster.Mesh.Code

/-!
# Cost and values of the mesh tables
-/

namespace GMP.Cluster.Mesh

open GMP.Cost GMP.Shell GMP.Reduction.ArrayCode GMP.Cluster.Order

def address (s : Source) (i : ℕ) :=
  if i = 0 then rank s.2.2.2.1 1 else
  if (Tree.row s.1 i).1 then rank s.2.2.2.1 (Comb.branchId (Tree.row s.1 i).2.1) else 0

def interval (s : Source) (i : ℕ) : Interval :=
  if i = 0 then (0,0) else
  let x := load s.2.2.2.2 i+1
  (x,(Rake.shapeOf s.2.1 x).past)

def incident (s : Source) (i : ℕ) := relabel (rank s.2.2.2.1) (ports (Rake.shapeOf s.2.1) i)

theorem rank_eq (m : Table) (e : ℕ) : readRank m e = (rank m e,2) := rfl

theorem name_spec (s : Source) (i : ℕ) :
    (name s i).1 = address s i ∧ (name s i).2 ≤ 11 := by
  have rd : Cost.read s.1 i Tree.blank = (Tree.row s.1 i,1) := rfl
  by_cases eq : i = 0
  · simp [name,branch,Cost.eq,eq,rank_eq,address]
  cases h : (Tree.row s.1 i).1 <;>
    simp [name,branch,Cost.eq,eq,Cost.bind,rd,h,ret,Comb.branchName_spec,rank_eq,address]

theorem side_spec (s : Source) (i : ℕ) :
    (side s i).1 = interval s i ∧ (side s i).2 ≤ 43 := by
  have rd : Cost.read s.2.2.2.2 i 0 = (load s.2.2.2.2 i,1) := rfl
  obtain ⟨get,cost⟩ := Comb.readCell_spec s.2.1 (load s.2.2.2.2 i+1)
  by_cases eq : i = 0
  · simp [side,branch,Cost.eq,eq,ret,interval]
  simp [side,branch,Cost.eq,eq,Cost.bind,Cost.add,rd,ret,interval,get,Rake.shapeOf]
  omega

theorem triple_spec (f : Shape) (x : ℕ) :
    (triple x (f x)).1 = ports f x ∧ (triple x (f x)).2 ≤ 8 := by
  by_cases eq : x = 1 <;> simp [triple,ports,branch,Cost.eq,eq,Cost.bind,Cost.sub,ret]

theorem edges_spec (s : Source) (x : ℕ) :
    (edges s x).1 = incident s x ∧ (edges s x).2 ≤ 55 := by
  obtain ⟨get,cost⟩ := Comb.readCell_spec s.2.1 x
  obtain ⟨eq,c⟩ := triple_spec (Rake.shapeOf s.2.1) x
  unfold Rake.shapeOf at eq c
  simp only [edges,Cost.bind,get,rank_eq,ret,eq]
  exact ⟨rfl,by omega⟩

theorem lengths_eq (s : Source) :
    lengths s = ((s.1.size+1,s.2.2.1.1+1,s.2.2.1.1+2),8) := rfl

structure Stored (s : Source) (a : Mesh) : Prop where
  names : ∀ i, i ≤ s.1.size → load a.1 i = address s i
  sides : ∀ i, i ≤ s.2.2.1.1 → a.2.1[i]?.getD (0,0) = interval s i
  ports : ∀ i, i ≤ s.2.2.1.1+1 → a.2.2[i]?.getD (0,0,0) = incident s i

theorem setup_spec (s : Source) :
    let z := setup s
    Stored s z.1 ∧ z.2 ≤ 213+18*s.1.size+112*s.2.2.1.1 := by
  obtain ⟨_,a,c₀⟩ := fill_spec (n := s.1.size+1) (g := name s) 0
    (fun i _ => (name_spec s i).2)
  obtain ⟨_,b,c₁⟩ := fill_spec (n := s.2.2.1.1+1) (g := side s) (0,0)
    (fun i _ => (side_spec s i).2)
  obtain ⟨_,c,c₂⟩ := fill_spec (n := s.2.2.1.1+2) (g := edges s) (0,0,0)
    (fun i _ => (edges_spec s i).2)
  simp only [setup,Cost.bind,lengths_eq,ret]
  refine ⟨⟨?_,?_,?_⟩,by omega⟩
  · intro i hi
    rw [load,a _ (Nat.lt_succ_of_le hi),Option.getD_some,(name_spec s i).1]
  · intro i hi
    rw [b _ (Nat.lt_succ_of_le hi),Option.getD_some,(side_spec s i).1]
  intro i hi
  rw [c _ (Nat.lt_succ_of_le hi),Option.getD_some,(edges_spec s i).1]

end GMP.Cluster.Mesh
