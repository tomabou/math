import GMP.Time.Search.Objects

/-!
# Reading one physical row

The row of a dormant basic element is blank. Its endpoint pair is
therefore equal and its dummy point cannot occur on any real path.
The direction of an auxiliary unit matters only for side consistency.
-/

namespace GMP.Search.Geometry

open GMP.Cost GMP.Shell GMP.Cluster GMP.Queries.Digit Ordered.Input

def Way (c : Store) (n : ℕ) (p : Ends) :=
  p.1 = p.2 ∧ Valid (2*n+2) p.1 ∨
  ∃ u < n, ∃ v < n, p = ((vertex c u).1,(vertex c v).1)

structure UnitSide (c : Store) (n : ℕ) (side : Bool) (p : UnitData) : Prop where
  point : Valid (2*n+1) p.1
  way : Way c n p.2
  selected : side = true → p.2.1 = p.2.2
  other : side = false → p.1 = (leaf c 0).1

variable {c : Store} {a : Probe.Rows} {n m H i j : ℕ} {G : Instance (Fin n) (Fin m)}
  {s : UMP.Selection m} {p : Ends} {u : UnitData} {side : Bool}
  {x : Option (Ordered.Input.Node n m)}

theorem Way.bounds (h : Way c n p) (l : Prepared n a c H) :
    Valid (2*n+2) p.1 ∧ Valid (2*n+2) p.2 := by
  rcases h with ⟨eq,bound⟩|⟨i,hi,j,hj,rfl⟩
  · exact ⟨bound,eq ▸ bound⟩
  exact ⟨l.point _ hi,l.point _ hj⟩

theorem Way.unused (h : Way c n p) (l : Prepared n a c H) :
    crossing c (leaf c 0).1 p.1 p.2 = 0 := by
  rcases h with ⟨eq,_⟩|⟨i,hi,j,hj,rfl⟩
  · rw [eq,crossing_same]
  exact ite_eq_right (Bool.false_ne_true ∘ (l.unused i hi j hj).symm.trans)

theorem atom_side (T : Tree.Chart G s a) (l : Prepared n a c H) (hn : 0 < n)
    (ok : Tree.row a i = Tree.blank ∨ (Tree.row a i).1 = side) :
    UnitSide c n side (atom c a i) := by
  cases b : (Tree.row a i).1 with
  | true =>
    rw [(onPoint b c).1]
    have id : side = true := by
      rcases ok with blank|id
      · rw [blank] at b
        contradiction
      exact id.symm.trans b
    exact ⟨l.selected _ b,.inl ⟨rfl,le_rfl,by change 1 ≤ 2*n+2; omega⟩,fun _ => rfl,
      fun no => (Bool.false_ne_true (no.symm.trans id)).elim⟩
  | false =>
    obtain ⟨lo,hi⟩ := inactive T hn b
    rw [(off b c).1]
    refine ⟨l.dummy,.inr ⟨_,lo,_,hi,rfl⟩,?_,fun _ => rfl⟩
    intro yes
    change (vertex c (Tree.row a i).2.1).1 = (vertex c (Tree.row a i).2.2).1
    rcases ok with blank|id
    · rw [blank]; rfl
    exact (Bool.false_ne_true (b.symm.trans (id.trans yes))).elim

theorem symbol_side (T : Tree.Chart G s a) (l : Prepared n a c H) (hn : 0 < n)
    (ok : ∀ v, x = some v → (config G.matrix s).base v = side) :
    UnitSide c n side (atom c a (Probe.symbol x)) := by
  apply atom_side T l hn
  cases x with
  | none => exact .inl T.null
  | some v =>
    change Tree.row a (Names.num v) = Tree.blank ∨ (Tree.row a (Names.num v)).1 = side
    rw [← ok v rfl,← Frozen.part_eq T v]
    rcases v with ⟨i,b⟩|v|⟨i,b⟩
    · right
      rw [Frozen.part,Names.num,ite_eq_left (Tree.inputId_bounds _).2]
    · by_cases live : T.c v = v
      · right
        rw [Frozen.part,Names.num,T.root _ live,ite_eq_right
          (Tree.rootId_bounds m v).1.not_ge,ite_eq_left (Tree.rootId_bounds m v).2]
      exact .inl (T.inactive _ live)
    exact .inl (Intervals.unused T _ _)

theorem direct (T : Tree.Chart G s a) (l : Prepared n a c H) (hn : 0 < n)
    (i j : ℕ) :
    crossing c (atom c a i).1 (atom c a j).2.1 (atom c a j).2.2 =
      Intervals.entry (Tree.row a i) (Tree.row a j) := by
  cases bi : (Tree.row a i).1 with
  | false =>
    rw [(off bi c).1,Intervals.entry,bi]
    exact (atom_side T l hn (i := j) (.inr rfl)).way.unused l
  | true =>
    cases bj : (Tree.row a j).1 with
    | true =>
      rw [(onPoint bj c).1,Intervals.entry,bi,bj]
      exact crossing_same _ _ _
    | false =>
      obtain ⟨lo,hi⟩ := inactive T hn bj
      rw [(onPoint bi c).1,(off bj c).1,Intervals.entry,bi,bj]
      simp only [crossing,flag,Bool.false_eq_true,ite_false,ite_true]
      split
      · next h => exact (Intervals.crosses ((l.position i bi _ lo _ hi).mp h)).symm
      next h => exact (Intervals.no_cross (mt (l.position i bi _ lo _ hi).mpr h)).symm

end GMP.Search.Geometry
