import GMP.Time.Search.Subregions

/-!
# Regions with one hole

Numeric node zero is the empty set of edges. The two candidate
ports of each node may have the same repeated padding name. There
are no disjointness requirements on the two defining clusters.
-/

namespace GMP.Search.Geometry

open GMP.Cost GMP.Shell GMP.Cluster GMP.Queries.Digit GMP.Reduction.ArrayCode

abbrev Shape := ℕ × ℕ

def rim (s : Store) (i : ℕ) : Run (Names 2) :=
  Cost.bind (treeNode s i) fun a => ret (a.boundaryA,a.boundaryB,())

def punctured (s : Store) (p : Shape) : Mask :=
  without (span s p.1) (span s p.2)

def region (s : Store) (p : Shape) := minus (owns s p.1) (owns s p.2)

def margin (s : Store) (p : Shape) : Run (Names 5) :=
  Cost.bind (rim s p.1) fun a =>
  Cost.bind (rim s p.2) fun b =>
  ret (anchored 4 (append 2 2 a b))

section Syntax

variable {F : Type} [Field F] [DecidableEq F]

theorem exprRim : Expr F (fun z : Store × ℕ => rim z.1 z.2) := by
  change Expr F (fun z : Store × ℕ => Cost.bind (treeNode z.1 z.2) (fun a =>
    ret (a.2.2.2.2.2.2.1,a.2.2.2.2.2.2.2,())))
  apply letExpr (exprTreeNode (F := F))
  exact .value (Tuple.scalar .index 2) (.pair
    (.fst (.snd (.snd (.snd (.snd (.snd (.snd (.snd .arg))))))))
    (.pair (.snd (.snd (.snd (.snd (.snd (.snd (.snd (.snd .arg)))))))) (.lit .unit ())))

theorem readsSpan : Reads F (fun z : Store × ℕ => span z.1 z.2) :=
  Expr.input (.pair (.fst (.fst .arg)) (.pair (.snd (.fst .arg)) (.snd .arg))) exprSpan

theorem exprPunctured : Reads F (fun z : Store × Shape => punctured z.1 z.2) :=
  exprWithout (E := Store × Shape)
    (q := fun z => span z.1 z.2.1) (w := fun z => span z.1 z.2.2)
    (Expr.input (.pair (.fst (.fst .arg)) (.pair (.fst (.snd (.fst .arg))) (.snd .arg))) exprSpan)
    (Expr.input (.pair (.fst (.fst .arg)) (.pair (.snd (.snd (.fst .arg))) (.snd .arg))) exprSpan)

theorem exprMargin : Expr F (fun z : Store × Shape => margin z.1 z.2) := by
  unfold margin
  apply letExpr
  · exact .input (.pair (.fst .arg) (.fst (.snd .arg))) exprRim
  apply letExpr
  · exact .input (.pair (.fst (.fst .arg)) (.snd (.snd (.fst .arg)))) exprRim
  exact .value (Tuple.scalar .index 5) (.pair (.lit .index 1)
    (.comp (.pair (.snd (.fst .arg)) (.snd .arg)) (viewAppend 2 2)))

end Syntax

variable {s : Store} {N K H i j e x : ℕ}

theorem rim_cost (s : Store) (i : ℕ) : (rim s i).2 = 2 := rfl
theorem margin_cost (s : Store) (p : Shape) : (margin s p).2 = 6 := rfl

theorem span_reads (s : Store) (N i : ℕ) : ReadsRegion N 7 (owns s i) (span s i) :=
  fun e _ => ⟨(span_spec s i e).1,(span_spec s i e).2.le⟩

theorem punctured_spec (s : Store) (N : ℕ) (p : Shape) :
    ReadsRegion N 19 (region s p) (punctured s p) :=
  without_spec (span_reads _ _ _) (span_reads _ _ _)

theorem owns_zero (l : Layout s N K H) (e : ℕ) : ¬ owns s 0 e := by
  simp [owns,l.null,Node.owns,Node.past,nullNode]

theorem rim_iff (s : Store) (i x : ℕ) :
    x ∈ Tuple.names 2 (rim s i).1 ↔ externalAt s i x := by
  simp [Tuple.names,rim,Cost.bind,ret,externalAt,node]

theorem rim_boundary (l : Layout s N K H) (hi : i ≤ K)
    (h : x ∈ Tuple.names 2 (rim s i).1) (nz : x ≠ 0) :
    Valid (N+1) x ∧ Border s N (owns s i) x := by
  rw [rim_iff] at h
  rcases Nat.eq_zero_or_pos i with rfl|pos
  · simp [externalAt,l.null,nullNode,Node.boundaryA,Node.boundaryB,nz] at h
  exact (l.frontier _ ⟨pos,hi⟩ _ nz).mp h

theorem rim_cover (l : Layout s N K H) (hi : i ≤ K) :
    Covers s N (owns s i) 2 (rim s i).1 := by
  constructor
  · intro x hx
    rcases Nat.eq_zero_or_pos x with rfl|pos
    · exact Nat.zero_le _
    exact (rim_boundary l hi hx (Nat.ne_of_gt pos)).1.2
  intro x hx b
  rcases Nat.eq_zero_or_pos i with rfl|pos
  · obtain ⟨f,_,_,inF⟩ := b.1
    exact (owns_zero l _ inF).elim
  exact (rim_iff _ _ _).mpr (l.boundary ⟨pos,hi⟩ hx b)

theorem anchor (l : Layout s N K H) (hi : i ≤ K) (hj : j ≤ K) :
    Anchor s N (region s (i,j)) 5 (margin s (i,j)).1 := by
  let t := append 2 2 (rim s i).1 (rim s j).1
  refine ⟨covers_anchored (covers_minus (rim_cover l hi) (rim_cover l hj)),?_,?_⟩
  · exact anchored_iff.mpr (.inl rfl)
  intro x hx
  by_cases zero : x = 0
  · exact .inl zero
  change x ∈ Tuple.names 5 (anchored 4 t) at hx
  rcases anchored_iff.mp hx with root|mem
  · exact .inr (.inl root)
  rcases (append_iff (k := 2) (l := 2) (t := (rim s i).1) (u := (rim s j).1)).mp mem with outer|inner
  · obtain ⟨valid,_,f,hf,touch,out⟩ := rim_boundary l hi outer zero
    exact .inr (.inr ⟨valid,fun all => out (all _ hf touch).1⟩)
  obtain ⟨valid,⟨e,he,touch,inside⟩,_⟩ := rim_boundary l hj inner zero
  exact .inr (.inr ⟨valid,fun all => (all _ he touch).2 inside⟩)

end GMP.Search.Geometry
