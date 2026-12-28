import GMP.Time.Search.Rim

/-!
# A fixed number of holes

For k holes the list of 2k+3 candidates includes both ports of
each hole, the anchor, and both ports of the containing cluster.
Repeated holes and null slots are permitted.
-/

namespace GMP.Search.Geometry

open GMP.Cost GMP.Shell GMP.Cluster GMP.Reduction.ArrayCode

def punched (s : Store) (i : ℕ) : (k : ℕ) → Names k → Mask
  | 0, _ => span s i
  | k+1, t => without (punched s i k t.2) (span s t.1)

def outlineMany (s : Store) (i : ℕ) : (k : ℕ) → Names k → Run (Names (2*k+3))
  | 0, _ => Cost.bind (rim s i) fun a => ret (anchored 2 a)
  | k+1, t =>
    Cost.bind (rim s t.1) fun r =>
    Cost.bind (outlineMany s i k t.2) fun a =>
    ret (append 2 (2*k+3) r a)

section Syntax

variable {F : Type} [Field F] [DecidableEq F]

theorem exprPunched (k : ℕ) :
    Reads F (fun z : (Store × ℕ) × Names k => punched z.1.1 z.1.2 k z.2) := by
  induction k with
  | zero => exact readsSpan.focus (.fst .arg)
  | succ k ih =>
    simp only [punched]
    exact exprWithout (E := (Store × ℕ) × Names (k+1))
      (q := fun z => punched z.1.1 z.1.2 k z.2.2) (w := fun z => span z.1.1 z.2.1)
      (Expr.input (.pair (.pair (.fst (.fst .arg)) (.snd (.snd (.fst .arg)))) (.snd .arg)) ih)
      (Expr.input (.pair (.fst (.fst (.fst .arg)))
        (.pair (.fst (.snd (.fst .arg))) (.snd .arg))) exprSpan)

theorem exprOutlineMany (k : ℕ) :
    Expr F (fun z : (Store × ℕ) × Names k => outlineMany z.1.1 z.1.2 k z.2) := by
  induction k with
  | zero =>
    unfold outlineMany
    apply letExpr
    · exact .input (.fst .arg) exprRim
    exact .value (Tuple.scalar .index 3) (.pair (.lit .index 1) (.snd .arg))
  | succ k ih =>
    unfold outlineMany
    apply letExpr
    · exact .input (.pair (.fst (.fst .arg)) (.fst (.snd .arg))) exprRim
    apply letExpr
    · exact .input (.pair (.fst (.fst .arg)) (.snd (.snd (.fst .arg)))) ih
    exact .value (Tuple.scalar .index (2*k+3+2))
      (.comp (.pair (.snd (.fst .arg)) (.snd .arg)) (viewAppend 2 (2*k+3)))

end Syntax

variable {s : Store} {N K H i k j : ℕ} {t : Names k} {R : Region}

theorem outlineMany_cost (s : Store) (i k : ℕ) (t : Names k) :
    (outlineMany s i k t).2 = 3+4*k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [outlineMany,Cost.bind,rim_cost,ret,ih]
    omega

theorem empty_difference (s : Store) (i : ℕ) (t : Names 0) :
    difference s i (Tuple.names 0 t) = owns s i := by
  funext e
  simp [difference,Tuple.names]

theorem next_difference (s : Store) (i k : ℕ) (t : Names (k+1)) :
    difference s i (Tuple.names (k+1) t) =
      minus (difference s i (Tuple.names k t.2)) (owns s t.1) := by
  funext e
  simp only [difference,Tuple.names,Finset.forall_mem_insert,minus]
  exact propext (by tauto)

theorem punched_spec (s : Store) (N i k : ℕ) (t : Names k) :
    ReadsRegion N (7+12*k) (difference s i (Tuple.names k t)) (punched s i k t) := by
  induction k with
  | zero =>
    rw [empty_difference]
    exact span_reads s N i
  | succ k ih =>
    rw [next_difference,show 7+12*(k+1) = 7+12*k+7+5 by omega]
    exact without_spec (ih t.2) (span_reads s N t.1)

theorem anchorRim (l : Layout s N K H) (hi : i ≤ K) :
    Anchor s N (owns s i) 3 (anchored 2 (rim s i).1) := by
  refine ⟨covers_anchored (rim_cover l hi),anchored_iff.mpr (.inl rfl),?_⟩
  intro x hx
  rcases anchored_iff.mp hx with root|mem
  · exact .inr (.inl root)
  by_cases zero : x = 0
  · exact .inl zero
  obtain ⟨valid,_,e,he,hit,out⟩ := rim_boundary l hi mem zero
  exact .inr (.inr ⟨valid,fun all => out (all _ he hit)⟩)

theorem Anchor.punch (a : Anchor s N R k t) (l : Layout s N K H) (hj : j ≤ K) :
    Anchor s N (minus R (owns s j)) (k+2) (append 2 k (rim s j).1 t) := by
  have b := rim_cover l hj
  refine ⟨⟨?_,?_⟩,(append_iff (k := 2) (l := k) (t := (rim s j).1) (u := t)).mpr (.inr a.2.1),?_⟩
  · exact fun x hx => ((append_iff (k := 2) (l := k) (t := (rim s j).1) (u := t)).mp hx).elim (b.1 _) (a.1.1 _)
  · intro x hx border
    exact (append_iff (k := 2) (l := k) (t := (rim s j).1) (u := t)).mpr ((border_minus border).symm.imp (b.2 x hx) (a.1.2 x hx))
  intro x hx
  rcases (append_iff (k := 2) (l := k) (t := (rim s j).1) (u := t)).mp hx with outer|mem
  · by_cases zero : x = 0
    · exact .inl zero
    obtain ⟨valid,⟨e,he,touch,inside⟩,_⟩ := rim_boundary l hj outer zero
    exact .inr (.inr ⟨valid,fun all => (all _ he touch).2 inside⟩)
  exact (a.2.2 x mem).sub (fun _ _ z => z.1)

theorem anchorMany (l : Layout s N K H) (hi : i ≤ K)
    (holes : ∀ j ∈ Tuple.names k t, j ≤ K) :
    Anchor s N (difference s i (Tuple.names k t)) (2*k+3) (outlineMany s i k t).1 := by
  induction k with
  | zero =>
    rw [empty_difference]
    exact anchorRim l hi
  | succ k ih =>
    rw [Tuple.names,Finset.forall_mem_insert] at holes
    rw [next_difference]
    exact (ih holes.2).punch l holes.1

end GMP.Search.Geometry
