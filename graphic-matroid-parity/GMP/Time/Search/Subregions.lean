import GMP.Time.Search.ShiftTypes

/-!
# Finite differences of regions

The same two operations construct the bounded candidate lists for
nodes, punctured regions, and the side sets of history chains.
Padded names and repeated candidates need no special treatment.
-/

namespace GMP.Search.Geometry

open GMP.Cost GMP.Shell GMP.Cluster GMP.Queries.Digit GMP.Reduction.ArrayCode

def minus (R A : Region) (e : ℕ) := R e ∧ ¬ A e

def without (q w : Mask) (e : ℕ) :=
  Cost.bind (q e) fun a =>
  Cost.bind (w e) fun b =>
  Cost.bind (neg b) fun c =>
  conj a c

def append : (k l : ℕ) → Names k → Names l → Names (l+k)
  | 0, _, _, u => u
  | k+1, l, t, u => (t.1,append k l t.2 u)

def anchored (k : ℕ) (t : Names k) : Names (k+1) := (1,t)

section Syntax

variable {F E : Type} [Field F] [DecidableEq F] {q w : E → Mask}

theorem exprWithout (a : Reads F q) (b : Reads F w) :
    Reads F (fun z => without (q z) (w z)) := by
  unfold Reads at *
  change Expr F (fun z : E × ℕ => without (q z.1) (w z.1) z.2)
  unfold without
  apply letExpr a
  apply letExpr
  · exact .input (.fst .arg) b
  certify_cost

omit [Field F] [DecidableEq F] in
theorem viewAppend (k l : ℕ) : View F (fun z : Names k × Names l => append k l z.1 z.2) := by
  induction k with
  | zero => exact .snd .arg
  | succ k ih =>
    exact .pair (.fst (.fst .arg)) (.comp (.pair (.snd (.fst .arg)) (.snd .arg)) ih)

end Syntax

variable {s : Store} {N k l c d : ℕ} {R A : Region} {q w : Mask}
    {t : Names k} {u : Names l} {x : ℕ}

theorem append_iff :
    x ∈ Tuple.names (l+k) (append k l t u) ↔ x ∈ Tuple.names k t ∨ x ∈ Tuple.names l u := by
  induction k with
  | zero => simp [Tuple.names,append]
  | succ k ih =>
    simp only [append,Tuple.names,Finset.mem_insert,or_assoc]
    exact or_congr Iff.rfl ih

theorem anchored_iff : x ∈ Tuple.names (k+1) (anchored k t) ↔ x = 1 ∨ x ∈ Tuple.names k t :=
  Finset.mem_insert

theorem without_spec (a : ReadsRegion N c R q) (b : ReadsRegion N d A w) :
    ReadsRegion N (c+d+5) (minus R A) (without q w) := by
  intro e he
  obtain ⟨first,cp⟩ := a e he
  obtain ⟨second,cq⟩ := b e he
  simp only [without,Cost.bind,neg,conj,minus,Bool.and_eq_true,Bool.not_eq_true']
  exact ⟨and_congr first ((Iff.of_eq (Bool.not_eq_true _)).symm.trans (not_congr second)),by omega⟩

theorem border_minus (h : Border s N (minus R A) x) : Border s N R x ∨ Border s N A x := by
  obtain ⟨⟨e,he,hit,a,b⟩,⟨f,hf,touch,out⟩⟩ := h
  by_cases yes : R f
  · have inc : A f := by
      by_contra no
      exact out ⟨yes,no⟩
    exact .inr ⟨⟨_,hf,touch,inc⟩,_,he,hit,b⟩
  exact .inl ⟨⟨_,he,hit,a⟩,_,hf,touch,yes⟩

theorem covers_minus (a : Covers s N R k t) (b : Covers s N A l u) :
    Covers s N (minus R A) (l+k) (append k l t u) := by
  refine ⟨fun x hx => ?_,fun x hx yes => ?_⟩
  · exact (append_iff.mp hx).elim (a.1 _) (b.1 _)
  exact append_iff.mpr ((border_minus yes).imp (a.2 x hx) (b.2 x hx))

theorem covers_anchored (a : Covers s N R k t) :
    Covers s N R (k+1) (anchored k t) := by
  refine ⟨fun x hx => ?_,fun x hx yes => anchored_iff.mpr (.inr (a.2 x hx yes))⟩
  rcases anchored_iff.mp hx with rfl|h
  · omega
  exact a.1 x h

end GMP.Search.Geometry
