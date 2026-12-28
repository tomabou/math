import GMP.Time.Search.MarkSlots

/-!
# Computing the selector on the complement of marked slots

All expressions explicitly evaluate the four-hole membership test
and the path tests on incident edges of the eleven candidates.
-/

namespace GMP.Search.Geometry

open GMP.Reduction.ArrayCode GMP.Cost GMP.Shell GMP.Cluster GMP.Queries.Digit

abbrev TypeId := ℕ × ℕ
abbrev Pattern := Four × ℕ

def color (s : Store) (i : ℕ) (a : Four) (p : Ink) :=
  Cost.bind (outlineMany s i 4 (tuples a)) fun t =>
  encode s (punched s i 4 (tuples a)) (paint s p) 11 t

def decodeAt (s : Store) (i : ℕ) (a : Four) (z c u : ℕ) :=
  Cost.bind (outlineMany s i 4 (tuples a)) fun t =>
  Cost.bind (rim s c) fun r =>
  Cost.bind (narrow s 11 t z (span s c) 2 r) fun w =>
  dot 2 u w

def figure (s : Store) (e c : ℕ) :=
  Cost.bind (rim s c) fun t => signature s e 2 t

def kind (s : Store) (d i e : ℕ) : TypeId :=
  let j := place s d i e
  (j,(figure s e (childAt s d i j)).1)

def pattern (s : Store) (d i : ℕ) (p : Ink) : Pattern :=
  let y := tokens s d i p
  (y,(color s i (cuts s d i y) p).1)

def proper (d : ℕ) (k : TypeId) := k.1 ≤ 2^d ∧ k.2 < 4
def fits (d : ℕ) (r : Pattern) := bounded (base d) r.1 ∧ r.2 < 2048

theorem viewTuples : View Bit tuples :=
  .pair (.fst .arg) (.pair (.fst (.snd .arg))
    (.pair (.fst (.snd (.snd .arg))) (.pair (.snd (.snd (.snd .arg))) (.lit .unit ()))))

theorem exprColor :
    Expr Bit (fun z : ((Store × ℕ) × Four) × Ink => color z.1.1.1 z.1.1.2 z.1.2 z.2) := by
  let E := ((Store × ℕ) × Four) × Ink
  unfold color
  apply letExpr
  · exact .input (.pair (.fst (.fst .arg)) (.comp (.snd (.fst .arg)) viewTuples)) (exprOutlineMany 4)
  exact exprEncode (F := Bit) (E := E) (s := fun z => z.1.1.1)
    (q := fun z => punched z.1.1.1 z.1.1.2 4 (tuples z.1.2)) (w := fun z => paint z.1.1.1 z.2)
    (.fst (.fst (.fst .arg)))
    ((exprPunched (F := Bit) 4).focus (q := fun z : E => (z.1.1,tuples z.1.2)) (.pair (.fst (.fst .arg)) (.comp (.snd (.fst .arg)) viewTuples)))
    (exprPaint.focus (q := fun z : E => (z.1.1.1,z.2)) (.pair (.fst (.fst (.fst .arg))) (.snd .arg))) 11

theorem exprDecodeAt : Expr Bit (fun z : ((Store × ℕ) × Four) × ℕ × ℕ × ℕ =>
    decodeAt z.1.1.1 z.1.1.2 z.1.2 z.2.1 z.2.2.1 z.2.2.2) := by
  unfold decodeAt
  apply letExpr
  · exact .input (.pair (.fst (.fst .arg)) (.comp (.snd (.fst .arg)) viewTuples)) (exprOutlineMany 4)
  apply letExpr
  · exact .input (.pair (.fst (.fst (.fst (.fst .arg)))) (.fst (.snd (.snd (.fst .arg))))) exprRim
  apply letExpr
  · exact .input (.pair
      (.pair (.pair (.fst (.fst (.fst (.fst (.fst .arg))))) (.fst (.snd (.snd (.fst (.fst .arg))))))
        (.pair (.snd (.fst .arg)) (.fst (.snd (.fst (.fst .arg))))))
      (.snd .arg)) (exprNarrow (s := Prod.fst) (q := fun x : Store × ℕ => span x.1 x.2) (.fst .arg) readsSpan 11 2)
  exact .input (.pair (.snd (.snd (.snd (.fst (.fst (.fst .arg)))))) (.snd .arg)) (exprDot 2)

theorem exprFigure : Expr Bit (fun z : (Store × ℕ) × ℕ => figure z.1.1 z.1.2 z.2) := by
  unfold figure
  apply letExpr
  · exact .input (.pair (.fst (.fst .arg)) (.snd .arg)) exprRim
  exact .input (.pair (.fst (.fst .arg)) (.snd .arg)) (exprSignature 2)

theorem kind_proper (s : Store) (d i e : ℕ) : proper d (kind s d i e) :=
  ⟨place_le s d i e,signature_lt s e 2 (rim s (childAt s d i (place s d i e))).1⟩

theorem pattern_fits (s : Store) (d i : ℕ) (p : Ink) : fits d (pattern s d i p) :=
  by
  simp only [fits,pattern,color,Cost.bind]
  constructor
  · exact tokens_bound s d i p
  rw [show 2048 = (2:ℕ)^11 from rfl]
  apply encode_lt

theorem figure_price (s : Store) (e c : ℕ) : (figure s e c).2 ≤ 51 := by
  have := signature_le s e 2 (rim s c).1
  simp only [figure,Cost.bind,rim_cost]
  omega

theorem value_bind {X : Type} (r : Run X) (f : X → Run Bool) : value (Cost.bind r f) = value (f r.1) := rfl

variable {s : Store} {p : Ink} {N K H d i j e f c : ℕ} {y : Four}
    (L : Layout s N K H) (g : Incidence s N)

include L g

theorem color_price (hi : i ≤ K) (d : ℕ) (y : Four) (p : Ink) :
    (color s i (cuts s d i y) p).2 ≤ 3900 := by
  have price := encode_price g (punched_spec s N i 4 (tuples (cuts s d i y))) (paint_spec s N p)
    (band_cover L hi d y).1.1
  simp only [color,Cost.bind,outlineMany_cost]
  unfold work at price
  omega


theorem decodeAt_price (hc : c ≤ K) (i z u : ℕ) (a : Four) :
    (decodeAt s i a z c u).2 ≤ 3000 := by
  let t := (outlineMany s i 4 (tuples a)).1
  have price := narrow_price g (span_reads s N c) (rim_cover L hc).1 11 t z
  have := dot_le 2 u (narrow s 11 t z (span s c) 2 (rim s c).1).1
  simp only [decodeAt,Cost.bind,outlineMany_cost,rim_cost]
  unfold work decodeWork at price
  dsimp only [t] at price this
  omega


theorem decodeAt_spec (hi : i ≤ K) (hp : validInk N p)
    (he : e ≤ N) (mem : owns s i e) (absent : ¬ selected (tokens s d i p) (place s d i e)) :
    let r := pattern s d i p
    let k := kind s d i e
    value (decodeAt s i (cuts s d i r.1) r.2 (childAt s d i k.1) k.2) = wash s p e := by
  let y := tokens s d i p
  have even := band_even L hi g hp d
  have ok := encode_spec g (punched_spec s N i 4 (tuples (cuts s d i y))) (paint_spec s N p)
    (band_cover L hi d y).1 (wash_null g _) even
  have sm := child_small L hi d (place s d i e)
  have part := ok.narrow g (span_reads _ _ _) (rim_cover L sm) (wash_null g _) even
    (fun _ _ h => band_child L hi (place_le _ _ _ _) (tokens_bound _ _ _ _) absent h)
  simp only [pattern,kind,decodeAt,value_bind]
  simp only [color,figure,Cost.bind]
  have got := part e he (located L hi mem d)
  dsimp only [y] at got
  exact got


end GMP.Search.Geometry
