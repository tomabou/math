import GMP.Near.Codec.Marks

/-!
# Encoding an ordinary piece in either orientation

A point supplies a five-bit signature. A path supplies a five-bit
selector, or its direct bit at a retained leaf. The first-coordinate
list is indexed by the row's code. In the second coordinate the same
two codes sit at opposite ends of a routing path.
-/

namespace GMP.Near.Codec

open GMP.Cluster GMP.Cost GMP.Near.Fixed GMP.Near.Visit GMP.Near.Route
open GMP.Near.Typed GMP.Search.Geometry GMP.Shell GMP.Reduction.ArrayCode

abbrev Args (k : ℕ) := Store × Piece × Pairs k

def encodeMask (k : ℕ) (z : Args k) :=
  Cost.bind (margin z.1 z.2.1) fun taps =>
  GMP.Search.Geometry.encode z.1 (punctured z.1 z.2.1) (mask z.1 k z.2.2) 5 taps

def encoded (k : ℕ) (z : Args k) := (encodeMask k z).1

def selector (k : ℕ) (z : Frame × Code × Pairs k) :=
  let x := z.1
  let p := z.2.1
  if heavy x p then
    let i := (node x.s (x.id p.1)).first
    (direct k ((x.s,z.2.2),i)).toNat
  else
    let piece := shapeOf (x,p)
    encoded k (x.s,piece,z.2.2)

def dotValue (p : ℕ × ℕ) := (dot 5 p.1 p.2).1

def combine (x : Frame) (p : Code) (a z : ℕ) :=
  if heavy x p then decide (z = 1) else dotValue (a,z)

section Syntax

variable {F : Type} [Field F] [DecidableEq F]

theorem exprEncodeMask (k : ℕ) : Expr F (encodeMask k) := by
  unfold encodeMask
  apply letExpr
  · exact .input (.pair (.fst .arg) (.fst (.snd .arg))) exprMargin
  have first : View F (fun z : Args k => (z.1,z.2.1)) :=
    .pair (.fst .arg) (.fst (.snd .arg))
  have second : View F (fun z : Args k => (z.1,z.2.2)) :=
    .pair (.fst .arg) (.snd (.snd .arg))
  have a := (exprPunctured (F := F)).focus first
  have c := (exprMask (F := F) k).focus second
  exact exprEncode (E := Args k) (s := fun z => z.1)
    (q := fun z => punctured z.1 z.2.1) (w := fun z => mask z.1 k z.2.2)
    (.fst .arg) a
    c 5

def encodedFormula (k : ℕ) : Formula F (encoded k) := Formula.lift (exprEncodeMask k)

def selectorFormula (k : ℕ) : Formula F (selector k) := by
  fixed_formula [shapeFormula (F := F),directFormula (F := F) k,encodedFormula (F := F) k]

def dotFormula : Formula F dotValue := Formula.lift (exprDot 5)

def combined (z : Frame × Code × ℕ × ℕ) := combine z.1 z.2.1 z.2.2.1 z.2.2.2

def combinedFormula : Formula F combined := by fixed_formula [dotFormula (F := F)]

end Syntax

variable {x : Frame} {R K k i : ℕ} {p : Code} {m : Marks} {y : Payload k}

theorem selector_lt (x : Frame) (p : Code) (k : ℕ) (a : Pairs k) :
    selector k (x,p,a) < 32 := by
  simp only [selector]
  split
  · exact (Bool.toNat_le _).trans_lt (by decide)
  simp only [encoded,encodeMask,Cost.bind_val,shapeOf]
  exact encode_lt x.s (punctured x.s (piece x p)) (mask x.s k a) 5 (margin x.s (piece x p)).1

theorem encoded_eq (h : Sound x R K) (g : Good x p)
    (clean : Unmarked x.s x.N (zone x p) (evaluate x.s y.2)) (yes : zone x p i) :
    flag (dotValue (label (x,p,i),encoded k (x.s,piece x p,y.2)) = true) =
      evaluate x.s y.2 i := by
  obtain ⟨lo,hi⟩ := g.bounds h.toReady
  have anchor := GMP.Search.Geometry.anchor h.tree.reg.tree.toLayout lo hi
  have atPoint := encode_spec h.graph (punctured_spec x.s x.N (piece x p)) (reads x.s k y.2 x.N)
    anchor.1 (h.graph.padding k y.2) (clean.internal h.graph) i (g.valid h.toReady yes).2 yes
  simp only [Typed.label,typeValue,readType,encoded,encodeMask,Cost.bind_val,shapeOf,dotValue]
  exact atPoint

theorem combine_eq (h : Sound x R K) (g : Good x p)
    (trace : Records x m false y) (valid : ValidPayload x.N y)
    (ok : Allowed x m (arity k) p) (stable : ¬Fragile x m (arity k) p)
    (yes : zone x p i) :
    flag (combine x p (label (x,p,i)) (selector k (x,p,y.2)) = true) =
      evaluate x.s y.2 i := by
  by_cases heavyCell : heavy x p = true
  · have eq := ((heavy_iff x p).mp heavyCell).leaf h.toReady g yes
    simp only [combine,selector,heavyCell,ite_true,eq,decide_eq_true_eq,Bool.toNat_eq_one]
    exact direct_eq x.s k y.2 i
  rw [combine,ite_eq_right heavyCell,selector,ite_eq_right heavyCell]
  exact encoded_eq (y := y) h g (trace.clear valid h.graph
    (ok.ordinary stable (mt (heavy_iff ..).mpr heavyCell))) yes

attribute [irreducible] selector

end GMP.Near.Codec
