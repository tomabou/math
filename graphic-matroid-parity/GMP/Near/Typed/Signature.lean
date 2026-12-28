import GMP.Near.Route.Check

/-!
# Point signatures on the routing graph

Every descriptor uses the same five possible boundary taps. The first
one is the permanently distinguished vertex. Transport across a feed
edge follows from inclusion of the represented regions.
-/

namespace GMP.Near.Typed

open GMP.Cost GMP.Cluster GMP.Near.Fixed GMP.Near.Route GMP.Reduction.ArrayCode
open GMP.Search.Geometry

abbrev Call := Store × Piece × Piece × ℕ
abbrev Query := Store × Piece × ℕ

def send (x : Call) :=
  Cost.bind (margin x.1 x.2.1) fun a =>
  Cost.bind (margin x.1 x.2.2.1) fun b =>
  climb x.1 (punctured x.1 x.2.1) 5 a x.2.2.2 5 b

def readType (x : Query) :=
  Cost.bind (margin x.1 x.2.1) fun a =>
  signature x.1 x.2.2 5 a

def sendValue (x : Call) := (send x).1
def typeValue (x : Query) := (readType x).1

def shapeOf (z : Frame × Code) := piece z.1 z.2

def castType (z : Frame × Code × Code × ℕ) :=
  let a := shapeOf (z.1,z.2.1)
  let b := shapeOf (z.1,z.2.2.1)
  sendValue (z.1.s,a,b,z.2.2.2)

def label (z : Frame × Code × ℕ) :=
  let a := shapeOf (z.1,z.2.1)
  typeValue (z.1.s,a,z.2.2)

section Syntax

variable {F : Type} [Field F] [DecidableEq F]

theorem exprSend : Expr F send := by
  unfold send
  apply letExpr
  · exact .input (.pair (.fst .arg) (.fst (.snd .arg))) exprMargin
  apply letExpr
  · exact .input (.pair (.fst (.fst .arg)) (.fst (.snd (.snd (.fst .arg))))) exprMargin
  have perm : View F (fun z : (Call × Names 5) × Names 5 =>
      (((z.1.1.1,z.1.1.2.1),z.1.2,z.1.1.2.2.2),z.2)) := by certify_cost
  exact .input perm (exprClimb (s := fun z : Store × Piece => z.1)
    (q := fun z => punctured z.1 z.2) (.fst .arg) exprPunctured 5 5)

theorem exprReadType : Expr F readType := by
  unfold readType
  apply letExpr
  · exact .input (.pair (.fst .arg) (.fst (.snd .arg))) exprMargin
  have perm : View F (fun z : Query × Names 5 => ((z.1.1,z.1.2.2),z.2)) := by certify_cost
  exact .input perm (exprSignature 5)

def sendFormula : Formula F sendValue := Formula.lift exprSend
def typeFormula : Formula F typeValue := Formula.lift exprReadType
def shapeFormula : Formula F shapeOf := pieceFormula

def castFormula : Formula F castType := by
  fixed_formula [shapeFormula (F := F),sendFormula (F := F)]

def labelFormula : Formula F label := by
  fixed_formula [shapeFormula (F := F),typeFormula (F := F)]

end Syntax

structure Sound (x : Frame) (R K : ℕ) : Prop extends Route.Ready x R K where
  graph : Incidence x.s x.N

variable {x : Frame} {R K i j : ℕ} {p q : Code}

theorem cast_lt (x : Frame) (p q : Code) (i : ℕ) : castType (x,p,q,i) < 32 :=
  climb_lt x.s (punctured x.s (piece x p)) 5 (margin x.s (piece x p)).1 i
    5 (margin x.s (piece x q)).1

theorem label_lt (x : Frame) (p : Code) (i : ℕ) : label (x,p,i) < 32 :=
  signature_lt x.s i 5 (margin x.s (piece x p)).1

theorem label_cast (h : Sound x R K) (a : Feeds x p q) (hit : zone x p i) :
    castType (x,p,q,label (x,p,i)) = label (x,q,i) := by
  have v := a.source.valid h.toReady hit
  have l := h.tree.reg.tree.toLayout
  have left := a.source.bounds h.toReady
  have right := a.target.bounds h.toReady
  have step := climb_spec (k := 5) (a := 5) (e := i)
    (R := zone x p) (A := zone x q) (q := punctured x.s (piece x p))
    (t := (margin x.s (piece x p)).1) (u := (margin x.s (piece x q)).1)
    h.graph (punctured_spec x.s x.N (piece x p))
    (anchor l left.1 left.2) (anchor l right.1 right.2)
    (fun _ _ yes => (a.grows h.toReady).subset yes) v.2 hit
  simp only [castType,sendValue,send,label,typeValue,readType,shapeOf,Cost.bind_val]
  exact step

attribute [irreducible] castType label

end GMP.Near.Typed
