import GMP.Time.Search.FourPass

/-!
# Encoding new occurrences

At most one grouped walk is needed per rank. There are no whole-set
operations on either the boundary list or the input marks.
-/

namespace GMP.Search.Geometry

open GMP.Cost GMP.Shell GMP.Cluster GMP.Queries.Digit GMP.Structures.Generation

abbrev Tint := Ink × Site

def toSlot (x : Site × ℕ) : Run (Site × ℕ × ℕ) :=
  Cost.branch (span x.1.1 x.1.2.2 x.2)
    (fun _ =>
      Cost.bind (Cost.frame Stride.walk (x.1.2,((x.1.1,x.2),x.1.2.1),x.1.2.2,0)) fun z =>
      Cost.bind (Cost.add z.2.2.2 1) fun j =>
      ret ((z.2.1,z.1),j,z.2.2.1))
    (fun _ => ret (x.1,0,0))

def figureView (z : (Store × ℕ) × ℕ) := figure z.1.1 z.1.2 z.2
def colorView (z : ((Store × ℕ) × Four) × Ink) := color z.1.1.1 z.1.1.2 z.1.2 z.2

theorem figureView_expr : Expr Bit figureView := exprFigure
theorem colorView_expr : Expr Bit colorView := exprColor

def readKind (x : Site × ℕ) : Run (Site × TypeId) :=
  Cost.bind (Cost.frame toSlot (x.2,x.1,x.2)) fun z =>
  Cost.bind (figureView ((z.2.1.1,z.1),z.2.2.2)) fun a => ret (z.2.1,z.2.2.1,a)

def readToken (x : Tint × ℕ) : Run (Tint × ℕ) :=
  Cost.bind (paint x.1.2.1 x.1.1 x.2) fun b =>
  Cost.bind (Cost.frame toSlot ((x.1.1,b),x.1.2,x.2)) fun z =>
  Cost.bind (prepend z.1.2 z.2.2.1) fun a => ret ((z.1.1,z.2.1),a)

def readTokens := fourPass readToken

def readPattern (x : Tint) : Run (Site × Pattern) :=
  Cost.bind (marksRead (x.2.1,x.1)) fun t =>
  Cost.bind (readTokens (x,t)) fun z =>
  Cost.bind (Cost.frame openSlots ((z.1.1,z.2),z.1.2,z.2)) fun u =>
  Cost.bind (colorView (((u.2.1.1,u.2.1.2.2),u.2.2),u.1.1)) fun w =>
  ret (u.2.1,u.1.2,w)

theorem toSlot_checked : Checked Bit toSlot := by
  unfold toSlot
  certify_cost [Stride.walk_checked,exprSpan (F := Bit)]

theorem readKind_checked : Checked Bit readKind := by certify_cost [toSlot_checked,figureView_expr]

theorem exprPaint' : Expr Bit (fun z : (Store × Ink) × ℕ => paint z.1.1 z.1.2 z.2) := exprPaint

theorem readToken_checked : Checked Bit readToken := by
  unfold readToken
  certify_cost [toSlot_checked,exprPaint',exprPrepend (F := Bit)]

theorem readTokens_checked : Checked Bit readTokens := fourPass_checked readToken_checked

theorem readPattern_checked : Checked Bit readPattern := by
  unfold readPattern
  certify_cost [marksRead_checked,readTokens_checked,openSlots_checked,colorView_expr]

variable {s : Store} {N K H d i e : ℕ} {p : Ink}

theorem toSlot_spec (s : Store) (d i : ℕ) (he : 0 < e) :
    let z := toSlot ((s,d,i),e)
    let j := place s d i e
    z.1 = ((s,d,i),j,childAt s d i j) ∧ z.2 ≤ 13+28*d := by
  obtain ⟨_,bill⟩ := Stride.walk_spec s e d i 0
  have spanBill := (span_spec s i e).2
  by_cases h : (span s i e).1 = true
  · simp only [toSlot,place,Cost.bind,Cost.frame,branch,Cost.add,ret,h,ite_true,
      Stride.encode s d i he,childAt,Nat.add_one_ne_zero,ite_false,Nat.add_sub_cancel,
      Stride.landing]
    exact ⟨trivial,by omega⟩
  have b := Bool.eq_false_iff.mpr h
  simp only [toSlot,place,branch,ret,b,Bool.false_eq_true,ite_false,childAt,ite_true]
  exact ⟨trivial,by omega⟩

theorem readKind_spec (s : Store) (d i : ℕ) (he : 0 < e) :
    let z := readKind ((s,d,i),e)
    z.1 = ((s,d,i),kind s d i e) ∧ z.2 ≤ 66+28*d := by
  obtain ⟨slot,bill⟩ := toSlot_spec s d i he
  have := figure_price s e (childAt s d i (place s d i e))
  simp only [readKind,figureView,Cost.bind,Cost.frame,ret,slot,kind]
  exact ⟨trivial,by omega⟩

theorem readToken_spec (s : Store) (d i : ℕ) (p : Ink) (he : Valid N e) :
    let z := readToken ((p,s,d,i),e)
    z.1 = ((p,s,d,i),token s d i p e) ∧ z.2 ≤ 56+28*d := by
  obtain ⟨slot,bill⟩ := toSlot_spec s d i he.1
  have := (paint_spec s N p e he.2).2
  have := (prepend_spec (paint s p e).1 (place s d i e)).2.2.2
  simp only [readToken,Cost.bind,Cost.frame,ret,slot,token]
  exact ⟨trivial,by omega⟩

theorem readTokens_spec (g : Incidence s N) (hp : validInk N p) (d i : ℕ) :
    let z := readTokens ((p,s,d,i),marks s p)
    z.1 = ((p,s,d,i),tokens s d i p) ∧ z.2 ≤ 228+112*d := by
  obtain ⟨first,bill⟩ := fourPass_spec (f := readToken) (e := (p,s,d,i)) (y := marks s p)
    (g := token s d i p) (C := 56+28*d)
    (fun _ mem => readToken_spec s d i p (mark_valid g hp mem))
  exact ⟨first,bill.trans (by omega)⟩

theorem readPattern_spec (L : Layout s N K H) (g : Incidence s N) (hp : validInk N p)
    (hi : i ≤ K) (d : ℕ) :
    let z := readPattern (p,s,d,i)
    z.1 = ((s,d,i),pattern s d i p) ∧ z.2 ≤ 4184+224*d := by
  obtain ⟨first,bill⟩ := readTokens_spec g hp d i
  obtain ⟨second,more⟩ := openSlots_spec s i d (tokens s d i p)
  have := color_price L g hi d (tokens s d i p) p
  simp only [readPattern,colorView,Cost.bind,Cost.frame,ret,marksRead_eq,first,second,pattern]
  exact ⟨trivial,by omega⟩

end GMP.Search.Geometry

