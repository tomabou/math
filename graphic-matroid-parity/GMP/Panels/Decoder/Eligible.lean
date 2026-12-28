import GMP.Panels.Decoder.ArrValues

namespace GMP.Panels.Decoder

open GMP.Graphic GMP.Small Finset
open scoped Classical

variable {p : ℕ} {x y z : Fin p} {v w : Fin (p+1)}
  {b c r : Bit} {u t f g : Fin p → Bit} {a d : Fin (p+1) → Bit}

open GMP.Cost GMP.Structures.Generation GMP.Reduction.ArrayCode

variable {E A : Type} {L M N : Registers} {I : Edges} {T : Graph (p+1) p}
  {P : Fragment p} {F : Forest P.D} {s : Store} {b₀ : Array Bool}


abbrev Locator := ℕ × Array Bool × Array Bool × Array ℕ

def eligibleAt (q : Locator × ℕ) : Run Bool :=
  branch (Cost.read q.1.2.1 q.2 false)
    (fun _ =>
      Cost.bind (add q.2 1) fun x =>
      Cost.bind (Cost.read q.1.2.2.2 x 0) fun v =>
      Cost.bind (Cost.read q.1.2.2.2 0 0) fun w =>
      Cost.bind (Cost.eq v x) fun h =>
      Cost.bind (Cost.eq v w) fun same =>
      Cost.bind (neg same) fun other => Cost.conj h other)
    (fun _ => Cost.bind (Cost.read q.1.2.2.1 q.2 false) neg)

def collectAt (i : ℕ) (q : Locator × ℕ × ℕ) : Run (Locator × ℕ × ℕ) :=
  branch (eligibleAt (q.1,i))
    (fun _ => branch (Cost.lt q.2.1 q.1.1)
      (fun _ => branch (Cost.lt q.2.2 q.1.1)
        (fun _ => ret q) (fun _ => ret (q.1,q.2.1,i)))
      (fun _ => ret (q.1,i,q.2.2)))
    (fun _ => ret q)

def locate (q : Locator) := loop q.1 collectAt (q,q.1,q.1)

theorem eligible_expr : Expr Bit eligibleAt := by certify_cost

theorem locate_checked : Checked Bit locate := by
  have mv : Move Bit (fun q : Locator => (q,q.1,q.1)) := by certify_cost
  have body : Checked Bit (fun q : Locator × ℕ × ℕ => loop q.1.1 collectAt q) := by
    certify_cost [eligible_expr]
  have ok := Checked.input mv body
  exact ok

theorem eligible_spec (tree : Encodes b₀ P.tree) (R : Rep F s) (x : Fin p) :
    let z := eligibleAt ((p,b₀,s.1),x.val)
    (z.1 = true ↔ P.eligible F x) ∧ z.2 ≤ 15 := by
  have col : s.1.2[x.val+1]? = some (F.c x.succ).val := R.colors x.succ
  have root : s.1.2[0]? = some (F.c 0).val := R.colors 0
  cases h : P.tree x
  · simp [eligibleAt,branch,Cost.read,tree.2 x,h,Cost.bind,R.mask x,neg,Fragment.eligible]
  simp only [eligibleAt,branch,Cost.read,tree.2 x,h,Cost.bind,add,col,root,
    Option.getD_some,Cost.eq,neg,Cost.conj,Fragment.eligible,ite_true]
  simp [Fin.ext_iff]

end GMP.Panels.Decoder

