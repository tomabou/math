import GMP.Time.Pop

/-!
# Scalar context and subroutine calls

A scalar view of the input can accompany a procedure call. The original
mutable state is consumed exactly once. The second rule runs bounded
iteration with an externally supplied limit.
-/

namespace GMP.Cost

variable {F X Y Z : Type} [Field F] [DecidableEq F]

def keep (tag : X → Z) (p : X → Run Y) (x : X) : Run (Z × Y) :=
  let y := p x
  ((tag x,y.1),y.2)

theorem Checked.keep {tag : X → Z} {p : X → Run Y}
    (h : Checked F p) (s : Scalar F Z) (v : View F tag) :
    Checked F (Cost.keep tag p) := by
  have move : Move F (fun x => (tag x,x)) := .comp (.save s v) .swap
  exact Checked.input (q := Cost.frame (W := Z) p) move (.frame h)

def finiteUntil (body : ℕ × X → Run (X × Bool)) (p : ℕ × X) : Run X :=
  repeatUntil p.1 (fun i x => body (i,x)) p.2

/-- The limit is passed through a loop because the primitive rule for
repeatUntil carries the entire tuple. The extra scalar is dead after
the first test, so it can be removed without changing the control cost. -/
private def carry (body : ℕ × X → Run (X × Bool)) (p : ℕ × ℕ × X) :
    Run ((ℕ × X) × Bool) :=
  let z := body (p.1,p.2.2)
  (((p.2.1,z.1.1),z.1.2),z.2)

private theorem carry_checked {body : ℕ × X → Run (X × Bool)}
    (h : Checked F body) : Checked F (carry body) := by
  have m : Move F (fun p : ℕ × ℕ × X => (p.1,p.2.2)) := .split .arg .snd
  have c := (Checked.input m h).keep .index (View.fst (View.snd View.arg))
  exact .output c .unassoc

private theorem carry_eq (body : ℕ × X → Run (X × Bool)) (b i n : ℕ) (x : X) :
    untilFrom (fun j s => carry body (j,s)) n i (b,x) =
      let z := untilFrom (fun j s => body (j,s)) n i x
      ((b,z.1),z.2) := by
  induction n generalizing i x with
  | zero => rfl
  | succ n ih =>
    rw [untilFrom,untilFrom]
    simp only [carry]
    by_cases hit : (body (i,x)).1.2 = true
    · simp only [hit,ite_true]
    simp only [hit,Bool.false_eq_true,ite_false]
    have t := ih (i+1) (body (i,x)).1.1
    simp only [carry] at t
    rw [t]

theorem Checked.finiteUntil {body : ℕ × X → Run (X × Bool)}
    (h : Checked F body) : Checked F (Cost.finiteUntil body) := by
  have full := Checked.repeatUntil (n := fun z : ℕ × X => z.1) (.fst .arg) (carry_checked h)
  have out := Checked.output full .snd
  have e : Cost.finiteUntil body =
      (fun x : ℕ × X =>
        let y := Cost.repeatUntil x.1 (fun i s => carry body (i,s)) x
        (y.1.2,y.2)) := by
    funext ⟨b,x⟩
    simp only [Cost.finiteUntil,Cost.repeatUntil,carry_eq]
  rw [e]
  exact out

end GMP.Cost
