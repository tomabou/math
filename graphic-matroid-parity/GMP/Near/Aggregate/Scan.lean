import GMP.Near.Bins

/-!
# Short-circuit evaluation of the reply array

One record consists of a graph vertex and the bit prescribed by
the static partition. The callback may update its cursors. Search
terminates immediately after the first nonzero witness.
-/

namespace GMP.Near.Aggregate

open GMP.Cost GMP.Reduction.ArrayCode GMP.Queries.Digit

abbrev Entry := ℕ × Bool
abbrev Context (Q : Type) := (ℕ × Reply) × Q

structure Handler (Q V : Type) where
  call : (Q × Entry) × V → Run (V × ℕ)
  checked : Checked Bit (fun z => keep z.1.1 (call z))

variable {Q V : Type}

def step (h : Handler Q V) (i : ℕ) (e : Context Q) (w : V × ℕ) :=
  Cost.bind (Cost.read e.1.2 i (0,false)) fun r =>
  Cost.bind (h.call ((e.2,r),w.1)) fun v =>
  Cost.bind (Cost.lt 0 v.2) fun done => ret (v,done)

def run (h : Handler Q V) (z : (Reply × Q) × V) :=
  Cost.bind (Cost.size z.1.1) fun n =>
  Cost.repeatUntil n (fun i => step h i ((n,z.1.1),z.1.2)) (z.2,0)

theorem checkedStep (h : Handler Q V) :
    Checked Bit (fun z : ℕ × Context Q × V × ℕ =>
      Greedy.carried z.2.1 (step h z.1 z.2.1 z.2.2)) := by
  have scalar : Scalar Bit Entry := .pair .index .bit
  have read : Expr Bit (fun z : ℕ × Context Q × V × ℕ =>
      Cost.read z.2.1.1.2 z.1 (0,false)) :=
    .read scalar (.snd (.fst (.fst (.snd .arg)))) (.fst .arg) (.lit scalar _)
  have mv : Move Bit (fun z : (ℕ × Context Q × V × ℕ) × Entry =>
      (z.1.2.1.1,(z.1.2.1.2,z.2),z.1.2.2.1)) := by certify_cost
  have out : Move Bit (fun v : ((ℕ × Reply) × Q × V × ℕ) × Bool =>
      (((v.1.1,v.1.2.1),v.1.2.2),v.2)) := by certify_cost
  have test : Expr Bit (fun v : (ℕ × Reply) × Q × V × ℕ => Cost.lt 0 v.2.2.2) :=
    .idx .lt (.lit .index 0) (.snd (.snd (.snd .arg)))
  exact .bind read (.pipe (.input mv (.frame h.checked)) (.bind test (.value out)))

theorem checkedRun (h : Handler Q V) :
    Checked Bit (fun z => keep z.1 (run h z)) := by
  have start : Move Bit (fun v : ((Reply × Q) × V) × ℕ =>
      (((v.2,v.1.1.1),v.1.1.2),v.1.2,(0 : ℕ))) := by certify_cost
  have stop : Move Bit (fun v : Context Q × V × ℕ =>
      ((v.1.1.2,v.1.2),v.2)) := by certify_cost
  have scan := Greedy.checkedUntil (body := step h)
    (bound := fun v : Context Q => v.1.1) (.fst (.fst .arg)) (checkedStep h)
  exact .bind (.size (.fst (.fst .arg))) (.output (.input start scan) stop)

end GMP.Near.Aggregate
