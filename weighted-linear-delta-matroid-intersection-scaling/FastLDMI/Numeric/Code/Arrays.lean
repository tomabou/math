import FastLDMI.Numeric.Code.Build
import FastLDMI.Numeric.Prune
import FastLDMI.Numeric.Limits

/-!
# Bit sets and scans

Each filter, count, sum and search is obtained from a scalar loop. A
descending scan retaining the most recent hit implements first-match
search. The accumulator for a minimum is an optional natural number.
-/

namespace FastLDMI.Numeric.Machine.Prog

open Finset

variable {A : Type} {t m : ℕ}

def sum (m : ℕ) {f : A × Fin m → ℕ} (p : Prog f) :
    Prog (fun x => ∑ i : Fin m, f (x,i)) := by
  let loop := backward m (low 0 (A:=A)) (plus p.lift right)
  refine loop.cast ?_
  intro x
  rw [← List.toFinset_finRange m,List.sum_toFinset _ (List.nodup_finRange m)]
  suffices h : ∀ is : List (Fin m), is.foldr (fun i z => f (x,i) + z) 0 =
      (is.map fun i => f (x,i)).sum from h _
  intro is
  induction is with
  | nil => rfl
  | cons i is ih => simp [ih]

variable {s : A → Mask m}

def sumOn {f : A × Fin m → ℕ} (u : Prog s) (p : Prog f) :
    Prog (fun x => ∑ i ∈ s x, f (x,i)) := by
  let test := member (lift u (C:=Fin m)) right
  refine (sum m (branch test p (low 0))).cast ?_
  intro x
  rw [← Finset.sum_filter,show univ.filter (fun i => i ∈ s x) = s x by ext; simp]

def pop (m : ℕ) : Prog (fun s : Mask m => s.card) := by
  refine (sumOn (copy (A:=Mask m)) (low 1)).cast ?_
  intro s
  simp

def card (u : Prog s) : Prog (fun x => (s x).card) := u.seq (pop m)

def filter {p : A × Fin m → Prop} [DecidablePred p]
    (u : Prog s) (test : Prog (fun z => decide (p z))) :
    Prog (fun x => (s x).filter (fun i => p (x,i))) := by
  let lifted : Prog (fun z : (A × Mask m) × Fin m => decide (p (z.1.1,z.2))) :=
    (pair left.fst right).seq test
  let body := both (member left.snd right) lifted
  refine (u.bind (mask m body)).cast ?_
  intro x
  ext i
  simp

def erase {i : A → Fin m} (u : Prog s) (e : Prog i) :
    Prog (fun x => (s x).erase (i x)) := by
  refine (filter u (neg (eq .index right e.lift))).cast ?_
  intro x
  ext j
  simp [and_comm]

def seek (u : Prog s) :
    Prog (fun x => Tree.seek (s x) (List.finRange m)) := by
  let test := member (lift u (C:=Fin m)) right
  let body := branch (p:=fun z : (A × Fin m) × Option (Fin m) => z.1.2 ∈ s z.1.1)
    (lift test (C:=Option (Fin m))) (some left.snd) right
  refine (backward m (none (A:=A)) body).cast ?_
  intro x
  suffices h : ∀ is : List (Fin m),
      is.foldr (fun i r => if i ∈ s x then Option.some i else r) Option.none = Tree.seek (s x) is
    from h _
  intro is
  induction is with
  | nil => rfl
  | cons i is ih =>
    rw [List.foldr_cons,ih]
    by_cases h : i ∈ s x <;> simp [Tree.seek,h]

def push {f : A → ℕ} {u : A → Option ℕ} (n : Prog f) (q : Prog u) :
    Prog (fun x => Tree.pushBound (f x) (u x)) := by
  let someCase := some (branch (le n.lift right) n.lift right)
  refine (option q n.some someCase).cast ?_
  intro x
  cases h : u x <;> rfl

variable {B : A → HeapTree t m} {v : A → Fin m} {e : A → Fin m}

def touches (p : Prog B) (w : Prog v) (j : Prog e) :
    Prog (fun x => decide ((B x).touches (v x) (e x))) :=
  either (eq .index (p.src.read j) w) (eq .index (p.dst.read j) w)

def incident (p : Prog B) (w : Prog v) :
    Prog (fun x => (B x).incident (v x)) :=
  filter p.edges (touches p.lift w.lift right)

def degree (p : Prog B) (w : Prog v) :
    Prog (fun x => (B x).degree (v x)) := (incident p w).card

def number {u : A → Mask t} (p : Prog B) (a : Prog u) (w : Prog v) :
    Prog (fun x => (B x).number (u x) (v x)) :=
  (filter a (eq .index (p.pos.lift.read right) w.lift)).card

def limit {c : A → Option ℕ} (p : Prog B) (u : Prog c) (w : Prog v) :
    Prog (fun x => (B x).limit (c x) (List.finRange m) (v x)) := by
  let test := both (member (lift p.edges (C:=Fin m)) right) (touches p.lift w.lift right)
  let body := branch (p:=fun z : (A × Fin m) × Option ℕ =>
      z.1.2 ∈ (B z.1.1).edges ∧ (B z.1.1).touches (v z.1.1) z.1.2)
    (lift test (C:=Option ℕ)) (push (p.len.lift.read right).lift right) right
  refine (backward m u body).cast ?_
  intro x
  simp only [Tree.limit,Tree.mem_incident]

end FastLDMI.Numeric.Machine.Prog
