import GMP.Near.Micro.Arithmetic

/-!
# Inner loops whose budgets depend on the current outer index
-/

namespace GMP.Near.Micro

open GMP.Cost GMP.Near.Fixed GMP.Reduction.ArrayCode GMP.Queries.Digit

variable {X S : Type} {w t : X → ℕ}

theorem Poly.power (h : Poly w t) (d : ℕ) : Poly w (fun x => t x^d) := by
  induction d with
  | zero => simpa using Poly.const w 1
  | succ d ih =>
    simp only [Nat.pow_succ]
    exact ih.mul h

def extended (w : X → ℕ) (z : X × ℕ × S) := w z.1+z.2.1

theorem Poly.extend (p : Poly w t) :
    Poly (extended (S := S) w) (fun z => t z.1) :=
  p.change Prod.fst (fun _ => Nat.le_add_right _ _)

theorem Poly.index (w : X → ℕ) :
    Poly (extended (S := S) w) (fun z => z.2.1) :=
  (param _).mono (fun _ => Nat.le_add_left _ _)

variable {len : X → Run ℕ} {init : X → Run S} {f : X × ℕ × S → Run S}

theorem indexed_time (b : Poly w (fun x => (len x).1))
    (a : Poly (extended w) (fun z => (f z).2)) :
    Poly w (fun x => (loop (len x).1 (body f x) (init x).1).2) := by
  obtain ⟨c,d,eq⟩ := a
  have u := (Poly.const w c).mul ((((Poly.param w).add b).plus 1).power d)
  refine ((Poly.const w 1).add (b.mul (u.plus 2))).mono ?_
  intro x
  refine (loop_bound (n := (len x).1) (init := (init x).1) (body := body f x)
    (fun _ _ => True) trivial ?_).2
  intro i hi s _
  refine ⟨trivial,(eq (x,i,s)).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ _))⟩
  exact Nat.add_le_add_right (Nat.add_le_add_left hi.le _) _

def Code.indexed {n : X → ℕ} {s : X → S} {g : X × ℕ × S → S}
    (count : Code w n) (size : Poly w n) (start : Code w s)
    (step : Code (extended w) g) :
    Code w (fun x => sweep (fun i y => g (x,i,y)) (s x) (n x)) where
  run := execute count.run start.run step.run
  checked := checkedExecute count.checked start.checked step.checked
  value x := by
    simp only [execute,Cost.bind,count.value,start.value]
    exact loop_result _ _ _ _ step.value
  time := by
    have bound : Poly w (fun x => (count.run x).1) := size.mono (fun x => (count.value x).le)
    have iter := indexed_time (init := start.run) (len := count.run) bound step.time
    exact (count.time.add ((start.time.add iter).plus 1)).plus 1

end GMP.Near.Micro
