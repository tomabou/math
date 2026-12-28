import GMP.Execution.Procedure

/-!
# Constant expansion of the complete procedure tree

The tree counts below include structural routing even when it has
an empty event trace. Those visits, all intermediate expression nodes,
and loop control are uniformly bounded by a constant per event plus
a constant. Thus a fixed amount of extra work per syntax occurrence
is harmless even for a loop whose body consists of a structural move.
-/

namespace GMP.Execution.Expansion

open GMP.Cost

variable {F X Y Z W : Type} [Field F] [DecidableEq F]

def rounds (run : ℕ × X → Log X) (count : ℕ × X → ℕ) : ℕ → ℕ → X → ℕ
  | 0, _, _ => 1
  | n+1, i, x =>
    count (i,x)+1+rounds run count n (i+1) (run (i,x)).1

def early (run : ℕ × X → Log (X × Bool)) (count : ℕ × X → ℕ) : ℕ → ℕ → X → ℕ
  | 0, _, _ => 1
  | n+1, i, x =>
    let a := run (i,x)
    if a.1.2 then count (i,x)+1
    else count (i,x)+1+early run count n (i+1) a.1.1

theorem paid_rounds {run : ℕ × X → Log X} {count : ℕ × X → ℕ} {A : ℕ}
    (h : ∀ z, count z ≤ A*((run z).2.length+1)) (n i : ℕ) (x : X) :
    rounds run count n i x ≤ (A+1)*(repeatFrom run n i x).2.length := by
  induction n generalizing i x with
  | zero => simp [rounds,repeatFrom]
  | succ n ih =>
    have first := h (i,x)
    have next := ih (i+1) (run (i,x)).1
    simp only [rounds,repeatFrom,List.length_cons,List.length_append,Nat.mul_add,
      Nat.add_mul,Nat.mul_one,Nat.one_mul] at first next ⊢
    omega

theorem paid_early {run : ℕ × X → Log (X × Bool)} {count : ℕ × X → ℕ} {A : ℕ}
    (h : ∀ z, count z ≤ A*((run z).2.length+1)) (n i : ℕ) (x : X) :
    early run count n i x ≤ (A+1)*(stopFrom run n i x).2.length := by
  induction n generalizing i x with
  | zero => simp [early,stopFrom]
  | succ n ih =>
    have first := h (i,x)
    have next := ih (i+1) (run (i,x)).1.1
    cases eq : (run (i,x)).1.2 <;>
      simp only [early,stopFrom,eq,ite_true,Bool.false_eq_true,ite_false,
        List.length_cons,List.length_nil,List.length_append,Nat.mul_add,Nat.add_mul,
        Nat.mul_one,Nat.one_mul] at first next ⊢ <;> omega

/-- A term has no loop. Its size includes both sides of every branch. -/
def words {X Y : Type} : Term F X Y → ℕ
  | .branch a b c => words a + words b + words c + 1
  | .bind a b => words a + words b + 1
  | .input _ b => words b + 1
  | _ => 1

/-- Charge one for each control node, the size of each invoked term,
and a visit for every loop guard. The costs of primitive operations
such as writing all the cells of an allocated table are already
included in the event trace. -/
def visits {X Y : Type} : Procedure F X Y → X → ℕ
  | .value _, _ => 1
  | .observe t, _ => words t+1
  | @Procedure.input _ _ _ _ p _ q, x => visits q (p x)+1
  | .output q _, x => visits q x+1
  | .frame q, x => visits q x.2+1
  | .branch b p q, x => words b+1+(if (b.eval x).1 then visits p x else visits q x)
  | .bind t p, x => words t+1+visits p (x,(t.eval x).1)
  | @Procedure.invoke _ _ _ _ _ a _ _ p q, x =>
    visits p (a x)+visits q (x,(p.eval (a x)).1)+1
  | .pipe p q, x => visits p x+visits q (p.eval x).1+1
  | @Procedure.loop _ _ n _ body, x => rounds body.eval (visits body) (n x) 0 x+1
  | @Procedure.untilFlag _ _ n _ body, x => early body.eval (visits body) (n x) 0 x+1
  | _, _ => 1

def nodes {X Y : Type} : Procedure F X Y → ℕ
  | .observe t => words t+1
  | .input _ q => nodes q+1
  | .output q _ => nodes q+1
  | .frame q => nodes q+1
  | .branch t p q => words t+nodes p+nodes q+1
  | .bind t q => words t+nodes q+1
  | .invoke _ _ p q => nodes p+nodes q+1
  | .pipe p q => nodes p+nodes q+1
  | .loop _ p => nodes p+1
  | .untilFlag _ p => nodes p+1
  | _ => 1

theorem linear (p : Procedure F X Y) (x : X) :
    visits p x ≤ nodes p*((p.eval x).2.length+1) := by
  induction p with
  | value | alloc | extend | update | store | reserve | sparseWrite | fresh | append | exchange =>
    simp [visits,nodes]
  | observe t =>
    exact Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  | @input X Y Z a _ q h =>
    have w := h (a x)
    simp only [visits,nodes,Procedure.eval,Nat.add_mul,Nat.one_mul]
    omega
  | output q _ h =>
    have w := h x
    simp only [visits,nodes,Procedure.eval,post,Nat.add_mul,Nat.one_mul]
    omega
  | frame q h =>
    have w := h x.2
    simp only [visits,nodes,Procedure.eval,carry,Nat.add_mul,Nat.one_mul]
    omega
  | branch t p q a b =>
    have l := a x
    have r := b x
    cases e : (t.eval x).1 <;>
      simp only [visits,nodes,Procedure.eval,choose,e,Bool.false_eq_true,ite_true,ite_false,
        List.length_cons,List.length_append,Nat.mul_add,Nat.add_mul,Nat.one_mul,Nat.mul_one]
        at l r ⊢ <;> omega
  | bind t p a =>
    have w := a (x,(t.eval x).1)
    simp only [visits,nodes,Procedure.eval,join,List.length_append,List.length_cons,
      Nat.add_mul,Nat.mul_add,Nat.mul_one,Nat.one_mul] at w ⊢
    omega
  | @invoke X W Y Z f _ _ p q a b =>
    have l := a (f x)
    have r := b (x,(p.eval (f x)).1)
    simp only [visits,nodes,Procedure.eval,join,List.length_append,List.length_cons,
      Nat.add_mul,Nat.mul_add,Nat.mul_one,Nat.one_mul] at l r ⊢
    omega
  | pipe p q a b =>
    have l := a x
    have r := b (p.eval x).1
    simp only [visits,nodes,Procedure.eval,join,List.length_append,List.length_cons,
      Nat.add_mul,Nat.mul_add,Nat.mul_one,Nat.one_mul] at l r ⊢
    omega
  | @loop X n _ body h =>
    have u := paid_rounds h (n x) 0 x
    simp only [visits,nodes,Procedure.eval,Nat.mul_add,Nat.mul_one]
    omega
  | @untilFlag X n _ body h =>
    have u := paid_early h (n x) 0 x
    simp only [visits,nodes,Procedure.eval,Nat.mul_add,Nat.mul_one]
    omega

theorem robust (p : Procedure F X Y) (K : ℕ) :
    ∃ B : ℕ, ∀ x, K*(visits p x+(p.eval x).2.length) ≤ B*((p.eval x).2.length+1) := by
  refine ⟨K*(nodes p+1),?_⟩
  intro x
  rw [Nat.mul_assoc,Nat.add_mul  _ 1,Nat.one_mul]
  exact Nat.mul_le_mul_left _ (Nat.add_le_add (linear p x) (Nat.le_succ _))

end GMP.Execution.Expansion
