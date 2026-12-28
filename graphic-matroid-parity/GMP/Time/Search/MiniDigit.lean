import GMP.Time.Search.StackEq
import GMP.Time.Table

/-!
# Scanning an address using scalar arithmetic

A state of at most k by k Boolean entries is an address in a table
with at least 2^(k*k) rows. The address arithmetic below is used only
in preparing all the rows. Each division observes one digit.
-/

namespace GMP.Search.Mini

open GMP.Cost GMP.Queries.Digit

def shift (z : ℕ × ℕ) : Run (ℕ × ℕ) :=
  Cost.bind (Cost.div z.1 2) fun y => ret (y,z.2)

def bit (z : ℕ × ℕ) : Run Bool :=
  Cost.bind (Cost.loop z.2 (fun _ => shift) z) fun r =>
  Cost.bind (Cost.mod r.1 2) fun v => Cost.eq v 1

theorem shift_checked : Checked Bit shift := by certify_cost
theorem bit_checked : Checked Bit bit := by certify_cost [shift_checked]

theorem shift_eq (n m c : ℕ) :
    Cost.loop n (fun _ => shift) (c,m) = ((c/2^n,m),1+4*n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Cost.loop_succ]
    simp only [ih,shift,Cost.bind,Cost.div,ret,Nat.div_div_eq_div_mul,pow_succ,
      Prod.mk.injEq,true_and]
    omega

theorem bit_eq (c i : ℕ) : bit (c,i) = (c.testBit i,5+4*i) := by
  simp only [bit,Cost.bind,shift_eq,Cost.mod,Cost.eq,Nat.testBit_eq_decide_div_mod_eq,
    Prod.mk.injEq,true_and]
  omega

abbrev Lane := ℕ × ℕ × ℕ

def tick (z : Lane × ℕ × Bool) : Run Lane :=
  Cost.bind (Cost.mul z.1.1 2) fun p =>
  branch (ret z.2.2)
    (fun _ =>
      Cost.bind (Cost.add z.1.1 z.1.2.1) fun n =>
      Cost.bind (Cost.add z.2.1 1) fun w => ret (p,n,w))
    (fun _ => ret (p,z.1.2))

theorem tick_expr : Expr Bit tick := by certify_cost

theorem tick_on (t c w i : ℕ) : tick ((t,c,w),i,true) = ((t*2,t+c,i+1),7) := rfl

theorem tick_off (t c w i : ℕ) : tick ((t,c,w),i,false) = ((t*2,c,w),3) := rfl

theorem keep_lower {i c j : ℕ} (lt : c < 2^i) (low : j < i) :
    (2^i+c).testBit j = c.testBit j := by
  have eq : (2^i+c)%2^i = c := by
    rw [Nat.add_mod_left,Nat.mod_eq_of_lt lt]
  have h := Nat.testBit_mod_two_pow (2^i+c) i j
  simpa [eq,low] using h.symm

end GMP.Search.Mini

