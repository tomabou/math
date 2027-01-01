import Std

/-! Integer proof of the adaptive length bound in s16.  The input is
an abstract run.  The Pfaffian subdivision theorem and the algorithm
constructing the stages are not part of this file. -/

namespace LDMI.Adaptive

set_option maxHeartbeats 1000000

/-- A batch consumes the interval (i,j] and spends at most (j-i)R/j.
The final right endpoint is n. -/
inductive Bill (R : Nat) : Nat → Nat → Prop
  | empty (i) : Bill R i 0
  | step {i j x y} (prior : Bill R i x) (pos : i < j)
      (charge : j*y + i*R ≤ j*R) : Bill R j (x+y)

private theorem local_cost {R n s : Nat} (H : Bill R n s) (L : Nat)
    (cap : n < 2^L) :
    2^L*s ≤ 2^L * (2*L*R) + 2*n*R := by
  induction L generalizing n s with
  | zero =>
    cases H with
    | empty => simp
    | step => simp at cap; omega
  | succ t ih =>
    have M : 0 < (2:Nat)^t := Nat.pow_pos (by decide)
    induction H with
    | empty => simp
    | @step i j x y P lt charge rec =>
      by_cases small : j < 2^t
      · have hh := ih (.step P lt charge) small
        have jj := Nat.mul_le_mul_right R (Nat.le_of_lt small)
        rw [Nat.pow_succ]
        grind
      · have prior := rec (Nat.lt_trans lt cap)
        have hh := Nat.mul_le_mul_right y (Nat.le_of_not_gt small)
        rw [Nat.pow_succ] at prior ⊢
        grind

theorem harmonic {R n s : Nat} (H : Bill R n s) (L : Nat)
    (cap : n < 2^L) : s ≤ 2*(L+1)*R := by
  have h := local_cost H L cap
  have h₁ := Nat.mul_le_mul_right R (Nat.le_of_lt cap)
  have B : 0 < (2:Nat)^L := Nat.pow_pos (by decide)
  apply Nat.le_of_mul_le_mul_left _ B
  grind only


structure Phase where
  price : Nat
  hits : Nat
  joins : Nat
  drops : Nat
  units : Nat
  units_ok : units*units ≤ 4*hits

def Phase.cost (r : Phase) := r.price*r.hits

def sum (f : Phase → Nat) (xs : List Phase) : Nat := (xs.map f).sum

@[simp] theorem sum_nil (f : Phase → Nat) : sum f [] = 0 := rfl
@[simp] theorem sum_cons (f : Phase → Nat) (r : Phase) (xs : List Phase) :
    sum f (r::xs) = f r + sum f xs := by simp [sum]

/-- After zero-length terminal elimination.  u more successes remain,
k pairs deviate from the preferred set.  Prices lie in (lo,hi]. -/
inductive Run (A b : Nat) : Nat → Nat → Nat → Nat → List Phase → Prop
  | done (k lo) : Run A b 0 k lo lo []
  | next {r : Phase} {u k j lo hi : Nat} {xs}
      (nonempty : 0 < r.hits)
      (strict : lo < r.price)
      (compare : r.price*(u+r.hits) ≤ A*b+k)
      (count : r.cost = A*r.joins + r.drops)
      (update : k+r.joins = j+r.drops)
      (tail : Run A b u j r.price hi xs) :
      Run A b (u+r.hits) k lo hi (r::xs)

variable {A b u k lo hi : Nat} {xs : List Phase}

theorem Run.totals (h : Run A b u k lo hi xs) :
    sum Phase.cost xs = A*sum Phase.joins xs + sum Phase.drops xs ∧
    sum Phase.drops xs ≤ k + sum Phase.joins xs ∧ sum Phase.hits xs = u := by
  induction h with
  | done => simp
  | next => simp only [sum_cons]; grind only

private theorem charges (h : Run A b u k lo hi xs) {R : Nat}
    (bound : A*b+k+sum Phase.joins xs ≤ R) :
    Bill R u (sum Phase.cost xs) := by
  induction h with
  | done => exact .empty _
  | @next r u k j lo hi xs pos _ cmp _ upd _ ih =>
    simp only [sum_cons] at bound ⊢
    rw [Nat.add_comm r.cost]
    apply Bill.step (ih (by omega)) (Nat.lt_add_of_pos_right pos)
    have scale := Nat.mul_le_mul_right r.hits
        (Nat.le_trans cmp (show A*b+k ≤ R by omega))
    unfold Phase.cost
    grind only

/-- AL6. Choose the default charge A at least four times the number
of dyadic levels (including an end interval). -/
theorem Run.budget (h : Run A b u k lo hi xs) (L : Nat)
    (width : u < 2^L) (price : 4*(L+1) ≤ A) :
    sum Phase.joins xs ≤ A*b+k ∧
    sum Phase.cost xs ≤ A*(A*b+k) ∧
    sum Phase.joins xs + sum Phase.drops xs ≤ 2*(A*b+k)+k := by
  have small := harmonic (charges h (Nat.le_refl _)) L width
  have first := Nat.mul_le_mul_right (A*b+k+sum Phase.joins xs) price
  have smaller : 2*sum Phase.cost xs ≤ A*(A*b+k+sum Phase.joins xs) := by grind only
  obtain ⟨sumC,drops,_⟩ := h.totals
  have diff : A*sum Phase.joins xs ≤ A*(A*b+k) := by grind only
  have m := Nat.le_of_mul_le_mul_left diff (show 0 < A by omega)
  refine ⟨m, ?_, by omega⟩
  rw [Nat.mul_add A (A*b+k)] at smaller
  omega


def extra (M : Nat) (r : Phase) := M*r.units - r.cost

private theorem extra_bound (r : Phase) (M : Nat) :
    r.price * extra M r ≤ 4*(M*M) := by
  by_cases small : r.price*r.units ≤ 4*M
  · have x := Nat.mul_le_mul_left r.price
      (show extra M r ≤ M*r.units from Nat.sub_le _ _)
    have y := Nat.mul_le_mul_left M small
    grind only
  · have x := Nat.mul_le_mul_left r.price r.units_ok
    have y := Nat.mul_le_mul_right r.units (show 4*M ≤ r.price*r.units by omega)
    have zero : M*r.units ≤ r.cost := by unfold Phase.cost; grind only
    simp [extra,Nat.sub_eq_zero_of_le zero]

private theorem increasing (h : Run A b u k lo hi xs) (M : Nat)
    {x : Nat} (start : Bill (4*(M*M)) lo x) :
    Bill (4*(M*M)) hi (x+sum (extra M) xs) := by
  induction h generalizing x with
  | done => simpa using start
  | @next r u k j lo hi xs pos strict cmp count upd tail ih =>
    rw [sum_cons,← Nat.add_assoc]
    apply ih
    apply Bill.step start strict
    have a := Nat.mul_le_mul_right (4*(M*M)) strict
    have b₁ := extra_bound r M
    rw [Nat.succ_eq_add_one, Nat.add_mul, Nat.one_mul] at a
    omega

private theorem split_sum (M : Nat) (ys : List Phase) :
    M*sum Phase.units ys ≤ sum Phase.cost ys + sum (extra M) ys := by
  induction ys with
  | nil => simp
  | cons r ys ih => simp only [sum_cons, Nat.mul_add]; unfold extra at *; omega

/-- AL7. For M a positive upper bound on the square root of the total
charge, the sum of the rounded square roots is O(M times levels). -/
theorem Run.units (h : Run A b u k lo hi xs) (D M : Nat)
    (last : hi < 2^D) (fits : sum Phase.cost xs ≤ M*M) (pos : 0 < M) :
    sum Phase.units xs ≤ (1+8*(D+1))*M := by
  have bill := increasing h M (Bill.empty lo)
  rw [Nat.zero_add] at bill
  have x := harmonic bill D last
  have y := split_sum M xs
  apply Nat.le_of_mul_le_mul_left _ pos
  grind only


/-- One entry of the old block, the prospective extension, and their
composition. Entries off the block have identical old and new prices. -/
structure Toggle where
  before : Nat
  after : Nat
  taken : Bool
  next : Bool
  posBefore : 0 < before
  posAfter : 0 < after
  stable : taken = false → before = after

def Toggle.old (t : Toggle) := if t.taken then t.before else 0
def Toggle.fresh (t : Toggle) := if t.next then t.after else 0
def Toggle.again (t : Toggle) := if t.next then t.before else 0
def Toggle.both (t : Toggle) := if t.taken == t.next then 0 else t.before
def Toggle.penalty (t : Toggle) :=
  if t.taken && t.next then t.before + t.after else 0

def amount (f : Toggle → Nat) (ts : List Toggle) := (ts.map f).sum

theorem rebill (ts : List Toggle) :
    amount Toggle.old ts + amount Toggle.fresh ts =
    amount Toggle.both ts + amount Toggle.penalty ts ∧
    (amount Toggle.penalty ts = 0 →
       amount Toggle.fresh ts = amount Toggle.again ts) := by
  induction ts with
  | nil => simp [amount]
  | cons t ts ih =>
    obtain ⟨a,b,x,y,pa,pb,st⟩ := t
    unfold amount at *
    cases x <;> cases y <;>
      simp [Toggle.old, Toggle.fresh, Toggle.again, Toggle.both, Toggle.penalty]
        at st ⊢ <;> omega

/-- AL3, given the cost lower bound from subdivision and the fact that
the chosen block has exhausted all extensions of the old shortest cost. -/
theorem strict_growth (ts : List Toggle) (d g : Nat)
    (paid : amount Toggle.old ts = d*g)
    (subdiv : d*(g+1) ≤ amount Toggle.both ts)
    (blocked : amount Toggle.again ts ≠ d) :
    d < amount Toggle.fresh ts := by
  have h := rebill ts
  rw [Nat.mul_add, Nat.mul_one] at subdiv
  omega

/-- A subdivision of the symmetric difference of two supports, keeping
only the types of endpoint pairs and their additive costs. -/
inductive Slice (d : Nat) : Nat → Nat → Nat → Prop
  | empty : Slice d 0 0 0
  | add {x y c w} (more : Slice d x y c) (bound : d ≤ w) :
      Slice d (x+2) y (c+w)
  | mixed {x y c w} (more : Slice d x y c) : Slice d (x+1) (y+1) (c+w)
  | remove {x y c w} (more : Slice d x y c) : Slice d x (y+2) (c+w)
  | cycle {x y c w} (more : Slice d x y c) : Slice d x y (c+w)

theorem Slice.net {d x y c} (h : Slice d x y c) :
    d*x ≤ 2*c + d*y := by
  induction h <;> grind only

theorem compare_cost {d x y c : Nat} (h : Slice d x y c)
    (deficit : x = y + 2*u) (price : c ≤ A*b + k) :
    d*u ≤ A*b+k := by
  have z := h.net
  rw [deficit,Nat.mul_add] at z
  grind only

end LDMI.Adaptive
