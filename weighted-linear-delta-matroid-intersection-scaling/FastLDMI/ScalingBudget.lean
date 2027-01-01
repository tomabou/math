import FastLDMI.ScalingInterval

/-!
# The observation budget (Z1) for every finite prefix

Use the one-unit displacement *within* each observation period. A fixed
choice of pairs changes by at most four times its cardinality in that period.
Consequently it suffices to pay a linear, rather than a logarithmically
inflated, additive error per period.
-/

namespace FastLDMI.Scaling

open Finset

def budget (n J : Nat) := 1024 * (J+1) * n

namespace Snapshot

variable {T I : Type} {b : I → Int} {x y : Snapshot T I} {a : Bill}
  {R : Finset T → Finset I → Prop} {n J : Nat}

theorem cost_drift (b : I → Int) (u : Finset I) (h : ∀ i, x.z i ≤ y.z i + 1) :
    y.cost b u ≤ x.cost b u + u.card * 4 := by
  apply total_shift
  intro i _
  have e := h i
  unfold marked price
  omega

variable [DecidableEq T] [DecidableEq I]

namespace Interval

theorem loss (p : Interval b x y a) (stable : 63*x.live.card ≤ 64*y.live.card) :
    2 * ((x.live \ y.live).card * a.width) ≤ a.gain := by
  obtain ⟨sub,lo,hi⟩ := p.counts
  have e : 32 * (x.live \ y.live).card ≤ y.live.card := by
    rw [card_sdiff_of_subset sub]
    omega
  have h := Nat.mul_le_mul_right a.width e
  rw [Nat.mul_assoc] at h
  omega

variable [Fintype I]

/-- Charge each common movement by its actual rent and each mark only
when it changes. The endpoints may have different physical supports. -/
theorem charge (p : Interval b x y a) (size : Fintype.card I ≤ n)
    (start : ∀ i, (x.marks i).seen = none)
    (stable : 63*x.live.card ≤ 64*y.live.card)
    (lo : Certified R b x) (hi : R y.live y.chosen) :
    (a.spent : Int) ≤ 33 * (y.potential b - x.potential b) + 136 * (n : Int) := by
  have step := p.displacement start
  have rate := p.counts.2.2
  have profit := p.potential_eq
  have paid := p.endpoint
  have cap := p.loss stable
  have compare := lo.lower y.live p.counts.1 y.chosen hi
  have drift := cost_drift b y.chosen (x:=y) (y:=x) (fun i => (step i).2)
  change x.cost b y.chosen ≤ y.paid b + _ at drift
  have card := Nat.le_trans (card_le_univ y.chosen) size
  have up : 8*a.up ≤ 8*n + a.gain := by omega
  have lower := total_shift (s:=univ) (δ:=1) (f:=y.z) (g:=x.z) (fun i _ =>
    by have := (step i).1; omega)
  rw [card_univ] at lower
  have sum := p.sum_eq
  have down : a.down ≤ a.up + n := by omega
  unfold Bill.spent
  omega

end Interval

/-- A finite portion of a digit. A boundary crossing or a move of
rule 3 has zero net effect on the potential and does not alter mark
values. Restarts only reset the memory of the last membership. -/
inductive Periods (R : Finset T → Finset I → Prop) (b : I → Int) :
    Snapshot T I → Snapshot T I → List Bill → Prop where
  | empty (x) : Periods R b x x []
  | boundary {x y z : Snapshot T I} {xs}
      (nochange : y.z = x.z)
      (same : y.potential b = x.potential b)
      (tail : Periods R b y z xs) : Periods R b x z xs
  | cons {x y z : Snapshot T I} {a xs}
      (part : Interval b x y a)
      (fresh : ∀ i, (x.marks i).seen = none)
      (stable : 63*x.live.card ≤ 64*y.live.card)
      (lower : Certified R b x) (realized : R y.live y.chosen)
      (tail : Periods R b y z xs) : Periods R b x z (a::xs)

  /-- The last fixed-price operation may cross the survival threshold.
  Its total observations are bounded by one set of pair indices. -/
  | close {x w y z : Snapshot T I} {a q xs} (s : Finset I)
      (part : Interval b x y a)
      (fresh : ∀ i, (x.marks i).seen = none)
      (before : Interval b x w q)
      (stable : 63*x.live.card ≤ 64*w.live.card)
      (lower : Certified R b x) (realized : R w.live w.chosen)
      (spent : a.spent ≤ q.spent + s.card)
      (loss : w.potential b ≤ y.potential b + 4*(s.card : Int))
      (tail : Periods R b y z xs) : Periods R b x z (a::xs)

namespace Periods

variable {xs : List Bill}

theorem marks (p : Periods R b x y xs) (i : I) :
    x.z i - xs.length ≤ y.z i ∧ y.z i ≤ x.z i + xs.length := by
  induction p with
  | empty => simp
  | boundary eq _ _ ih => rw [eq] at ih; exact ih
  | cons part fresh _ _ _ _ ih | close _ part fresh _ _ _ _ _ _ _ ih =>
    have e := part.displacement fresh i
    simp only [List.length_cons]
    omega

theorem bounded (p : Periods R b x y xs) (start : ∀ i, x.z i = (base J : Int))
    (len : xs.length ≤ J) : ∀ i, BoundedMark J (y.z i) := by
  intro i
  have e := p.marks i
  rw [start] at e
  unfold BoundedMark
  omega

theorem drift (p : Periods R b x y xs) (u : Finset I) (card : u.card ≤ n) :
    y.cost b u ≤ x.cost b u + 4 * ((xs.length * n : Nat) : Int) := by
  induction p with
  | empty => simp
  | boundary eq _ _ ih =>
    unfold cost at ih ⊢
    rw [eq] at ih
    exact ih
  | @cons x y z a xs part fresh _ _ _ _ ih
  | @close x _ y z a _ xs _ part fresh _ _ _ _ _ _ _ ih =>
    have e := cost_drift b u (x:=x) (y:=y) (fun i => by
      have := (part.displacement fresh i).1; omega)
    simp only [List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

variable [Fintype I]

theorem telescoping (p : Periods R b x y xs) (size : Fintype.card I ≤ n) :
    ((xs.map Bill.spent).sum : Int) ≤
      33 * (y.potential b - x.potential b) + 269 * ((xs.length * n : Nat) : Int) := by
  induction p with
  | empty => simp
  | boundary _ eq _ ih => rw [eq] at ih; exact ih
  | cons part fresh stable lo hi _ ih =>
    have e := part.charge size fresh stable lo hi
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

  | close s _ fresh before stable lo hi spent loss _ ih =>
    have e := before.charge size fresh stable lo hi
    have k := (card_le_univ s).trans size
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

/-- (Z1), with an explicit bound. No termination of the full digit is
used. The comparator is a single fixed feasible complete support. -/
theorem Z1 (p : Periods R b x y xs) (size : Fintype.card I ≤ n)
    (len : xs.length ≤ J) (finish : Certified R b y)
    (comparator : ∃ u, R ∅ u ∧ x.cost b u ≤ x.potential b + (allowance n J : Int)) :
    (xs.map Bill.spent).sum ≤ budget n J := by
  obtain ⟨u,feas,gap⟩ := comparator
  have e := p.telescoping size
  have d := p.drift u (Nat.le_trans (card_le_univ u) size)
  have f := finish.full u feas
  have g := Nat.mul_le_mul_right n len
  have h : (xs.map Bill.spent).sum ≤ 33 * allowance n J + 401 * (J*n) := by omega
  apply Nat.le_trans h
  unfold allowance budget base
  grind

omit [Fintype I] in
/-- At zero remaining terminals the certificate immediately supplies
the marked objective required by the scaling script. -/
theorem finish (p : Periods R b x y xs) (start : ∀ i, x.z i = (base J : Int))
    (len : xs.length ≤ J) (hy : Certified R b y) (done : y.live = ∅) :
    (∀ i, BoundedMark J (y.z i)) ∧ Minimum (R ∅) (marked b y.z) y.chosen :=
  ⟨p.bounded start len, hy.finish done⟩

end Periods
end Snapshot
end FastLDMI.Scaling
