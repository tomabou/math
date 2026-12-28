import GMP.Tour.Tables

/-!
# Scalar predecessor search in a sorted directory

The loop maintains a valid left index and an exclusive right index.
It uses an externally supplied number of bits, enough to count the
directory. This search also handles repeated boundary positions.
-/

namespace GMP.Tour.Seek

open GMP.Cost GMP.Reduction.ArrayCode

abbrev Bounds := ℕ × ℕ

def mid (s : Bounds) := (s.1+s.2)/2

def half (key : Digit) (q : ℕ) (s : Bounds) :=
  Cost.bind (Cost.add s.1 s.2) fun sum =>
  Cost.bind (Cost.div sum 2) fun i =>
  Cost.bind (key i) fun x =>
  branch (Cost.le x q) (fun _ => ret (i,s.2)) (fun _ => ret (s.1,i))

def tick (key : Digit) (q : ℕ) (s : Bounds) := Cost.bind (half key q s) ret

def index (key : Digit) (n bits q : ℕ) :=
  Cost.bind (loop bits (fun _ => tick key q) (0,n)) fun z => ret z.1

section Syntax

variable {F E : Type} [Field F] [DecidableEq F] {key : E → Digit}
  {n bits q : E → ℕ}

theorem readHalf (hk : ReadDigit F key) (hq : View F q) :
    Expr F (fun z : E × Bounds => half (key z.1) (q z.1) z.2) := by
  unfold half
  apply letExpr
  · certify_cost
  apply letExpr
  · certify_cost
  apply letExpr
  · exact .input (.pair (.fst (.fst (.fst .arg))) (.snd .arg)) hk
  exact .branch (.idx .le (.snd .arg) (.comp (.fst (.fst (.fst (.fst .arg)))) hq))
    (.value (.pair .index .index) (by certify_cost))
    (.value (.pair .index .index) (by certify_cost))

theorem checkedTick (hk : ReadDigit F key) (hq : View F q) :
    Checked F (fun z : ℕ × E × Bounds => keep z.2.1 (tick (key z.2.1) (q z.2.1) z.2.2)) := by
  unfold tick
  apply letKeep
  · exact .input (.snd .arg) (readHalf hk hq)
  exact .value (.split (.comp .snd .fst) .arg)

theorem checkedIndex (hk : ReadDigit F key) (hn : View F n)
    (hb : View F bits) (hq : View F q) :
    Checked F (fun z => keep z (index (key z) (n z) (bits z) (q z))) := by
  have body := checkedLoop (E := E) (S := Bounds) (body := fun _ z => tick (key z) (q z))
    hb (checkedTick hk hq)
  have init : Move F (fun z => (z,0,n z)) :=
    .save (.pair .index .index) (.pair (.lit .index 0) hn)
  exact .pipe (.input init body) (.value (.split .arg .fst))

end Syntax

structure Invariant (key : Digit) (q n i : ℕ) (s : Bounds) : Prop where
  range : s.1 < s.2
  bound : s.2 ≤ n
  lower : (key s.1).1 ≤ q
  upper : s.2 < n → q < (key s.2).1
  gap : (s.2-s.1-1)*2^i < n

variable {key : Digit} {q n i c bits : ℕ} {s : Bounds}

theorem tick_eq (key : Digit) (q : ℕ) (s : Bounds) :
    tick key q s =
      (if (key (mid s)).1 ≤ q then (mid s,s.2) else (s.1,mid s),
        (key (mid s)).2+8) := by
  by_cases le : (key (mid s)).1 ≤ q <;> unfold mid at le ⊢ <;>
    simp [tick,half,Cost.bind,Cost.add,Cost.div,branch,Cost.le,ret,le] <;> omega

theorem halved {x : ℕ} (h : Invariant key q n i s) (small : 2*x ≤ s.2-s.1-1) :
    x*2^(i+1) < n := by
  rw [pow_succ,← Nat.mul_assoc,show x*2^i*2 = 2*x*2^i by ring]
  exact (Nat.mul_le_mul_right _ small).trans_lt h.gap

theorem step (h : Invariant key q n i s) (price : ∀ j < n, (key j).2 ≤ c) :
    Invariant key q n (i+1) (tick key q s).1 ∧ (tick key q s).2 ≤ c+8 := by
  have range := h.range
  have bound := h.bound
  have lt : mid s < s.2 := by unfold mid; omega
  have ge : s.1 ≤ mid s := by unfold mid; omega
  rw [tick_eq]
  refine ⟨?_,Nat.add_le_add_right (price _ (lt.trans_le bound)) _⟩
  dsimp only
  split
  · next ok =>
    exact ⟨lt,bound,ok,h.upper,halved h (by dsimp only; unfold mid; omega)⟩
  · next no =>
    have diff : s.1 ≠ mid s := by
      intro eq
      exact no (eq ▸ h.lower)
    exact ⟨lt_of_le_of_ne ge diff,(lt.trans_le bound).le,h.lower,
      fun _ => lt_of_not_ge no,halved h (by dsimp only; unfold mid; omega)⟩

theorem index_spec (nz : 0 < n) (small : n ≤ 2^bits) (lower : (key 0).1 ≤ q)
    (price : ∀ j < n, (key j).2 ≤ c) :
    let z := index key n bits q
    z.1 < n ∧ (key z.1).1 ≤ q ∧
    (z.1+1 < n → q < (key (z.1+1)).1) ∧ z.2 ≤ 2+bits*(c+10) := by
  have init : Invariant key q n 0 (0,n) :=
    ⟨nz,le_rfl,lower,by simp,by simp; omega⟩
  obtain ⟨h,cost⟩ := loop_bound (n := bits) (body := fun _ => tick key q)
    (Invariant key q n) init (fun _ _ _ h => step h price)
  let s := (loop bits (fun _ => tick key q) (0,n)).1
  change Invariant key q n bits s at h
  have lt := h.range
  have next : s.1+1 = s.2 := by
    by_contra ne
    have le := Nat.mul_le_mul_right (2^bits) (show 1 ≤ s.2-s.1-1 by omega)
    rw [Nat.one_mul] at le
    exact (lt_of_le_of_lt small (le.trans_lt h.gap)).false
  refine ⟨lt.trans_le h.bound,h.lower,?_,?_⟩
  · change s.1+1 < n → q < (key (s.1+1)).1
    rw [next]
    exact h.upper
  · simp only [index,Cost.bind,ret]
    rw [show c+8+2 = c+10 by omega] at cost
    omega

end GMP.Tour.Seek
