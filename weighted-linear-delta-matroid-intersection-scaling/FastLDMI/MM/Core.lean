import Std

/-!
Elementary semantics for the matrix subroutine. The two components of a
`Result` describe one evaluation. A tabulation stores the result of each
iteration, even when no subsequent operation reads that entry.
-/

namespace FastLDMI.MM

structure Result (A : Type) where
  value : A
  cost : Nat

/-- A scalar loop bound. The parameter is a specification of the stored
length. All dimensions are either input lengths, fixed block dimensions
or fields of a precomputed size stack. -/
structure Bound (n : Nat) where
  length : Nat
  correct : length = n

def Bound.given (n : Nat) : Bound n := ⟨n, rfl⟩

theorem Bound.eq_given {n : Nat} (x : Bound n) : x = Bound.given n := by
  obtain ⟨v,h⟩ := x
  change Bound.mk v h = Bound.mk n rfl
  subst v
  rfl

/-- `height` and the three powers are correctness indices. At run time this
is a linked stack of triples with one tag per node. -/
inductive Stack (a b c : Nat) : Nat → Type where
  | tip : Stack a b c 0
  | node {h : Nat} : Bound (a^(h+1)) → Bound (b^(h+1)) → Bound (c^(h+1)) →
      Stack a b c h → Stack a b c (h+1)

namespace Stack
variable {a b c h : Nat}

def rows : Stack a b c h → Bound (a^h)
  | .tip => ⟨1, rfl⟩
  | .node i _ _ _ => i

def cols : Stack a b c h → Bound (b^h)
  | .tip => ⟨1, rfl⟩
  | .node _ j _ _ => j

def mid : Stack a b c h → Bound (c^h)
  | .tip => ⟨1, rfl⟩
  | .node _ _ k _ => k

def parent : Stack a b c (h+1) → Stack a b c h
  | .node _ _ _ p => p

def tipIndex : Stack a b c 0 → Fin 1
  | .tip => ⟨0, by decide⟩

end Stack

/-- Store the low digit in a fixed radix. Neither splitting nor joining
an index computes a variable power. -/
def join {a h : Nat} (x : Fin (a^h) × Fin a) : Fin (a^(h+1)) :=
  ⟨a * x.1.val + x.2.val, by
    rw [Nat.pow_succ, Nat.mul_comm (a^h)]
    have hle : a * (x.1.val + 1) ≤ a * a^h :=
      Nat.mul_le_mul_left a x.1.isLt
    rw [Nat.mul_succ] at hle
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left x.2.isLt _) hle⟩

private theorem radix_pos {a h : Nat} (i : Fin (a^(h+1))) : 0 < a := by
  have hpos := Nat.lt_of_le_of_lt (Nat.zero_le i.val) i.isLt
  rw [Nat.pow_succ] at hpos
  exact Nat.pos_of_mul_pos_left hpos

def high {a h : Nat} (i : Fin (a^(h+1))) : Fin (a^h) :=
  ⟨i.val / a, (Nat.div_lt_iff_lt_mul (radix_pos i)).mpr (by
    rw [← Nat.pow_succ]
    exact i.isLt)⟩

def low {a h : Nat} (i : Fin (a^(h+1))) : Fin a :=
  ⟨i.val % a, Nat.mod_lt _ (radix_pos i)⟩

@[simp] theorem high_join {a h : Nat} (i : Fin (a^h)) (j : Fin a) :
    high (join (i,j)) = i := by
  apply Fin.ext
  have hp : 0 < a := Nat.lt_of_le_of_lt (Nat.zero_le j.val) j.isLt
  exact (Nat.mul_add_div hp i.val j.val).trans
    (by rw [Nat.div_eq_of_lt j.isLt, Nat.add_zero])

@[simp] theorem low_join {a h : Nat} (i : Fin (a^h)) (j : Fin a) :
    low (join (i,j)) = j := by
  apply Fin.ext
  exact (Nat.mul_add_mod a i.val j.val).trans (Nat.mod_eq_of_lt j.isLt)

@[simp] theorem join_high_low {a h : Nat} (i : Fin (a^(h+1))) :
    join (high i, low i) = i := by
  apply Fin.ext
  exact Nat.div_add_mod i.val a

/-- Checked access takes a default **word** (possibly a reference).
The default has already been evaluated before this instruction. -/
def clipped {A : Type} {m n : Nat} (x : (Fin m → A) × Fin n × A) : A :=
  if h : x.2.1.val < m then x.1 ⟨x.2.1.val, h⟩ else x.2.2

/-!
Loop index lists below specify the enumeration. The operational reading is
a scalar counter, one comparison for each step including the last, one
increment per iteration, one write or addition per iteration.
-/

def visits {n : Nat} (cost : Fin n → Nat) : List (Fin n) → Nat
  | [] => 1
  | i :: later => 1 + cost i + 1 + 1 + visits cost later

theorem visits_const {n : Nat} (t : Nat) (is : List (Fin n)) :
    visits (fun _ => t) is = 1 + is.length * (t + 3) := by
  induction is with
  | nil => simp [visits]
  | cons i later ih =>
    simp only [visits, ih, List.length_cons, Nat.succ_mul]
    omega

/-- One allocation and one initial counter assignment. A vector slot is
written once and later accessed through a reference. Costs are an external
observation, inaccessible to expressions of the language. -/
def tabulate {A : Type} {n : Nat} (b : Bound n) (f : Fin n → Result A) :
    Result (Fin n → A) :=
  match b with
  | ⟨_,rfl⟩ =>
    let cells := Vector.ofFn f
    ⟨fun i => (cells.get i).value, 2 + visits (fun i => (cells.get i).cost) (List.finRange n)⟩

theorem vec_get {A : Type} {n : Nat} (f : Fin n → A) (i : Fin n) :
    (Vector.ofFn f).get i = f i := by
  change (Vector.ofFn f)[i.val] = f i
  rw [Vector.getElem_ofFn]

theorem tabulate_eq {A : Type} {n : Nat} (b : Bound n) (f : Fin n → A) (t : Fin n → Nat) :
    tabulate b (fun i => ⟨f i,t i⟩) =
    ⟨f, 2 + visits t (List.finRange n)⟩ := by
  rw [b.eq_given]
  simp only [tabulate, vec_get]

def loopCost (n t : Nat) := 3 + n * (t + 3)

theorem tabulate_uniform {A : Type} {n : Nat} (b : Bound n) (f : Fin n → A) (t : Nat) :
    tabulate b (fun i => ⟨f i,t⟩) = ⟨f, loopCost n t⟩ := by
  rw [tabulate_eq b f (fun _ => t), visits_const, List.length_finRange]
  simp only [loopCost, ← Nat.add_assoc]

/-- A scalar addition fold. The empty case pays for the final guard.
Initialization of the counter and the zero accumulator is charged outside. -/
def accumulate {F : Type} [Zero F] [Add F] {n : Nat} (f : Fin n → Result F) :
    List (Fin n) → Result F
  | [] => ⟨0,1⟩
  | i :: later =>
    let a := f i
    let z := accumulate f later
    ⟨a.value + z.value, 1 + a.cost + 1 + 1 + z.cost⟩

def addUp {F : Type} [Zero F] [Add F] {n : Nat} (b : Bound n) (f : Fin n → Result F) :
    Result F :=
  match b with
  | ⟨_,rfl⟩ =>
    let z := accumulate f (List.finRange n)
    ⟨z.value, 2 + z.cost⟩

def total {F : Type} [Zero F] [Add F] {n : Nat} (f : Fin n → F) : F :=
  (List.finRange n).foldr (fun i z => f i + z) 0

theorem accumulate_eq {F : Type} [Zero F] [Add F] {n : Nat} (f : Fin n → F)
    (t : Nat) (is : List (Fin n)) :
    accumulate (fun i => ⟨f i,t⟩) is =
      ⟨is.foldr (fun i z => f i + z) 0, visits (fun _ => t) is⟩ := by
  induction is with
  | nil => rfl
  | cons i later ih => rw [accumulate, ih]; rfl

theorem addUp_uniform {F : Type} [Zero F] [Add F] {n : Nat}
    (b : Bound n) (f : Fin n → F) (t : Nat) :
    addUp b (fun i => ⟨f i,t⟩) = ⟨total f, loopCost n t⟩ := by
  rw [b.eq_given]
  simp only [addUp, accumulate_eq, visits_const, List.length_finRange,
    total, loopCost, ← Nat.add_assoc]

end FastLDMI.MM
