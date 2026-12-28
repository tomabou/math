import GMP.Panels.Thick.Linear

/-!
# Scatter operations with cell-by-cell semantics
-/

namespace GMP.Panels.Thick

open GMP.Near GMP.Cost GMP.Near.Micro GMP.Near.Fixed GMP.Near.Geo GMP.Queries.Digit
open GMP.Reduction.ArrayCode Finset
variable {X Y Z S : Type} {w m n : X → ℕ} {f : X → Y} {g : X → Z}
  {step : (X × ℕ) × S → S} {init : X → S}

/-!
# Scattering sparse assignments

For a fixed address the final cell is either its initial value
or the value of a write to that address. No ordering hypothesis
on writes to other cells is needed.
-/

abbrev Pair := ℕ × ℕ

def batch (cap : ℕ) (f : ℕ → Pair) (n : ℕ) :=
  Micro.sweep (fun i s => put s (f i).1 (f i).2) (blank cap) n

variable {cap a b l : ℕ} {row : ℕ → Pair}

@[simp] theorem batch_size (cap : ℕ) (row : ℕ → Pair) (l : ℕ) :
    (batch cap row l).size = cap := by
  induction l with
  | zero => rfl
  | succ l ih => rw [batch,Micro.sweep,put_size]; exact ih

theorem batch_mem (bound : a < cap) (P : ℕ → Prop)
    (agree : ∀ i < l, (row i).1 = a → P (row i).2) :
    P ((batch cap row l).value a) ∨
      ((batch cap row l).value a = 0 ∧ ∀ i < l, (row i).1 ≠ a) := by
  induction l with
  | zero => exact .inr ⟨rfl,fun i hi => (Nat.not_lt_zero _ hi).elim⟩
  | succ l ih =>
    change P (Geo.read (put (batch cap row l) (row l).1 (row l).2,a)) ∨
      Geo.read (put (batch cap row l) (row l).1 (row l).2,a) = 0 ∧ _
    by_cases hit : (row l).1 = a
    · rw [hit,put_at (show a < (batch cap row l).size by rw [batch_size]; exact bound)]
      exact .inl (agree l (by omega) hit)
    rw [Geo.outside hit]
    rcases ih (fun i hi => agree i (by omega)) with good|⟨empty,none⟩
    · exact .inl good
    refine .inr ⟨empty,?_⟩
    intro i hi
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with lt|rfl
    · exact none _ lt
    exact hit

theorem batch_eq (bound : a < cap)
    (agree : ∀ i < l, (row i).1 = a → (row i).2 = b) (found : ∃ i < l, (row i).1 = a) :
    (batch cap row l).value a = b := by
  apply (batch_mem bound (· = b) agree).resolve_right
  obtain ⟨i,lt,e⟩ := found
  exact fun w => w.2 i lt e

def batchCode {d : X → ℕ} {row : X → ℕ → Pair}
    (space : Code w d) (len : Code w n)
    (data : Code (fun z : X × ℕ => w z.1) (fun z => row z.1 z.2)) :
    Linear w n (fun x => batch (d x) (row x) (n x)) :=
  .build (Linear.reserve space) len (.write (data.left Sparse))
end GMP.Panels.Thick

namespace GMP.Panels.Thick

open GMP.Near GMP.Cost GMP.Near.Micro GMP.Near.Fixed GMP.Near.Geo GMP.Queries.Digit
open GMP.Reduction.ArrayCode Finset
variable {X Y Z S : Type} {w m n : X → ℕ} {f : X → Y} {g : X → Z}
  {step : (X × ℕ) × S → S} {init : X → S}

namespace Linear

def simple (m : X → ℕ) (p : Code w f) : Linear w m f where
  run := p.run
  checked := p.checked
  value := p.value
  time := ⟨_,p.time,fun x => by rw [Nat.mul_succ]; omega⟩

theorem linear_plus (a b c : ℕ) :
    a*(c+1)+b*(c+1)+1 ≤ (a+b+1)*(c+1) := by
  rw [Nat.add_mul,Nat.add_mul,Nat.one_mul]; omega

theorem add_pass {u : X → ℕ} {v : X × Y → ℕ}
    (a : ∃ A, Poly w A ∧ ∀ x, u x ≤ A x * (m x+1))
    (b : ∃ B, Poly (fun z : X × Y => w z.1) B ∧ ∀ z, v z ≤ B z * (m z.1+1)) (p : X → Y) :
    ∃ C, Poly w C ∧ ∀ x, u x + v (x,p x) + 1 ≤ C x * (m x+1) := by
  obtain ⟨A,ha,ac⟩ := a
  obtain ⟨B,hb,bc⟩ := b
  refine ⟨_,(ha.add (hb.change (fun x => (x,p x)) (fun _ => le_rfl))).plus 1,?_⟩
  intro x
  exact (Nat.add_le_add_right (Nat.add_le_add (ac x) (bc (x,p x))) _).trans (linear_plus _ _ _)

def extend {g : X × Y → Z} (p : Linear w m f)
    (q : Linear (fun z : X × Y => w z.1) (fun z => m z.1) g) :
    Linear w m (fun x => (f x,g (x,f x))) where
  run x := Cost.bind (p.run x) (fun y => GMP.Reduction.ArrayCode.keep y (q.run (x,y)))
  checked := .pipe p.checked (.output q.checked .assoc)
  value x := by rw [bind_val,p.value]; exact congrArg (Prod.mk (f x)) (q.value _)
  time := add_pass p.time q.time (fun x => (p.run x).1)

def pass {g : X × Y → Z} (p : Linear w m f)
    (q : Linear (fun z : X × Y => w z.1) (fun z => m z.1) g) :
    Linear w m (fun x => g (x,f x)) where
  run := Fixed.pass p.run q.run
  checked := checkedPass p.checked q.checked
  value x := by rw [Fixed.pass,bind_val,p.value,q.value]
  time := add_pass p.time q.time (fun x => (p.run x).1)

def project {g : Y → Z} (p : Linear w m f) (mv : Move Bit g) :
    Linear w m (fun x => g (f x)) where
  run x := (g (p.run x).1,(p.run x).2)
  checked := .output p.checked (.split .arg mv)
  value x := congrArg g (p.value x)
  time := p.time

def expand (p : Linear w m f) (le : ∀ x, m x ≤ n x) :
    Linear w n f :=
  p.stretch (Poly.const w 1) (fun x => by rw [one_mul]; exact Nat.succ_le_succ (le x))

end Linear
end GMP.Panels.Thick
