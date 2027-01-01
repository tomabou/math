import FastLDMI.MM.Selector

/-! A closed composition of matrix expressions, elimination calls and
variable-inner-dimension products. The interpreter calls the scalar
subprograms with the actual operands. -/

namespace FastLDMI.MM.Schur
open Matrix

inductive Pipeline (F : Type) [Field F] [DecidableEq F] : Type → Type → Type 1 where
  | basic {A B : Type} : Expr F A B → Pipeline F A B
  | solve {k : ℕ} : Pipeline F (Sq F k) (Report F k k)
  | product {L m n k : ℕ} (hm : m ≤ L) (hn : n ≤ L) (hk : k ≤ L) :
      Pipeline F (Rect F m k × Rect F k n) (Rect F m n)
  | pair {A B C : Type} : Pipeline F A B → Pipeline F A C → Pipeline F A (B × C)
  | pipe {A B C : Type} : Pipeline F A B → Pipeline F B C → Pipeline F A C

namespace Pipeline
variable {F : Type} [Field F] [DecidableEq F]

/-- A product reads the ambient dimension, increments to a positive cap,
then makes a call. Elimination is also charged for dispatch. -/
def run (s : Seed) (b : Bank) {A B : Type} (p : Pipeline F A B) (x : A) : Result B :=
  match p with
  | .basic e => e.run s x
  | .solve =>
    let z := eliminate s x
    ⟨z.value,1 + z.cost⟩
  | @product _ _ _ L _ _ _ _ _ _ =>
    let z := b.run (L+1) x.1 x.2
    ⟨Matrix.of z.value,1+1+1+z.cost⟩
  | .pair u v =>
    let a := u.run s b x
    let c := v.run s b x
    ⟨(a.value,c.value),a.cost+c.cost+2⟩
  | .pipe u v =>
    let a := u.run s b x
    let c := v.run s b a.value
    ⟨c.value,a.cost+c.cost+1⟩

def val (s : Seed) {A B : Type} (p : Pipeline F A B) (x : A) : B :=
  match p with
  | .basic e => e.val x
  | .solve => (eliminate s x).value
  | .product _ _ _ => x.1 * x.2
  | .pair u v => (u.val s x,v.val s x)
  | .pipe u v => v.val s (u.val s x)

def work (s : Seed) (b : Bank) {A B : Type} (p : Pipeline F A B) : ℕ :=
  match p with
  | .basic e => e.work s
  | @solve _ _ _ k => 1 + (13 + 27*depth k k + reportTime s F k k (depth k k))
  | @product _ _ _ L m n k _ _ _ => 3 + b.time F (L+1) m n k
  | .pair u v => u.work s b + v.work s b + 2
  | .pipe u v => u.work s b + v.work s b + 1

theorem run_eq {s : Seed} {b : Bank} (hs : Good s) (hb : b.Good) {A B : Type}
    (p : Pipeline F A B) (x : A) : p.run s b x = ⟨p.val s x, p.work s b⟩ := by
  induction p with
  | basic e => exact e.run_eq hs x
  | solve => simp only [run, val, work, eliminate_cost hs]
  | @product L m n k hm hn hk =>
    have inc : L ≤ L+1 := Nat.le_succ _
    have h := hb (Nat.succ_pos L) (hm.trans inc) (hn.trans inc) (hk.trans inc) x.1 x.2
    simp only [run,val,work,h,Bank.run_cost]
  | pair _ _ hu hv => simp only [run,val,work,hu,hv]
  | pipe _ _ hu hv => simp only [run,val,work,hu,hv]

end Pipeline
end FastLDMI.MM.Schur
