import Rank2.UniformMM.Tape
import Rank2.Arrays

/-! An emitter returns the actual finite program and a construction bill.
'charge' pays for index calculations and control as well as any lookups
in the constant coefficient tables. Sharing at recursive calls is optional,
since every occurrence is charged separately. -/
set_option autoImplicit false
namespace Rank2.UniformMM

abbrev Grid (h w : ℕ) := Shape.arr h (.arr w .num)
abbrev Input (h w q : ℕ) := Shape.pair (Grid h q) (Grid q w)

structure Emission (A : Shape) (Y : Yield) where
  tape : Tape A Y
  work : ℕ
  covered : tape.size ≤ work

abbrev Emit (A B : Shape) := Emission A (.one B)
abbrev Product (h w q : ℕ) := Emit (Input h w q) (Grid h w)

namespace Emission
variable {A B C : Shape} {Y : Yield} {n h w : ℕ}

def code (p : Emit A B) : Code A.w B.w := p.tape.code

def charge (p : Emission A Y) (v : ℕ) : Emission A Y :=
  ⟨p.tape, p.work + v, p.covered.trans (Nat.le_add_right ..)⟩

def arg : Emit A A := ⟨.arg,1,le_rfl⟩
def fst : Emit (.pair A B) A := ⟨.fst,1,le_rfl⟩
def snd : Emit (.pair A B) B := ⟨.snd,1,le_rfl⟩
def zero : Emit A .num := ⟨.zero,1,le_rfl⟩

def one : Emit A .num := ⟨.one,1,le_rfl⟩
def flag (b : Bool) : Emit A .flag := ⟨.flag b,1,le_rfl⟩
def number (n : ℕ) : Emit A .index := ⟨.number n,1,le_rfl⟩

def keep (p : Emit A B) (q : Emit (.pair A B) C) : Emit A C :=
  ⟨.keep p.tape q.tape,p.work+q.work+1,
    Nat.add_le_add_right (Nat.add_le_add p.covered q.covered) _⟩

def plus (p q : Emit A .index) : Emit A .index :=
  ⟨.plus p.tape q.tape,p.work+q.work+1,
    Nat.add_le_add_right (Nat.add_le_add p.covered q.covered) _⟩

def minus (p q : Emit A .index) : Emit A .index :=
  ⟨.minus p.tape q.tape,p.work+q.work+1,
    Nat.add_le_add_right (Nat.add_le_add p.covered q.covered) _⟩

def le (p q : Emit A .index) : Emit A .flag :=
  ⟨.le p.tape q.tape,p.work+q.work+1,
    Nat.add_le_add_right (Nat.add_le_add p.covered q.covered) _⟩

def isZero (p : Emit A .num) : Emit A .flag :=
  ⟨.isZero p.tape,p.work+1,Nat.add_le_add_right p.covered _⟩

def cond (p : Emit A .flag) (q r : Emit A B) : Emit A B :=
  ⟨.cond p.tape q.tape r.tape,p.work+q.work+r.work+1,
    Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add p.covered q.covered) r.covered) _⟩

def pair (p : Emit A B) (q : Emit A C) : Emit A (.pair B C) :=
  ⟨.pair p.tape q.tape,p.work+q.work+1,
    Nat.add_le_add_right (Nat.add_le_add p.covered q.covered) _⟩

def seq (p : Emit A B) (q : Emit B C) : Emit A C :=
  ⟨.seq p.tape q.tape,p.work+q.work+1,
    Nat.add_le_add_right (Nat.add_le_add p.covered q.covered) _⟩

def op (o : Arith) (p q : Emit A .num) : Emit A .num :=
  ⟨.op o p.tape q.tape,p.work+q.work+1,
    Nat.add_le_add_right (Nat.add_le_add p.covered q.covered) _⟩

def fetch (p : Emit A (.arr n B)) (i : Fin n) : Emit A B :=
  ⟨.fetch p.tape i,p.work+2,Nat.add_le_add_right p.covered _⟩

def get (p : Emit A (Grid h w)) (u : Fin h) (v : Fin w) : Emit A .num :=
  (p.fetch u).fetch v

/-- One test and one empty sequence at zero. Each nonempty iteration pays
    for the zero test, predecessor, index, continuation and append. -/
def rows (f : Fin n → Emit A B) : (k : ℕ) → k ≤ n → Emission A (.rows k B)
  | 0, _ => ⟨.nil,2,by exact Nat.le_succ 1⟩
  | k+1, hk =>
      let p := rows f k (Nat.le_of_succ_le hk)
      let q := f ⟨k,hk⟩
      ⟨.snoc p.tape q.tape,p.work+q.work+5,
        Nat.add_le_add (Nat.add_le_add p.covered q.covered) (by decide : 1 ≤ 5)⟩

def tab (f : Fin n → Emit A B) : Emit A (.arr n B) :=
  let p := rows f n le_rfl
  ⟨.tab p.tape,p.work+1,Nat.add_le_add_right p.covered _⟩

def matrix (f : Fin h → Fin w → Emit A .num) : Emit A (Grid h w) :=
  tab fun i => tab (f i)

@[simp] theorem code_charge (p : Emit A B) (v : ℕ) : (p.charge v).code = p.code := rfl
@[simp] theorem code_one : (one : Emit A .num).code = Code.lit true := rfl
@[simp] theorem code_flag (b : Bool) : (flag b : Emit A .flag).code = Code.flag b := rfl
@[simp] theorem code_number (n : ℕ) : (number n : Emit A .index).code = Code.number n := rfl
@[simp] theorem code_keep (p : Emit A B) (q : Emit (.pair A B) C) :
    (p.keep q).code = p.code.keep q.code := rfl
@[simp] theorem code_plus (p q : Emit A .index) :
    (p.plus q).code = p.code.plus q.code := rfl
@[simp] theorem code_minus (p q : Emit A .index) :
    (p.minus q).code = p.code.minus q.code := rfl
@[simp] theorem code_le (p q : Emit A .index) : (p.le q).code = p.code.le q.code := rfl
@[simp] theorem code_isZero (p : Emit A .num) : (p.isZero).code = p.code.isZero := rfl
@[simp] theorem code_cond (p : Emit A .flag) (q r : Emit A B) :
    (cond p q r).code = Code.cond p.code q.code r.code := rfl
@[simp] theorem code_seq (p : Emit A B) (q : Emit B C) :
    (p.seq q).code = p.code.seq q.code := rfl
@[simp] theorem code_pair (p : Emit A B) (q : Emit A C) :
    (p.pair q).code = p.code.pair q.code := rfl
@[simp] theorem code_op (o : Arith) (p q : Emit A .num) :
    (op o p q).code = Code.op o p.code q.code := rfl
@[simp] theorem code_zero : (zero : Emit A .num).code = Code.lit false := rfl
@[simp] theorem code_arg : (arg : Emit A A).code = Code.arg := rfl
@[simp] theorem code_fst : (fst : Emit (.pair A B) A).code = Code.fst := rfl
@[simp] theorem code_snd : (snd : Emit (.pair A B) B).code = Code.snd := rfl
@[simp] theorem code_fetch (p : Emit A (.arr n B)) (i : Fin n) :
    (p.fetch i).code = p.code.atIdx i := rfl
@[simp] theorem code_get (p : Emit A (Grid h w)) (u : Fin h) (v : Fin w) :
    (p.get u v).code = p.code.get u v := rfl

theorem rows_at (f : Fin n → Emit A B) (k : ℕ) (hk : k ≤ n) (i : Fin k) :
    (rows f k hk).tape.code i = (f (Fin.castLE hk i)).code := by
  induction k with
  | zero => exact Fin.elim0 i
  | succ k ih =>
    rw [rows]
    change Fin.lastCases (motive := fun _ => Code A.w B.w) (f ⟨k,hk⟩).code
      (rows f k (Nat.le_of_succ_le hk)).tape.code i = _
    cases i using Fin.lastCases with
    | last => rw [Fin.lastCases_last]; rfl
    | cast i => rw [Fin.lastCases_castSucc, ih]; rfl

@[simp] theorem code_tab (f : Fin n → Emit A B) :
    (tab f).code = Code.tab fun i => (f i).code := by
  change Code.tab (rows f n le_rfl).tape.code = _
  exact congrArg Code.tab (funext fun i => rows_at f n le_rfl i)

@[simp] theorem code_matrix (f : Fin h → Fin w → Emit A .num) :
    (matrix f).code = Code.matrix fun i j => (f i j).code := by
  simp only [matrix, code_tab, Code.matrix]

theorem tab_work {f : Fin n → Emit A B} {c : ℕ} (hf : ∀ i, (f i).work ≤ c) :
    (tab f).work ≤ n * (c + 5) + 3 := by
  have h (k : ℕ) (hk : k ≤ n) : (rows f k hk).work ≤ k * (c+5) + 2 := by
    induction k with
    | zero => rw [rows, Nat.zero_mul]
    | succ k ih =>
      have ha := ih (Nat.le_of_succ_le hk)
      have hb := hf ⟨k,hk⟩
      simp only [rows, Nat.succ_mul]
      omega
  exact Nat.add_le_add_right (h n le_rfl) 1

theorem matrix_work {f : Fin h → Fin w → Emit A .num} {c : ℕ}
    (hf : ∀ i j, (f i j).work ≤ c) :
    (matrix f).work ≤ h * (w * (c+5) + 8) + 3 :=
  tab_work fun i => tab_work (hf i)

end Emission
end Rank2.UniformMM
