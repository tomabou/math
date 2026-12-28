import GMP.Time.Table
import GMP.Time.Scalar

/-!
# Short-index extraction with scalar operations only

For a block of b binary digits, tabulate all key-mask pairs. A cell
contains the selected digits, their radix and the highest differing
position plus one (zero if there is no difference). Construct each
cell by b iterations of ordinary quotient, remainder, comparison and
arithmetic. There is no parallel extraction primitive.
-/

namespace GMP.Cost.Chunk

abbrev Out := ℕ × ℕ × ℕ
abbrev State := (ℕ × ℕ × ℕ) × Out
abbrev In := (ℕ × ℕ) × ℕ

/-- Argument ((b,radix), address) with address = key * radix + mask. -/
def init : In → Run State :=
  both
    (both (ref (fun x => x.1.1))
      (both (binary Cost.div (ref (fun x => x.2)) (ref (fun x => x.1.2)))
            (binary Cost.mod (ref (fun x => x.2)) (ref (fun x => x.1.2)))))
    (ref (fun _ => (0,1,0)))

def key : ℕ × State → Run ℕ := ref (fun x => x.2.1.2.1)
def mask : ℕ × State → Run ℕ := ref (fun x => x.2.1.2.2)
def radix : ℕ × State → Run ℕ := ref (fun x => x.2.2.2.1)
def two : ℕ × State → Run ℕ := ref (fun _ => 2)
def keyBit := binary Cost.mod key two
def maskBit := binary Cost.mod mask two

/-- The two additions in the last comparison give the branches equal
costs, including the branch that keeps the prior answer. -/
def step : ℕ × State → Run State :=
  both
    (both (ref (fun x => x.2.1.1))
      (both (binary Cost.div key two) (binary Cost.div mask two)))
    (both (binary Cost.add (ref (fun x => x.2.2.1))
            (binary Cost.mul radix (binary Cost.mul keyBit maskBit)))
      (both (binary Cost.add radix (binary Cost.mul radix maskBit))
        (choice (binary Cost.eq keyBit maskBit)
          (binary Cost.add (ref (fun x => x.2.2.2.2)) (ref (fun _ => 0)))
          (binary Cost.add (ref (fun x => x.1)) (ref (fun _ => 1))))))

def evalState (s : State) : Run Out :=
  let z := loop s.1.1 (fun i v => step (i,v)) s
  (z.1.2,z.2)

def eval (x : In) := bind (init x) evalState

variable {F : Type} [Field F] [DecidableEq F]

omit [Field F] [DecidableEq F] in
theorem out_scalar : Scalar F Out := .pair .index (.pair .index .index)

theorem init_expr : Expr F init := by
  have x : View F (fun z : In => z.1.2) := .snd (.fst .arg)
  have y : View F (fun z : In => z.2) := .snd .arg
  exact .both (.both (.ref .index (.fst (.fst .arg)))
    (.both (.binary .div (.ref .index y) (.ref .index x))
      (.binary .mod (.ref .index y) (.ref .index x))))
    (.ref out_scalar (.lit out_scalar _))

theorem step_expr : Expr F step := by
  have a : Expr F key := .ref .index (.fst (.snd (.fst (.snd .arg))))
  have b : Expr F mask := .ref .index (.snd (.snd (.fst (.snd .arg))))
  have c : Expr F radix := .ref .index (.fst (.snd (.snd (.snd .arg))))
  have t : Expr F two := .ref .index (.lit .index 2)
  have ka : Expr F keyBit := .binary .mod a t
  have mb : Expr F maskBit := .binary .mod b t
  exact .both
    (.both (.ref .index (.fst (.fst (.snd .arg))))
      (.both (.binary .div a t) (.binary .div b t)))
    (.both (.binary .add (.ref .index (.fst (.snd (.snd .arg))))
        (.binary .mul c (.binary .mul ka mb)))
      (.both (.binary .add c (.binary .mul c mb))
        (.choice (.binary .eq ka mb)
          (.binary .add (.ref .index (.snd (.snd (.snd (.snd .arg)))))
            (.ref .index (.lit .index 0)))
          (.binary .add (.ref .index (.fst .arg)) (.ref .index (.lit .index 1))))))

theorem eval_checked : Checked F eval := by
  have h : Checked F evalState := .output
    (.loop (n := fun s : State => s.1.1) (.fst (.fst .arg)) (.observe step_expr)) .snd
  exact .pipe (.observe init_expr) h

/-- The table builder has the same code for every block length. -/
def tableRoutine (F : Type) [Field F] [DecidableEq F] : Routine F In (Array Out) :=
  tabulate (.pair .index .index) out_scalar ⟨eval,eval_checked⟩ (0,1,0)

def bit (a i : ℕ) : ℕ := a / 2^i % 2

/-- Little-endian subsequence, radix, and position of the last change. -/
def extract (a m : ℕ) : ℕ → Out
  | 0 => (0,1,0)
  | i+1 =>
    let o := extract a m i
    (o.1 + o.2.1 * (bit a i * bit m i),
     o.2.1 + o.2.1 * bit m i,
     if bit a i = bit m i then o.2.2 else i+1)

def current (a m b i : ℕ) : State :=
  ((b,a/2^i,m/2^i),extract a m i)

theorem step_eq (a m b i : ℕ) :
    step (i,current a m b i) = (current a m b (i+1),53) := by
  simp only [step,current,key,mask,radix,two,keyBit,maskBit,both,binary,ref,ret,choice,
    branch,bind,Cost.mod,Cost.div,Cost.mul,Cost.add,Cost.eq,Nat.div_div_eq_div_mul,
    pow_succ,extract,bit]
  by_cases e : a / 2^i % 2 = m / 2^i % 2
  · simp only [e,decide_true,ite_true]
    rfl
  · simp only [e,decide_false,Bool.false_eq_true,ite_false]

theorem loop_eq (a m b i : ℕ) :
    loop i (fun j s => step (j,s)) (current a m b 0) =
    (current a m b i,1+55*i) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [loop_succ,ih]
    simp only [step_eq,Prod.mk.injEq,true_and]
    omega

/-- Uniform evaluation of one cell with the exact scalar cost. -/
theorem eval_eq (b r j : ℕ) :
    eval ((b,r),j) = (extract (j/r) (j%r) b,14+55*b) := by
  have hi : init ((b,r),j) = (current (j/r) (j%r) b 0,12) := by
    simp only [current,pow_zero,Nat.div_one]
    rfl
  rw [eval,hi,bind]
  dsimp only [evalState]
  change ((loop b _ (current (j/r) (j%r) b 0)).1.2,
    12 + (loop b _ (current (j/r) (j%r) b 0)).2 + 1) = _
  rw [loop_eq]
  exact Prod.ext rfl (show 12 + (1+55*b) + 1 = 14+55*b by omega)

end GMP.Cost.Chunk
