import GMP.Near.Archive.Sheet

/-!
# Materializing the marks in row order

The occurrence at index i·b+j belongs to row i before the sorting
pass. The original order is retained for the small-list bound.
-/

namespace GMP.Near.Archive

open GMP.Cluster GMP.Cost GMP.Near.Fixed GMP.Near.Codec GMP.Near.Visit GMP.Near.Route
open GMP.Near.Sample GMP.Reduction.ArrayCode

def marks (k : ℕ) (l : Tape) (i : ℕ) : Marks := (i*arity k,l)

def amount (k : ℕ) (s : Input k) := s.2.2.size * arity k

def readClip (k : ℕ) (z : Input k × ℕ) := clip z.1 (z.2/arity k)

def makeToken (f : Bool) (k : ℕ) (z : (Input k × ℕ) × Clip k) :=
  let j := z.1.2%arity k
  (z.2.1,token f k (z.1.1.1.s,z.2.2,j))

def emitToken (f : Bool) (k : ℕ) (z : Input k × ℕ) :=
  makeToken f k (z,readClip k z)

section Syntax
variable {F : Type} [Field F] [DecidableEq F]

def amountFormula (k : ℕ) : Formula F (amount k) := by fixed_formula

def readFormula (k : ℕ) : Formula F (readClip k) := by
  change Formula F (fun z : Input k × ℕ =>
    let i := z.2/arity k
    get k (z.1.2.2,i))
  fixed_formula [getFormula (F := F) k]

def makeFormula (f : Bool) (k : ℕ) : Formula F (makeToken f k) := by
  fixed_formula [tokenFormula (F := F) f k]

def emitFormula (f : Bool) (k : ℕ) : Formula F (emitToken f k) :=
  Formula.save (readFormula k) (makeFormula f k)

variable (F) in
def tokens (f : Bool) (k : ℕ) :=
  table (amountFormula (F := F) k) (emitFormula f k) (0,0)

theorem checkedTokens (f : Bool) (k : ℕ) :
    Checked F (fun x => keep x (tokens F f k x)) :=
  checkedTable (amountFormula k) (emitFormula f k) _

end Syntax

structure Tokens {k : ℕ} (s : Input k) (f : Bool) (l : Tape) : Prop where
  size : l.size = s.2.2.size * arity k
  fit : Fits s.2.1 s.1.N l
  entry : ∀ i < s.2.2.size, ∀ j < arity k,
    item l (i*arity k+j) = ((clip s i).1,token f k (s.1.s,(clip s i).2,j))

variable {k i j : ℕ} {s : Input k} {l : Tape} {f : Bool}

theorem Tokens.rank (t : Tokens s f l) (v : ValidInput s) (hi : i < s.2.2.size)
    (hj : j < arity k) : Valid s.1.N (atRank (marks k l i) j) := by
  rw [atRank,marks]
  simp only [t.entry i hi j hj]
  exact (v.clips _ hi).2.rank v.setup.graph f _

theorem tokens_exact (v : ValidInput s)
    (out : Exact (amount k s) (fun i => emitToken f k (s,i)) l) : Tokens s f l := by
  refine ⟨out.size,?_,?_⟩
  · intro i hi
    have lt := hi.trans_eq out.size
    have input := v.clips _ (idiv lt (arity_pos k))
    simp only [item,out.cell _ lt,Option.getD_some,emitToken,makeToken,readClip]
    exact ⟨input.1,input.2.rank v.setup.graph f _⟩
  intro i hi j hj
  have lt : i*arity k+j < amount k s := pack_lt hi hj
  simp only [item,out.cell _ lt,Option.getD_some,emitToken,makeToken,readClip,
    pair_div _ hj,pair_mod _ hj]

theorem tokens_spec (F : Type) [Field F] [DecidableEq F] (f : Bool) (k : ℕ) :
    ∃ C : ℕ, ∀ s : Input k, ValidInput s →
      let z := tokens F f k s
      Tokens s f z.1 ∧ z.2 ≤ C*(s.2.2.size+1) := by
  obtain ⟨C,all⟩ := table_spec (amountFormula (F := F) k) (emitFormula f k) (0,0)
  refine ⟨C*(arity k+1),?_⟩
  intro s v
  obtain ⟨out,cost⟩ := all s
  refine ⟨tokens_exact v out,cost.trans ?_⟩
  rw [Nat.mul_assoc]
  apply Nat.mul_le_mul_left
  rw [amount,Nat.mul_comm s.2.2.size,Nat.add_mul,Nat.mul_add]
  omega

end GMP.Near.Archive
