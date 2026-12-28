import GMP.Execution.Code
import Mathlib.Data.Nat.Size

/-!
# Index literals in a finite program

Collect the index literals larger than one, including those inside
fixed products or hidden behind tuple projections. There is no data
operand in a branch or loop outside the syntax inspected here.
The list is obtained from the finite code before reading an input.
-/

namespace GMP.Execution.Constants

open ScalarTrace

variable {F X Y : Type}

/-- A fixed tuple, one index slot per occurrence in the code. -/
def Pool : List ℕ → Type
  | [] => Unit
  | _ :: ks => Pool ks × ℕ

def pool : (ks : List ℕ) → Pool ks
  | [] => ()
  | k :: ks => (pool ks,k)

def format (F : Type) : (ks : List ℕ) → Format F false (Pool ks)
  | [] => .unit
  | _ :: ks => .pair (format F ks) .index

def budget (ks : List ℕ) : ℕ :=
  (ks.map (fun k => 4*k.size+1)).sum

/-- Only readable formats can occur as literals. In particular a
literal contains neither a dense nor a sparse array. -/
def fields {X : Type} : Format F false X → X → List ℕ
  | .unit, _ => []
  | .index, k => if k ≤ 1 then [] else [k]
  | .bit, _ => []
  | .field, _ => []
  | .pair a b, z => fields a z.1 ++ fields b z.2

def view {X Y : Type} : ReadView F X Y → List ℕ
  | .arg => []
  | .lit a y => fields a y
  | .fst v | .snd v => view v
  | .pair p q | .comp p q => view p ++ view q

def transfer {X Y : Type} : Transfer F X Y → List ℕ
  | .arg | .fst | .snd | .swap | .assoc | .unassoc => []
  | .save _ v | .take _ v => view v
  | .split a b | .comp a b => transfer a ++ transfer b

def term {X Y : Type} : ScalarTerm F X Y → List ℕ
  | .value _ v | .zero v | .neg v | .size v => view v
  | .idx _ a b | .field _ a b | .conj a b | .disj a b => view a ++ view b
  | .read _ a i u => view a ++ view i ++ view u
  | .sparse => []
  | .branch t p q => term t ++ term p ++ term q
  | .bind p q => term p ++ term q
  | .input v p => view v ++ term p

/-- Empty exactly when every index literal has value zero or one. -/
def literals {X Y : Type} : Code F X Y → List ℕ
  | .value v => transfer v
  | .observe t => term t
  | .input v p => transfer v ++ literals p
  | .output p v => literals p ++ transfer v
  | .frame p => literals p
  | .branch t p q => term t ++ literals p ++ literals q
  | .bind t p => term t ++ literals p
  | .invoke _ v p q => view v ++ literals p ++ literals q
  | .pipe p q => literals p ++ literals q
  | .alloc _ n u | .extend _ n u => view n ++ view u
  | .update _ a i u | .store _ a i u => transfer a ++ view i ++ view u
  | .reserve | .sparseWrite | .fresh _ | .append _ | .exchange _ => []
  | .loop n p | .untilFlag n p => view n ++ literals p

end GMP.Execution.Constants
