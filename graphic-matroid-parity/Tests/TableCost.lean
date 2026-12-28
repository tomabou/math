import GMP.Execution.GuardedTable

/-!
# Bounds for protected sparse calls from their original traces

The original routines use neither division nor remainder. Each original
load or store can account for at most five protected events. All other
events have unit weight. Summing these weights gives a worst case for
each call, even if the backing array contains stale positions.
-/

namespace GMP.Execution.TableCost

open GMP.Cost ScalarTrace

variable {F X Y : Type}

private def weight : List Event → ℕ
  | [] => 0
  | .load :: es | .store :: es => 5 + weight es
  | _ :: es => 1 + weight es

private theorem append (xs ys : List Event) :
    weight (xs ++ ys) = weight xs + weight ys := by
  induction xs with
  | nil => exact (Nat.zero_add _).symm
  | cons e _ ih => cases e <;> simp only [List.cons_append,weight,ih,Nat.add_assoc]

private theorem loads (n : ℕ) : weight (List.replicate n .load) = 5*n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ,weight,ih,Nat.mul_succ,Nat.add_comm]

private theorem stores (n : ℕ) : weight (List.replicate n .store) = 5*n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ,weight,ih,Nat.mul_succ,Nat.add_comm]

private theorem seq {p q : Log X} {r s : X → Log Y} (eq : q.1 = p.1)
    (u : q.2.length ≤ weight p.2) (v : ∀ x, (s x).2.length ≤ weight (r x).2) :
    (join q s).2.length ≤ weight (join p r).2 := by
  simp only [join,eq,List.length_append,List.length_cons,append,weight]
  exact Nat.add_le_add u (by have := v p.1; omega)

private theorem choice {t u : Log Bool} {p q r s : Unit → Log X} (eq : u.1 = t.1)
    (h : u.2.length ≤ weight t.2) (a : (r ()).2.length ≤ weight (p ()).2)
    (b : (s ()).2.length ≤ weight (q ()).2) :
    (choose u r s).2.length ≤ weight (choose t p q).2 := by
  simp only [choose,eq,List.length_append,List.length_cons,append,weight]
  split <;> omega

private def basic {Y : Type} : Index Y → Bool
  | .div | .mod => false
  | _ => true

private def term {X Y : Type} : ScalarTerm F X Y → Bool
  | .value _ _ | .read _ _ _ _ | .size _ | .conj _ _ => true
  | .idx i _ _ => basic i
  | .input _ t => term t
  | .branch b p q => term b && (term p && term q)
  | .bind p q => term p && term q
  | _ => false

private def block {X Y : Type} : Code F X Y → Bool
  | .value _ | .update _ _ _ _ => true
  | .observe t => term t
  | .input _ p | .frame p => block p
  | .branch b p q => term b && (block p && block q)
  | .bind t p => term t && block p
  | .pipe p q => block p && block q
  | _ => false

variable [Field F] [DecidableEq F]

private theorem term_le (t : ScalarTerm F X Y) (x : X) (ok : term t = true) :
    (t.protect.eval x).2.length ≤ weight (t.eval x).2 := by
  induction t with
  | value | conj => exact le_rfl
  | idx i _ _ => cases i <;> first | exact le_rfl | cases ok
  | size => exact (by decide : 1 ≤ 5)
  | read d a i v =>
    refine ((ScalarTerm.read d a i v).protect_spec x).2.2.trans_eq ?_
    simp only [ScalarTerm.eval,Format.access_eq,List.length_replicate,loads]
  | input v _ ih => exact ih (v.run x) ok
  | branch b p q test yes no =>
    have key : term b = true ∧ term p = true ∧ term q = true := by
      simpa only [term,Bool.and_eq_true] using ok
    exact choice (b.protect_spec x).2.1 (test x key.1) (yes x key.2.1) (no x key.2.2)
  | bind p q ih ik =>
    have key : term p = true ∧ term q = true := by simpa only [term,Bool.and_eq_true] using ok
    exact seq (p.protect_spec x).2.1 (ih x key.1) (fun y => ik (x,y) key.2)
  | _ => change false = true at ok; cases ok

private theorem code_le (p : Code F X Y) (x : X) (ok : block p = true) :
    (p.protect.eval x).2.length ≤ weight (p.eval x).2 := by
  induction p with
  | value => exact le_rfl
  | observe t => exact term_le t x ok
  | input v _ ih => exact ih (v.run x) ok
  | frame _ ih => exact ih x.2 ok
  | branch b p q yes no =>
    have key : term b = true ∧ block p = true ∧ block q = true := by
      simpa only [block,Bool.and_eq_true] using ok
    exact choice (b.protect_spec x).2.1 (term_le b x key.1) (yes x key.2.1) (no x key.2.2)
  | bind t p ih =>
    have key : term t = true ∧ block p = true := by simpa only [block,Bool.and_eq_true] using ok
    exact seq (t.protect_spec x).2.1 (term_le t x key.1) (fun y => ih (x,y) key.2)
  | pipe p q ih ik =>
    have key : block p = true ∧ block q = true := by simpa only [block,Bool.and_eq_true] using ok
    exact seq (p.protect_spec x).2.1 (ih x key.1) (fun y => ik y key.2)
  | update d a i v =>
    refine ((Code.update d a i v).protect_spec x).2.2.trans_eq ?_
    simp only [Code.eval,post,ScalarTrace.set,Format.access_eq,List.length_replicate,stores]
  | _ => change false = true at ok; cases ok

theorem reserve (F : Type) [Field F] [DecidableEq F] (b n : ℕ) :
    ((Table.header F).protect.eval (b,n)).2.length = 6 := rfl

theorem read (F : Type) [Field F] [DecidableEq F] (a : Backing) (i : ℕ) :
    ((Table.readCells F).protect.eval (a,i)).2.length ≤ 36 := by
  refine (term_le (Table.readCells F) (a,i) rfl).trans_eq ?_
  change weight ((Table.cellTerm F).eval (a.2,i)).2 = 36
  rw [Table.cellTerm_eval,Table.get_log]
  rfl

theorem write (F : Type) [Field F] [DecidableEq F] (a : Backing) (i v : ℕ) :
    ((Table.writeCells F).protect.eval (a,i,v)).2.length ≤
      if i < a.1 then 56 else 2 := by
  refine (code_le (Table.writeCells F) (a,i,v) rfl).trans_eq ?_
  rw [Table.writeCells_eval]
  by_cases h : i < a.1
  · simp only [Table.edit,op,choose,carry,h,decide_true,ite_true,Table.put_log]
    rfl
  simp only [Table.edit,op,choose,pureVal,h,decide_false,Bool.false_eq_true,ite_false]
  rfl

end GMP.Execution.TableCost

