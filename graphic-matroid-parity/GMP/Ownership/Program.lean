import GMP.Ownership.Loops

/-!
# Executing the scalar program with owner names

The input register is supplied with a tree of names. A read view is a
borrow. Only transfers move existing names into a subsequent state.
Fresh tables, including sparse tables, use successive names. An owner
stored in another array stays there until exchanged for a replacement.
-/

namespace GMP.Execution.Ownership

open Bundle ScalarTrace

variable {F X Y : Type} [Field F] [DecidableEq F]

def run {X Y : Type} : Code F X Y → Action X Y
  | .value v, x, s => ⟨pureVal (v.run x),s.as (route v s.owners)⟩
  | .observe t, x, s => ⟨t.eval x,s.as (clear (resultFormat t))⟩
  | .input v q, x, s => run q (v.run x) (s.as (route v s.owners))
  | .output p v, x, s => finish (run p x s) v
  | .frame p, x, s => beside x.1 s.owners.left (run p x.2 s.right)
  | .branch b p q, x, s =>
    decideBranch (b.eval x) (fun _ => run p x s) (fun _ => run q x s)
  | .bind t q, x, s =>
    let u := beside x s.owners ⟨t.eval x,s.as (clear (resultFormat t))⟩
    follow u (run q)
  | .invoke d v p q, x, s =>
    let u := beside x s.owners (run p (v.run x) (s.as (clear d)))
    follow u (run q)
  | .pipe p q, x, s => follow (run p x s) (run q)
  | .alloc d n v, x, s => ⟨fillCells d (v.run x) (n.run x),s.new⟩
  | .extend d n v, x, s =>
    ⟨post (fillCells d (v.run x) (n.run x)) (Prod.mk x),s.new.pair s.owners⟩
  | .update d a i v, x, s =>
    let z := a.run x
    ⟨post (ScalarTrace.set d z.2 (i.run x) (v.run x)) (Prod.mk z.1),
      s.as (route a s.owners)⟩
  | .store d a i v, x, s =>
    ⟨ScalarTrace.set d (a.run x) (i.run x) (v.run x),s.as (route a s.owners)⟩
  | .reserve, x, s => ⟨Table.make x,s.new⟩
  | .sparseWrite, x, s => ⟨Table.write x,s.left⟩
  | .fresh _, x, s => ⟨Execution.fresh x,s.new⟩
  | .append d, x, s =>
    ⟨ScalarTrace.extend d x,s.as (Bundle.append x.1.size s.owners.left s.owners.right)⟩
  | .exchange d, x, s =>
    ⟨ScalarTrace.replace d x,s.as (Bundle.exchange x.1 x.2.1.size
      s.owners.right.left s.owners.right.right)⟩
  | .loop n p, x, s => rounds (run p) (n.run x) 0 x s
  | .untilFlag n p, x, s => early (run p) (n.run x) 0 x s

omit [Field F] [DecidableEq F] in
private theorem init_paid (d : Format F false Y) (x : Y) (n : ℕ) :
    0 < (fillCells d x n).2.length := by
  cases n <;> exact Nat.succ_pos _

theorem run_good (p : Code F X Y) (x : X) (s : Bank) :
    Good s (p.eval x) (run p x s) := by
  induction p generalizing s with
  | value a =>
    exact ⟨rfl,Balance.move s (fun i => route_count a i _)⟩
  | observe t => exact Good.observed s (resultFormat t) (t.eval x)
  | input v q h => exact Good.start v (h _ _)
  | output p v h => exact (h x s).done v
  | frame p h => exact Good.framed (s := s) _ (h _ _)
  | branch b p q h k => exact Good.branch (b.eval x) (h x s) (k x s)
  | bind t q h =>
    have first := Good.invoke (s := s) (resultFormat t) x
      (Good.observed (s.as (clear (resultFormat t))) (resultFormat t) (t.eval x))
    exact first.thenRun (g := q.eval) (f := run q) h
  | invoke d v p q h k =>
    have first := Good.invoke (s := s) d x (h (v.run x) _)
    exact first.thenRun (g := q.eval) (f := run q) k
  | pipe p q h k => exact (h x s).thenRun (g := q.eval) (f := run q) k
  | alloc d n v => exact ⟨rfl,Balance.make s (init_paid d (v.run x) (n.run x))⟩
  | extend d n v => exact ⟨rfl,Balance.extend s (init_paid d (v.run x) (n.run x))⟩
  | update _ a _ _ | store _ a _ _ =>
    exact ⟨rfl,Balance.move s (fun i => route_count a i _)⟩
  | reserve | fresh => exact ⟨rfl,Balance.make s (Nat.succ_pos _)⟩
  | sparseWrite => exact ⟨rfl,(Balance.same s).flag⟩
  | append d =>
    refine ⟨rfl,Balance.move s (fun i => ?_)⟩
    exact (append_count i _ _ _).trans_eq (split_count _ _)
  | exchange d =>
    refine ⟨rfl,Balance.move s (fun i => ?_)⟩
    have h := split_count i s.owners
    have k := split_count i s.owners.right
    rw [exchange_count]
    omega
  | loop n p h => exact rounds_good (a := run p) (f := p.eval) h _ _ _ _
  | untilFlag n p h => exact early_good (a := run p) (f := p.eval) h _ _ _ _

/-- Annotations change neither the result nor the list of operations.
Every old name has at most its previous multiplicity. Every fresh name
is issued once and the number issued is at most the scalar cost. -/
theorem unique (p : Code F X Y) (x : X) (s : Bank) (hs : s.Unique) :
    let z := run p x s
    z.result = p.eval x ∧ z.bank.Unique ∧
    (∀ i < s.next, count i z.bank.owners ≤ count i s.owners) ∧
    s.next ≤ z.bank.next ∧ z.bank.next ≤ s.next + z.result.2.length := by
  have h := run_good p x s
  exact ⟨h.same,h.balance.safe hs,fun _ i => h.balance.old i,
    h.balance.monotone,h.same.symm ▸ h.balance.paid⟩

end GMP.Execution.Ownership
