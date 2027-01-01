import FastLDMI.Execution.Expression.Interpreter

/-! Exact agreement at each input for every expression. In particular the static bound covers all emitted operations. -/

namespace FastLDMI.Steps
open Numeric Numeric.Entry Numeric.Entry.Code Evaluation
variable {K A B C I V T : Type} [Field K] {m n k : ℕ} {f : A → B}

theorem entry_exact (p : Expr K f) (x : A) :
    (runEntry p x).Emits (f x) (p.time x) := by
  induction p with
  | atom a => rw [runEntry,Expr.time]; exact entryOp_exact a x
  | pair _ _ u v => rw [runEntry,Expr.time]; exact (u x).paired (v x)
  | seq _ _ u v => rw [runEntry,Expr.time]; exact (u x).compose (v _)
  | save _ _ u v => rw [runEntry,Expr.time]; exact (u x).keep (v _)
  | same e k _ _ u v =>
    rw [runEntry,Expr.time]
    exact entrySame_exact e k (u x) (v x)
  | unpack => rw [runEntry,Expr.time]; exact entryUnpack_exact x
  | branch _ _ _ e u v => rw [runEntry,Expr.time]; exact (e x).cond (u x) (v x)
  | either _ b c e u v =>
    rw [runEntry,Expr.time]
    refine entryEither_exact (q:=fun i => runEntry b (x,i)) (r:=fun i => runEntry c (x,i))
      (e x) (fun i => u (x,i)) (fun i => v (x,i))
  | table k _ h => rw [runEntry,Expr.time]; exact entryTable_exact k (fun i => h (x,i))
  | sum _ h => rw [runEntry,Expr.time]; exact entrySum_exact (fun i => h (x,i))
  | mask _ h => rw [runEntry,Expr.time]; exact entryMask_exact (fun i => h (x,i))
  | tree _ _ _ _ _ _ _ _ a b c d e f g h =>
    rw [runEntry,Expr.time]
    exact entryTree_exact (a x) (b x) (c x) (d x) (e x) (f x) (g x) (h x)
  | initial _ _ _ _ a b c d =>
    rw [runEntry,Expr.time]
    exact entryInitial_exact (a x) (b x) (c x) (d x)
  | correct _ e h =>
    rw [runEntry,Expr.time,← e]
    exact h x

theorem entry_iff (p : Expr K f) (x : A) (y : B) (t : ℕ) :
    p.run x y t ↔ (runEntry p x).Emits y t := by
  obtain ⟨v,k⟩ := entry_exact p x
  rw [Expr.run,Emits,v,k]
  exact and_congr eq_comm eq_comm

theorem entry_bound (p : Expr K f) (x : A) :
    (runEntry p x).events.length ≤ p.bound :=
  (entry_exact p x).2.trans_le (p.time_le x)

end FastLDMI.Steps
