import GMP.Capped.Phase

/-!
# Counting consecutive full tables in the actual loop

Fix one length. Record the bills of the full tables in order. The last
table is underfilled, leaves the board fixed, and its subsequent probe
fails. These are properties of the program's calls on concrete boards.
The cost identity includes the final visit and all loop control.
-/

namespace GMP.NearCapacity

open GMP.Outer GMP.Cost

inductive Series (p : Backend) (a : Params) : Board → Board → List ℕ → Prop
  | done {s} (last : (p.table.run (a,s)).1 = (s,false))
      (probe : (p.probe.run (a.1,s)).1 = (s,false)) :
      Series p a s s []
  | full {s t u xs} (call : (p.table.run (a,s)).1 = (t,true))
      (rest : Series p a t u xs) :
      Series p a s u ((p.table.run (a,s)).2 :: xs)

namespace Series

variable {p : Backend} {a : Params} {s t u : Board} {xs ys : List ℕ} {f : ℕ}

/-- No alternative bill list or final board is possible. -/
theorem unique (h : Series p a s u xs) (g : Series p a s t ys) : u = t ∧ xs = ys := by
  induction h generalizing t ys with
  | done last _ =>
    cases g with
    | done => exact ⟨rfl,rfl⟩
    | full call => simp [last] at call
  | full call _ ih =>
    cases g with
    | done last => simp [last] at call
    | full c tail =>
      have eq := congrArg Prod.fst (call.symm.trans c)
      dsimp only at eq
      subst_vars
      obtain ⟨z,rfl⟩ := ih tail
      exact ⟨z,rfl⟩

def bill (p : Backend) (a : Params) (u : Board) (xs : List ℕ) : ℕ :=
  xs.sum + (p.table.run (a,u)).2 + (p.probe.run (a.1,u)).2 + 5*xs.length + 7

theorem run (h : Series p a s u xs) (room : xs.length < f) (j : ℕ) :
    untilFrom (fun _ => visit p a) f j s = (u,bill p a u xs) := by
  induction h generalizing f j with
  | @done s last probe =>
    cases f with
    | zero => omega
    | succ f =>
      simp only [untilFrom,visit,Cost.bind,last,after_probe,probe,Bool.not_false,ite_true,
        bill,List.length_nil,List.sum_nil,Prod.mk.injEq,true_and]
      omega
  | @full s t u xs call _ ih =>
    cases f with
    | zero => omega
    | succ f =>
      have left := Nat.lt_of_succ_lt_succ room
      rw [untilFrom]
      simp only [visit,Cost.bind,call,after_full,Bool.false_eq_true,ite_false]
      have step := ih left (j+1)
      rw [step]
      simp only [bill,List.length_cons,List.sum_cons,Prod.mk.injEq,true_and]
      omega

theorem complete (h : Series p a s u xs) (room : xs.length < f) :
    visits p a f s = (u,bill p a u xs) := h.run room 0

/-- The enclosing phase also computes the length, configuration and fuel. -/
theorem phase {i n : ℕ} (hn : 0 < n) (size : s.1.1 = n)
    (h : Series p (params n (Driver.dist (i+1))) s u xs)
    (room : xs.length < n/2+1) :
    Outer.phase p i s =
      (u,bill p (params n (Driver.dist (i+1))) u xs +
        (configure n (Driver.dist (i+1))).2 + 9) := by
  have c := (configure_spec hn (show 0 < Driver.dist (i+1) from Nat.succ_pos _)).1
  simp only [Outer.phase,Cost.bind,lengthAt_eq,fuel_eq,size,c]
  rw [h.complete room]
  exact Prod.ext rfl (by dsimp only; omega)

end Series
end GMP.NearCapacity
