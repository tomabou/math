import GMP.Time.Search.DeskRun

/-!
# Loading a date bucket and replaying an old high turn
-/

namespace GMP.Search.Desk

open GMP.Cost GMP.Queries.Digit Mini Mini.Local Orbit

abbrev PairArg := Kit × Face × ℕ × ℕ

def signal (z : PairArg) : Run Face :=
  let f := z.2.1
  Cost.bind (stamp (z.1,f.2.2.2,z.2.2)) fun r => ret (f.1,f.2.1,f.2.2.1,r)

def replay (z : PairArg) : Run Face :=
  let f := z.2.1
  Cost.bind (weld (z.1,f.2.1.2,z.2.2)) fun r => ret (f.1,(f.2.1.1,r),f.2.2)

theorem signal_expr : Expr Bit signal := by certify_cost [stamp_expr]
theorem replay_expr : Expr Bit replay := by certify_cost [weld_expr]
theorem signal_cost (z : PairArg) : (signal z).2 = 14 := rfl
theorem replay_cost (z : PairArg) : (replay z).2 = 42 := rfl

variable {b : System} {p : Panel} {s : Phase} {C : Mini.Rel} {f : Face} {i j : ℕ}

def noted (s : Phase) (i j : ℕ) : Phase :=
  ⟨s.equiv,s.issued,stampR s.due i j⟩

theorem signal_spec (g : Ready b p) (h : Stored b s C f) (a : i < b.k) (d : j < b.k) :
    Stored b (noted s i j) C (signal (p.1,f,i,j)).1 := by
  have w := g.table.stamp h.shown.due a d
  unfold ledger at w
  simp only [signal,Cost.bind,ret]
  generalize (stamp (p.1,f.2.2.2,i,j)).1 = z at w ⊢
  exact ⟨h.active,⟨h.shown.good,h.shown.partition,h.shown.issued,w⟩,h.copy,h.valid,h.funds⟩

theorem replay_spec (g : Ready b p) (h : Stored b s C f) (a : i < b.k) (d : j < b.k) :
    Stored b s (joinR C i j) (replay (p.1,f,i,j)).1 := by
  have w := g.table.weld h.copy a d
  simp only [replay,Cost.bind,ret]
  generalize (weld (p.1,f.2.1.2,i,j)).1 = z at w ⊢
  exact ⟨h.active,h.shown,w,joinR.equiv h.valid i j,h.funds⟩

end GMP.Search.Desk

