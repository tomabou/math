import FastLDMI.Blocking.Pipe.PartialRuns

/-! A sentinel at n+1 separates failure from a win on the last input. The interpreter tests the midpoint prefix and recurses in the closed interval containing the threshold. -/

namespace FastLDMI.Blocking.Route.Pipe
open LDMI Finset Matrix Arms.Dag Spool
open scoped symmDiff Matrix
noncomputable section


namespace Memo.Conveyor
variable {I A : Type} [LinearOrder I]
    {k limit n m lo hi i j : ℕ} {xs ys zs : List A} {a b d : Bill I}
    {w : Assembly I A} {hit out : Bool}

def midpoint (lo hi : ℕ) := (lo+hi)/2

def choose (lo hi : ℕ) (ok : Bool) : ℕ × ℕ :=
  if ok then (lo, midpoint lo hi) else (midpoint lo hi + 1,hi)

variable {ts us : List (Bill I × ℕ)}

inductive Narrow (w : Assembly I A) (k limit : ℕ) (ys : List A) :
    ℕ → ℕ → ℕ → List (Bill I × ℕ) → Prop where
  | leaf {lo} : Narrow w k limit ys lo lo lo []
  | next {lo hi ok b n u ts} :
      lo < hi →
      Query w k limit (ys.take (midpoint lo hi)) ok b n →
      Narrow w k limit ys (choose lo hi ok).1 (choose lo hi ok).2 u ts →
      Narrow w k limit ys lo hi u ((b,n)::ts)

theorem Narrow.unique (h : Narrow w k limit ys lo hi i ts) (g : Narrow w k limit ys lo hi j us) :
    i = j ∧ ts = us := by
  induction h generalizing j us with
  | leaf =>
    cases g with
    | leaf => exact ⟨rfl,rfl⟩
    | next e => exact (lt_irrefl _ e).elim
  | next t p _ ih =>
    cases g with
    | leaf => exact (lt_irrefl _ t).elim
    | next _ q v =>
      obtain ⟨rfl,rfl,rfl⟩ := p.unique q
      obtain ⟨rfl,rfl⟩ := ih v
      exact ⟨rfl,rfl⟩

theorem midway (l : lo ≤ i) (u : i ≤ hi) (e : lo < hi)
    (t : hi - lo < 2 ^ (n+1)) (z : hit = true ↔ i ≤ midpoint lo hi) :
    (choose lo hi hit).1 ≤ i ∧ i ≤ (choose lo hi hit).2 ∧
    (choose lo hi hit).2 - (choose lo hi hit).1 < 2^n ∧
    (choose lo hi hit).2 ≤ hi := by
  rw [pow_succ] at t
  cases hit <;> simp [choose,midpoint] at z ⊢ <;> omega

end Conveyor
end Memo
end
end FastLDMI.Blocking.Route.Pipe
