import FastLDMI.Blocking.Pipe.Narrow

/-! The same deterministic runs recover the exact winning position in logarithmically many prefix tests, each bounded by the original trace. -/

namespace FastLDMI.Blocking.Route.Pipe
open LDMI Finset Matrix Arms.Dag Spool
open scoped symmDiff Matrix
noncomputable section


namespace Memo.Conveyor
variable {I A : Type} [LinearOrder I]
    {k limit n m lo hi i j : ℕ} {xs ys zs : List A} {a b d : Bill I}
    {w : Assembly I A} {hit out : Bool}

def Located (w : Assembly I A) (k limit : ℕ) (ys : List A) (i : ℕ)
    (a : Bill I) (lo hi n : ℕ) :=
  ∃ ts, Narrow w k limit ys lo hi i ts ∧ ts.length ≤ n ∧
    ∀ v ∈ ts, Range w k limit a v.1 v.2

theorem locate_interval (h : Test w xs hit a) (u : Served hit xs ys)
    (k : ℕ) (e : 0 < limit) (l : lo ≤ cutoff hit xs ys)
    (g : cutoff hit xs ys ≤ hi) (r : hi ≤ ys.length+1)
    (f : hi - lo < 2^n) : Located w k limit ys (cutoff hit xs ys) a lo hi n := by
  induction n generalizing lo hi with
  | zero =>
    have p : hi = lo := by simp at f;omega
    obtain rfl : hi = cutoff hit xs ys := by omega
    obtain rfl : lo = cutoff hit xs ys := by omega
    exact ⟨[],.leaf,le_rfl,by simp⟩
  | succ n ih =>
    by_cases t : lo < hi
    · have m : midpoint lo hi ≤ ys.length := by unfold midpoint;omega
      obtain ⟨ok,b,i,q,j,d⟩ := h.prefix_call u _ m k e
      obtain ⟨l₁,g₁,f₁,r₁⟩ := midway l g t f j
      obtain ⟨ts,x,y,z⟩ := ih l₁ g₁ (r₁.trans r) f₁
      refine ⟨_,.next t q x,Nat.succ_le_succ y,?_⟩
      intro v p
      rcases List.mem_cons.mp p with rfl|o
      · exact d
      exact z v o
    obtain ⟨ts,x,y,z⟩ := ih l g r (by have := Nat.two_pow_pos n;omega)
    exact ⟨ts,x,y.trans (Nat.le_succ _),z⟩

theorem locate (h : Test w xs hit a) (u : Served hit xs ys)
    (k : ℕ) (e : 0 < limit) :
    Located w k limit ys (cutoff hit xs ys) a 0 (ys.length+1)
      (Nat.clog 2 (ys.length+2)) := by
  apply locate_interval h u k e (Nat.zero_le _) _ le_rfl
  · have v := Nat.le_pow_clog (b:=2) (by decide) (ys.length+2)
    omega
  obtain ⟨tl,r⟩ := u.includes
  unfold cutoff
  rw [r,List.length_append]
  split <;> omega

end Conveyor
end Memo
end
end FastLDMI.Blocking.Route.Pipe
