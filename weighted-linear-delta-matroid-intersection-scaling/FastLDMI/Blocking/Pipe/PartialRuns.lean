import FastLDMI.Blocking.Pipe.ForwardRun

/-! Every truncated call terminates with the same overhead bound. An extensional success bit therefore locates the winning input without any unstated back pointers. -/

namespace FastLDMI.Blocking.Route.Pipe
open LDMI Finset Matrix Arms.Dag Spool
open scoped symmDiff Matrix
noncomputable section


namespace Memo.Conveyor
variable {I A : Type} [LinearOrder I]
    {k limit n m lo hi i j : ℕ} {xs ys zs : List A} {a b d : Bill I}
    {w : Assembly I A} {hit out : Bool}

def cutoff (hit : Bool) (xs ys : List A) := if hit then xs.length else ys.length+1

def Query (w : Assembly I A) (k limit : ℕ)
    (ys : List A) (out : Bool) (b : Bill I) (n : ℕ) :=
  ∃ t, Drive k limit w.stack w.init ys ∅ t out b n

structure Range (w : Assembly I A) (k limit : ℕ) (a b : Bill I) (n : ℕ) : Prop where
  gas : b.gas k ∅ ≤ a.gas k ∅ + Spool.slack k limit w.clock
  sends : n*limit ≤ w.clock * (b.gas k ∅ + limit)

theorem Query.unique {z : Bool}
    (q : Query w k limit ys out b n) (r : Query w k limit ys z d m) :
    out = z ∧ b = d ∧ n = m := by
  obtain ⟨v,g⟩ := q
  obtain ⟨u,h⟩ := r
  exact (Drive.lone w.stack _ _ g h).2

theorem Test.prefix_call (h : Test w xs hit a) (u : Served hit xs ys)
    (n : ℕ) (m : n ≤ ys.length) (k : ℕ) (e : 0 < limit) :
    ∃ out b z, Query w k limit (ys.take n) out b z ∧
      (out = true ↔ cutoff hit xs ys ≤ n) ∧ Range w k limit a b z := by
  have r : xs <+: ys := by
    obtain ⟨tl,p⟩ := u.includes
    exact ⟨_,p.symm⟩
  have f := List.take_prefix n ys
  have l : (ys.take n).length = n := by simp [List.length_take,m]
  have c := Drive.covers w.stack k e
  by_cases v : cutoff hit xs ys ≤ n
  · have z : hit = true := by cases hit <;> simp [cutoff] at v ⊢ <;> omega
    have d : xs.length ≤ (ys.take n).length := by simpa [l,cutoff,z] using v
    obtain ⟨tl,x⟩ := List.prefix_of_prefix_length_le r f d
    obtain ⟨t,b,a₀,g,_,j⟩ := c.hit h z ⟨_,x.symm⟩ ∅
    exact ⟨true,b,a₀,⟨t,g⟩,iff_of_true rfl v,j,Drive.economy w.stack k limit g⟩
  have d : (ys.take n).length ≤ xs.length := by
    cases p : hit
    · rw [l,←u.endOfInput p]
      exact m
    simp [p,cutoff] at v
    omega
  obtain ⟨tl,x⟩ := List.prefix_of_prefix_length_le f r d
  have z : hit = true → tl ≠ [] := by
    intro y q
    subst tl
    rw [List.append_nil] at x
    simp [cutoff,y,←x,l] at v
  obtain ⟨t,b,i,g,j,y,_,_⟩ := c.resume h x.symm z ∅
  refine ⟨false,b,i,⟨t,j⟩,iff_of_false (by decide) v,?_,Drive.economy w.stack k limit j⟩
  rw [y,Bill.gas_join]
  omega

end Conveyor
end Memo
end
end FastLDMI.Blocking.Route.Pipe
