import Rank2.UniformForest.Fragments

/-! A mandatory materialisation on the same execution pays for
bookkeeping in its continuation, including on paths ending in failure. -/
set_option autoImplicit false
namespace Rank2.Online
open Forest UniformForest
universe u
variable {A B : Wire} {I : Type u} {V : I → Wire}
    {α : Type} {view : α → I} {a b c d u v w w' x y N : ℕ}

theorem Credit.prepay {M : ℕ}
    (t : Credit N c a w x) (g : Credit (N+w) c b w' y)
    (h : b ≤ M*w+d) : Credit N (c+M) (a+d+1) (w+w') (x+y+16) := by
  refine (t.join g (z:=16)).extend ?_ le_rfl
  rw [Nat.add_mul,Nat.mul_add M]
  omega

namespace FF'
variable {f : Flow B V} {q : Code A B}

@[macro_inline] def prepaid (r : EC q c a) (s : FF' f view c b)
    (h : ∀ {K : Type} [Field K] [DecidableEq K] (g : K → ℕ) (y : A K),
      b ≤ u*(q.run g y).work+d) :
    FF' (Flow.after q f) view (c+u) (a+d+1) where
  run g x := chain (r.run g x) (s.run g)
  ok := by
    intro K _ _ N g x y hx
    have hu := r.ok g hx
    cases s.ok g hu.rep with
    | fail hv hp hw =>
      refine .fail hv ?_ (hu.paid.prepay hw (h g y))
      simp only [chain,hu.peak]
      exact Trace.after q hp
    | send hv hp hr hw =>
      refine .send hv ?_ (hr.mono (by omega)) (hu.paid.prepay hw (h g y))
      simp only [chain,hu.peak]
      exact Trace.after q hp
  same := fun g h x => (r.same g h x).chain (s.same g h)

end FF'
end Rank2.Online

