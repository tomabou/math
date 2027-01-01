import FastLDMI.Window.Work.Find

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open DTree Arms.Dag MM Blocking.Emit Star Scan
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K] {κ : ℕ}
  {i j h : V} {l w : List V} {n k : ℕ} {q : V → ℤ} {c : ℤ}
  {s t : State V K} {D : Data V K} {M : Model D} {p : Keys V}
  {a b : Option V} {P R : Finset V} {e : Bank V K}

/-! # Semantic information carried by every restricted execution -/

structure Context (M : Model D) (q : V → ℤ) (c : ℤ) (p : Keys V) (s : State V K) : Prop where
  valid : s.Valid M
  priced : Priced D q c
  graded : s.Graded q c
  stable : s.Stable D
  keys : ExactKeys p q

namespace Context

theorem initial [DecidableEq K] (v : M.Facts) (o : Priced D q c) (k : ExactKeys p q) :
    Context M q c p (Scan.initial D) :=
  ⟨initial_valid v,o,by constructor <;> intros <;> simp_all [Scan.initial,State.active,State.mode],
    fun _ _ _ => rfl,k⟩

variable (v : Context M q c p s)
include v

theorem next [DecidableEq K] (z : s.Next D (some t)) : Context M q c p t :=
  ⟨(v.valid.advance z).1,v.priced,v.graded.next v.priced v.valid z,v.stable.next v.valid z,v.keys⟩

theorem grade (l : 0 < s.stamp j) (n : s.row D (some j) i ≠ 0) : q i = -q j := by
  by_contra y
  apply n
  refine sum_eq_zero fun r _ => ?_
  by_contra a
  obtain ⟨b,t⟩ := mul_ne_zero_iff.mp a
  exact y ((v.priced.edge _ _ b).trans (congrArg Neg.neg (v.graded.mono l t)))

theorem opposite (x : s.active i) (l : s.clash D i (some j)) : q i = -q j := by
  by_cases m : s.row D (some j) i = 0
  · have n := l.2.2
    rw [State.hit,State.trial_dot,m,zero_sub,neg_ne_zero] at n
    obtain ⟨a,b⟩ := mul_ne_zero_iff.mp n
    exact (v.graded.ratio v.priced v.valid x a).symm.trans (v.grade l.1 b)
  exact v.grade l.1 m

end Context

def Earliest (rank : Option V → ℕ) (T : Option V → Prop) : Option (Option V) → Prop
  | none => ∀ a, ¬T a
  | some a => T a ∧ ∀ b, T b → rank a ≤ rank b

end
end FastLDMI.Gliding
