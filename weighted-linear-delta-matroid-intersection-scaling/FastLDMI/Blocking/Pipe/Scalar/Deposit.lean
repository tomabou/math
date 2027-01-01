import FastLDMI.Blocking.Pipe.Scalar.Toll

/-! Sum actual dispatch times over all trials, and identify the scalar cache used by the final replay. -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
open Finset LDMI Micro Arms.Dag Spool
open MM (Result Bound tabulate Mat)
open Control
noncomputable section

namespace Numeric
variable {I X Y V W D K : Type} [Field K] [DecidableEq K] 
    {a b c i j k n t m r ε δ G C : ℕ}
    {g : Curve.Shape} {x : Curve.Schedule} {s : MM.Seed} {d : Curve.Sizes}

theorem walk_scaled (f : V → Result W) (xs : List V)
    (h : ∀ x ∈ xs, ((f x).cost+25)*n ≤ t) :
    (walk f xs).cost*n ≤ xs.length*t+5*n := by
  induction xs with
  | nil => simp only [walk];scalar_charges
  | cons x xs ih =>
    obtain ⟨a,b⟩ := List.forall_mem_cons.mp h
    have w := ih b
    simp only [walk,List.length_cons,Nat.add_mul,one_mul] at a ⊢
    scalar_charges

def rounds (z : Service n V W K) (q : Decision (Fin n) D) :=
  walk (execution z) q.record

variable {u : Buffer V W K} {a₀ : Aperture n V W} {q : Decision (Fin n) D}
    {gas cap : ℕ}

theorem rounds_head (v : Rates x C d) (e : n ≤ d.capacity)
    (r : u.pending.length ≤ d.globalRank) (s : FreshFinal q) (a₀ : Aperture n V W) :
    ∃ y ys, (rounds (columnService x d u a₀) q).value = y::ys ∧ stores (matrix u a₀) y q.cache := by
  obtain ⟨l,ls,h,p⟩ := s
  simp only [rounds,walk_value,h,List.map_cons]
  exact ⟨_,_,rfl,v.execution e r p⟩

theorem rounds_cost (v : Rates x C d) (e : n ≤ d.capacity)
    (r : u.pending.length ≤ d.globalRank) (f : q.record.length ≤ cap)
    (s : ∀ l ∈ q.record, Regulated d.levels d.trail (7*d.levels+3) gas l) (a₀ : Aperture n V W) :
    (rounds (columnService x d u a₀) q).cost*d.bulk*d.levels ≤
    cap*(2500000*columnCost x C*(gas+d.trail)) + 5*d.bulk*d.levels := by
  rw [Nat.mul_assoc, Nat.mul_assoc 5]
  refine (walk_scaled _ _ ?_).trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ f) _)
  intro l i
  rw [← Nat.mul_assoc]
  exact execution_cost v e r (s l i) a₀

end Numeric

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
