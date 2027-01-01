import FastLDMI.Unroll.Matrix

/-! # The chronological branch instruction tape -/
open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Unroll
open Polar Arbor
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {P : Input V K} {D : Finset V} {x y z : Stripe V K} {i j h : V}
  {L M N : Matrix V V K} {s : Event V K} {r : List (Event V K)}

inductive Step (P : Input V K) (D : Finset V) :
    Stripe V K → Matrix V V K → Event V K → Stripe V K → Matrix V V K → Prop
  | branch {x L h l f b M a} (o : Opens P D x L h l f b M a) :
    Step P D (opening x h b a) (restore x h L M) (emit x h l f b) x L

def Bottom (x : Stripe V K) := ∀ i l f b a, x.nodes (x.m i) ≠ .fork l f b a

inductive Extracted (P : Input V K) (D : Finset V) (x : Stripe V K) (L : Matrix V V K) :
    List (Event V K) → Stripe V K → Matrix V V K → Prop
  | nil (v : Valid P D x L) (b : Bottom x) : Extracted P D x L [] x L
  | snoc {r y M z N s} (u : Extracted P D x L r y M) (v : Step P D y M s z N) :
    Extracted P D x L (r ++ [s]) z N

theorem Extracted.bottom (a : Extracted P D x L r y M) : Bottom x := by
  induction a with
  | nil _ b => exact b
  | snoc _ _ ih => exact ih

namespace Step
variable (a : Step P D x L s y M)
include a

theorem matrix : M = fan s.hub s.row * L := by
  cases a with | branch o => exact o.matrix

theorem valid : Valid P D y M := by
  cases a with | branch o => exact o.valid

theorem finer (u : x.m i = x.m j) : y.m i = y.m j := by
  cases a with | branch o => exact o.finer u

theorem scope (i : V) : i ∈ s.scope ↔ y.m i = s.hub := by
  cases a; simp [emit,covers]

theorem hub : s.hub ∈ s.scope := by
  rw [a.scope]
  cases a with | branch o => exact o.fixed

theorem mask (v : s.row i ≠ 0) : i ∈ s.scope := by
  rw [a.scope]
  cases a
  by_contra t
  exact v (if_neg t)

theorem closed (u : x.m i = x.m j) : i ∈ s.scope ↔ j ∈ s.scope := by
  rw [a.scope,a.scope,a.finer u]

theorem outside (u : i ∉ s.scope) : y.m i = x.m i := by
  rw [a.scope] at u
  cases a
  exact (if_neg u).symm

theorem separate (e : x.m i ≠ x.m j) (f : y.m i = y.m j) :
    i ∈ s.scope ∧ j ∈ s.scope := by
  simp only [a.scope,f,and_self]
  by_contra t
  have u : i ∉ s.scope := fun v => t (f.symm.trans ((a.scope _).mp v))
  have v : j ∉ s.scope := fun w => t ((a.scope _).mp w)
  exact e ((a.outside u).symm.trans (f.trans (a.outside v)))

end Step
end
end FastLDMI.Unroll
