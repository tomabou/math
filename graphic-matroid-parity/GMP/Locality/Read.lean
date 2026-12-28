import GMP.Locality.Control

/-!
# Each indexed scalar read needs at most one position

The loaded row may contain a fixed product of fields. Even a
malformed index yields the prescribed default and exactly the same
list of events on matching inputs.
-/

namespace GMP.Execution.Locality

open Ownership Ownership.Layout ScalarTrace

variable {F X Y : Type} {all : Visible F} {t : Finset ℕ}
  {a : Layout F X} {x y : X}

theorem Agree.index {p : ReadView F X ℕ} (v : ViewAt p a .index)
    (r : Agree all t a x y) : p.run x = p.run y :=
  Agree.view v r

theorem Agree.bit {p : ReadView F X Bool} (v : ViewAt p a .bit)
    (r : Agree all t a x y) : p.run x = p.run y :=
  Agree.view v r

theorem Agree.field {p : ReadView F X F} (v : ViewAt p a .field)
    (r : Agree all t a x y) : p.run x = p.run y :=
  Agree.view v r

theorem Agree.read {d : Format F false Y} {u v : Array Y}
    (r : Agree all t (.table (plain d)) u v) {j : ℕ} (seen : j ∈ t)
    (z : Y) : u[j]?.getD z = v[j]?.getD z := by
  by_cases hi : j < u.size
  · have hj := hi.trans_eq r.size
    rw [Array.getElem?_eq_getElem hi,Array.getElem?_eq_getElem hj]
    exact Agree.scalar _ (r.get seen hi hj)
  have hj := r.size.symm.trans_le (Nat.le_of_not_lt hi)
  rw [Array.getElem?_eq_none (Nat.le_of_not_lt hi),Array.getElem?_eq_none hj]

variable [Field F] [DecidableEq F]

theorem readOne {d : Format F false Y} {u : ReadView F X (Array Y)}
    {i : ReadView F X ℕ} {v : ReadView F X Y}
    (hu : ViewAt u a (.table (plain d))) (hi : ViewAt i a .index)
    (hv : ViewAt v a (plain d)) :
    Observed all a (ScalarTerm.read d u i v).eval := by
  intro x
  refine ⟨{i.run x},?_,?_⟩
  · simp only [Finset.card_singleton,ScalarTerm.eval,Format.access_eq,List.count_replicate_self]
    exact d.positive
  intro t inc y r
  have h := (Agree.view hu r).read (inc (Finset.mem_singleton_self _)) (v.run y)
  rw [ScalarTerm.eval,ScalarTerm.eval,← Agree.index hi r,
    Agree.scalar _ (Agree.view hv r),h]

theorem scalar {e : ScalarTerm F X Y} (h : Reads e a) :
    Observed all a e.eval := by
  induction h with
  | value v => exact .fixed fun r => congrArg pureVal (Agree.scalar _ (Agree.view v r))
  | idx u v =>
    exact .fixed fun r => by simp only [ScalarTerm.eval,Agree.index u r,Agree.index v r]
  | field u v =>
    exact .fixed fun r => by simp only [ScalarTerm.eval,Agree.field u r,Agree.field v r]
  | zero u => exact .fixed fun r => by simp only [ScalarTerm.eval,Agree.field u r]
  | neg u => exact .fixed fun r => by simp only [ScalarTerm.eval,Agree.bit u r]
  | conj u v | disj u v =>
    exact .fixed fun r => by simp only [ScalarTerm.eval,Agree.bit u r,Agree.bit v r]
  | read u i v => exact readOne u i v
  | sparse => exact .fixed fun r => congrArg Table.read (Prod.ext r.left r.right)
  | size v => exact .fixed fun r => congrArg (op .load) (Agree.view v r).size
  | @branch X Y a g p q _ _ _ hg hp hq =>
    let d := plain (resultFormat p)
    exact (Supported.branch hg (hp.implies d) (hq.implies d)).plainResult
  | @bind X Y Z a p q _ _ hp hq =>
    exact ((hp.implies (plain (resultFormat p))).bind
      (hq.implies (plain (resultFormat q)))).plainResult
  | @input X Y Z a b v p h _ hp =>
    exact ((hp.implies (plain (resultFormat p))).input (f := v.run)
      (fun r => Agree.view h r)).plainResult

end GMP.Execution.Locality
