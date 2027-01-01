import FastLDMI.Arms.Restore.Regroup
import FastLDMI.Arms.Coordinates.Unique


open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Arms.Restore
open Polar

variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {h : V → V} {B C : Matrix V V K} {D s t u q : Finset V}
    {X Y : Site V K} {J : Set (V → K)} {P L : List (Site V K)}
    {f g r x y z a b w : V → K}

variable [DecidableEq K] {n m : ℕ} {d : Axis V}

omit [Fintype V] in
theorem Regroup.same (p : Regroup d h C D X f s n) (q : Regroup d h C D X f t m) :
    s = t ∧ n = m := by
  cases p with
  | scan _ u =>
    cases q with
    | scan _ v =>
      obtain ⟨rfl,rfl⟩ := u.same v
      exact ⟨rfl,rfl⟩

end FastLDMI.Arms.Restore
