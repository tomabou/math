import GMP.Panels.DeletionPair
import GMP.Panels.InnerEqual

/-!
# A local price inequality for deletion of two more positions

At most one matching edge crosses each positive cut. Cuts
containing the entire local problem each lose an internal edge.
-/

namespace GMP.Panels.InnerPrice.Paid

open UMP.HI UMP.HI.Config UMP.HI.Reverse UMP.Frozen UMP.Frozen.Chart Finset

variable {V : Type} [DecidableEq V] [Fintype V] {D : Chart V} {S : Support V}
  {H K U : Finset V} {M N : Finset (V × V)} {x y z : V}
  (p : Paid D S H M z)

include p

omit [Fintype V] in
theorem one_boundary (cut : K ∈ D.cuts) : boundary K M ≤ 1 := by
  by_cases sub : K ⊆ H
  · have eq := p.crossings K cut sub
    unfold hit at eq
    split at eq <;> omega
  have none : boundary K M = 0 := by
    apply boundary_zero
    intro e m cross
    obtain ⟨a,b⟩ := p.inside _ m
    have imp (u) (m : u ∈ H) (v : u ∈ K) : H ⊆ K :=
      (p.laminar _ p.cut _ cut _ m v).resolve_right sub
    apply cross
    exact ⟨fun hit => imp _ a hit b,fun hit => imp _ b hit a⟩
  omega

theorem local_discount (full : Matches U M)
    (mx : x ∈ U) (my : y ∈ U.erase x)
    (small : Matches ((U.erase x).erase y) N)
    (xh : x ∈ H) (yh : y ∈ H) (K : Finset V) (cut : K ∈ D.cuts) :
    D.weight K * (∑ e ∈ N, UMP.Frozen.inside K e) + (if H ⊆ K then D.weight K else 0) ≤
      D.weight K * (∑ e ∈ M, UMP.Frozen.inside K e) := by
  have eq := Deficit.pair_sum full mx my small (hit K)
  rw [endpoint_cut,endpoint_cut] at eq
  have le := p.one_boundary cut
  have ge : 0 ≤ boundary K N := by unfold boundary; omega
  have imp : (∑ e ∈ N, UMP.Frozen.inside K e) + (if H ⊆ K then 1 else 0) ≤ ∑ e ∈ M, UMP.Frozen.inside K e := by
    split
    next sub =>
      rw [hit,hit,ite_eq_left (sub yh),ite_eq_left (sub xh)] at eq
      omega
    unfold hit at eq
    split_ifs at eq <;> omega
  simpa [mul_add,mul_ite] using mul_le_mul_of_nonneg_left imp (p.admissible.positive K cut).le

end GMP.Panels.InnerPrice.Paid
