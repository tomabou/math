import GMP.Local.Boundary
import GMP.Local.Bilinear

/-!
# Deleting two positions besides the exposed one
-/

namespace GMP.Panels.InnerPrice.Paid

open UMP.HI UMP.HI.Config UMP.HI.Reverse UMP.Frozen UMP.Frozen.Chart Finset

variable {V : Type} [DecidableEq V] [Fintype V] {D : Chart V} {S : Support V}
  {H K U : Finset V} {M N : Finset (V × V)} {x y z : V}
  (p : Paid D S H M z)

include p

theorem delete_pair (full : Matches U M)
    (mx : x ∈ U) (my : y ∈ U.erase x)
    (small : Matches ((U.erase x).erase y) N)
    (xh : x ∈ H) (yh : y ∈ H) (feasible : ∀ e ∈ N, 0 ≤ D.slack e) :
    D.level x + D.level y ≤ D.nodeTime H := by
  have discount : Deficit.rebate D N +
      (∑ K ∈ D.cuts, if H ⊆ K then D.weight K else 0) ≤ Deficit.rebate D M := by
    rw [Deficit.rebate,Deficit.rebate,← sum_add_distrib]
    exact sum_le_sum (p.local_discount full mx my small xh yh)
  have eq := Deficit.pair_sum full mx my small D.level
  have count := Deficit.pair_sum full mx my small (fun _ => 1)
  have a := Deficit.total D M
  have b := Deficit.total D N
  have nonneg := sum_nonneg feasible
  rw [sum_eq_zero p.exact] at a
  have cards : (M.card : ℤ) = (N.card : ℤ) + 1 := by
    simp [endpointSum] at count
    omega
  rw [cards,add_mul,one_mul] at a
  rw [nodeTime]
  omega

end GMP.Panels.InnerPrice.Paid

namespace GMP.Panels.FrozenChart

open GMP.Graphic GMP.Search GMP.Search.Ordered.Input UMP.HI
open UMP.HI.Config UMP.HI.Reverse UMP.Frozen UMP.Cover Finset
open Harmonic GMP.Local

variable {n m k i : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t : State (Node n m) Bit} {a : Frozen.Archive}
  (h : FrozenChart G s t k a) {x : Node n m}
  {Q : UMP.Selection m} {D : Finset (Fin n)}
  {j u f : ℕ} {y z : Node n m}
  {M : Finset (Node n m × Node n m)} {e : Node n m × Node n m}
  {C E : SignalSpace n m}

open Sum
open scoped Classical Matrix

theorem two_more (hi : h.family.keep k i) (nz : h.projected i Q z ≠ 0)
    (mx : x ∈ (h.zone i Q).erase z) (my : y ∈ ((h.zone i Q).erase z).erase x)
    (cover : HasCover t.A ((((h.zone i Q).erase z).erase x).erase y)) :
    h.level x + h.level y ≤ h.day i := by
  obtain ⟨level,mem,n⟩ := h.projection nz
  obtain ⟨M,full⟩ := (Pf.exposed n).2
  obtain ⟨N,small⟩ := cover
  have p := h.paid_of_term hi mem full level
  have sub : (h.zone i Q).erase z ⊆ h.members i := (erase_subset _ _).trans inter_subset_left
  have le := p.delete_pair full.1 mx my small.1 (sub mx) (sub (mem_of_mem_erase my))
    (fun _ m => h.feasible' _ _ (small.2 _ m).1)
  rw [h.price_level,h.price_level,h.node hi.1] at le
  exact_mod_cast le

end GMP.Panels.FrozenChart
