import GMP.Common.Issued
import GMP.Common.Three

/-!
# A fixed third-point dictionary for an entire sequence of exchanges

Each separate query and each ordinary sum query uses at most two
arbitrary original names and one of at most twice as many names
as successful days. A forced pair only needs its separate query.
-/

namespace GMP.Panels.FrozenChart

open GMP.Graphic GMP.Search GMP.Search.Ordered.Input UMP.HI
open UMP.HI.Config UMP.HI.Reverse UMP.Frozen UMP.Cover Finset

variable {n m k i : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t : State (Node n m) Bit} {a : Frozen.Archive}
  (h : FrozenChart G s t k a) {x : Node n m}
  {Q : UMP.Selection m} {D : Finset (Fin n)}
  {j u f : ℕ} {y z : Node n m}
  {M : Finset (Node n m × Node n m)} {e : Node n m × Node n m}

open Sum
open scoped Classical Matrix

variable {C E : SignalSpace n m}
  {V : Node n m → SignalSpace n m} {J K : h.Peak} {p : h.Loose} {g : h.Group}

open GMP.Trail GMP.Search.Names
variable {L : Library} {a₁ b₁ : Node n m} {r w : Row n m} {d : ℕ}

namespace Bag

variable {h} {B : h.Bag} {ε : Bool} {xs : List h.Bag}

theorem LogOf.third_point (tr : LogOf ε B xs) (ok : Valid h L) (dk : d ≤ k) :
    ∃ S : Finset ℕ, S.card ≤ 2 * B.days ∧
      ∀ A ∈ xs, ∀ r w, (A.view ε).virtual.Reach r w → h.rank r = d+1 →
        h.ThirdPoint S (A.currentColumn ε r) ∧ h.ThirdPoint S (A.currentColumn ε w) ∧
        (¬ A.forced r w → ¬ A.forced w r →
          h.ThirdPoint S (A.currentColumn ε r + A.currentColumn ε w)) := by
  obtain ⟨R,index⟩ := h.indexed ok
  obtain ⟨T,cap,sub⟩ := tr.all_days dk
  let S := T.image (fun i => num (R i))
  refine ⟨S,card_image_le.trans cap,fun A mem r w reach rank => ?_⟩
  have right : h.rank w = d+1 := (show h.rank r = h.rank w from reach.level).symm.trans rank
  have l := A.labelled ε ok.lineage index rank
  have m := A.labelled ε ok.lineage index right
  have covered : ∀ i ∈ A.demand d, num (R i) ∈ S :=
    fun i a => mem_image_of_mem _ (sub A mem a)
  exact ⟨A.single_column l S,A.single_column m S,
    fun left right => A.joint_column reach left right covered l m⟩

end Bag
end GMP.Panels.FrozenChart
