import GMP.Common.Quota

/-!
# All states of a single batch

The dictionary is monotone. Only its capacity is needed here.
Implementation by buckets and a test at the crossing step does
not require searching the entire dictionary after every update.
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

namespace Bag

variable {h} (B : h.Bag) {d : ℕ} {r : ℕ → Node n m}

open Scene.Day
variable {ε : Bool} {Z : Commit.Positions (Row n m)} (Y : (B.view ε).Day Z)

inductive LogOf (ε : Bool) : h.Bag → List h.Bag → Prop where
  | start : LogOf ε h.emptyBag [h.emptyBag]
  | append {A : h.Bag} {Z : Commit.Positions (Row n m)} {xs : List h.Bag}
      (earlier : LogOf ε A xs) (step : (A.view ε).Day Z) :
      LogOf ε (A.next step) (A.next step :: xs)

namespace LogOf

variable {B} {xs : List h.Bag}

theorem latest (tr : LogOf ε B xs) : B ∈ xs := by
  cases tr <;> exact List.mem_cons_self

theorem all_days (tr : LogOf ε B xs) (dk : d ≤ k) :
    ∃ S : Finset ℕ, S.card ≤ 2 * B.days ∧ ∀ A ∈ xs, A.demand d ⊆ S := by
  induction tr with
  | start =>
    exact ⟨∅,Nat.zero_le _,fun A m => by
      obtain rfl := List.mem_singleton.mp m
      rw [empty_demand]⟩
  | @append A Z xs earlier step ih =>
    obtain ⟨S,card,sub⟩ := ih
    let T := (A.next step).demand d \ A.demand d
    refine ⟨S ∪ T,?_,?_⟩
    · apply (card_union_le _ _).trans
      have b : T.card ≤ 2 := A.two_new step dk
      change S.card + T.card ≤ 2 * (A.days+1)
      omega
    intro U m i a
    rcases List.mem_cons.mp m with rfl|old
    · by_cases old : i ∈ A.demand d
      · exact mem_union_left _ (sub _ earlier.latest old)
      exact mem_union_right _ (mem_sdiff.mpr ⟨a,old⟩)
    exact mem_union_left _ (sub _ old a)

end LogOf

end Bag
end GMP.Panels.FrozenChart
