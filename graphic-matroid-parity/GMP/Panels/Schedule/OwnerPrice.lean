import GMP.Panels.Schedule.Owners

namespace GMP.Panels.FrozenChart

open GMP.Graphic GMP.Search GMP.Search.Ordered.Input UMP.HI
open UMP.HI.Config UMP.HI.Reverse UMP.Frozen UMP.Cover Finset

variable {n m k i : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t : State (Node n m) Bit} {a : Frozen.Archive}
  (h : FrozenChart G s t k a) {x : Node n m}
  {Q : UMP.Selection m} {D : Finset (Fin n)}
  {j u : ℕ} {y : Node n m}
  {M : Finset (Node n m × Node n m)} {e : Node n m × Node n m}
  {W : Finset (Node n m)}

open Sum GMP.Search.Names GMP.Shell.Meta
open scoped Classical

variable {J K : h.Peak} {p : h.Loose} {g : h.Group} {z : Fin n}

variable {v : h.Tile} {d : h.Draft} {q : Option (Node n m)}
variable {b c : Bool} {r w : Row n m}

open Face.Stair

variable {c₁ c₂ : h.Terminal} {p₁ p₂ : h.Plug} {C E : SignalSpace n m}

attribute [local irreducible] charts pack

open Commit


private theorem total_bound (a : Array GMP.Shell.Meta) (xs : List ℕ) (l : ℕ) :
    ∑ i ∈ Finset.range l, (xs.filter (GMP.Shell.Closures.eligible a i)).length ≤ xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    let u := (readAt a x).shell
    have each (i : ℕ) (_ : i ∈ Finset.range l) :
        ((x::xs).filter (GMP.Shell.Closures.eligible a i)).length ≤
          (xs.filter (GMP.Shell.Closures.eligible a i)).length + if i = u then 1 else 0 := by
      rw [List.filter_cons]
      split
      · next hit =>
        have eq : i = u := (of_decide_eq_true hit).2.2.symm
        rw [ite_eq_left eq,List.length_cons]
      simp
    apply (Finset.sum_le_sum each).trans
    rw [sum_add_distrib,sum_ite_eq',List.length_cons]
    split <;> omega

theorem owned_total (b : Bool) (l : ℕ) :
    ∑ i ∈ Finset.range l, (h.owned i b).length ≤ numRows n m := by
  simp only [owned,List.length_map,GMP.Shell.Closures.members]
  apply (total_bound _ _ _).trans
  rw [List.length_range,h.row_count]

theorem unspent_bound (u : Ledger) :
    unspent h.lists u ≤ 30*numRows n m + 19*u.size := by
  apply (unspent_le h.lists u).trans
  simp only [lists]
  have l := h.owned_total false u.size
  have r := h.owned_total true u.size
  omega

end GMP.Panels.FrozenChart
